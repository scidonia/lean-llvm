#!/usr/bin/env bash
# Build the native tape producer, link it behind the Lean entry, run the
# differential and the paired measurement.
#
#   nix develop -c env CC=leanc bash probes/bench/native-tape.sh
#   nix develop -c bash probes/bench/native-tape.sh --check-only
#   nix develop -c bash probes/bench/native-tape.sh --bench-only --reps 31 --trials 5
#   nix develop -c bash probes/bench/native-tape.sh --lib-only   # archive only, for a caller
#                                                               # that links its own exe
#
# The producer is `kernel/json/tape_native.c` over the proved stage-1 units
# (`s1_block`, `entry`, `escape`, `utf8`), the sink-driven walk
# (`kernel/json/tape_walk.c`, the experiment's derivative) and the packed sink.
# `kernel/json/tape_abi.c` is the Lean adapter.  The C is compiled here, with the
# flags the fair harness records; Lake then links the archive behind
# `parseBytesNative` (`LeanLLVM/JSON/ParseNative.lean`).
#
# `--check-only` runs the differential over the corpus manifest and the four
# one-MiB shapes.  `--bench-only` runs the paired measurement.  With no argument
# both run, the differential first, and the exit status is 1 if any document
# diverged and 3 if a timing gate failed.
#
# Environment: CC (clang), REPS (21), TRIALS (5), CPU (0, `taskset`), OPT (-O3).
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
work=$repo/.lake/build/native-tape
bin=$repo/.lake/build/bin/leanllvm-native-tape-check
exe=leanllvm-native-tape-check
cc=${CC:-clang}
reps=${REPS:-21}
trials=${TRIALS:-5}
cpu=${CPU:-0}
opt=${OPT:--O3}
# 0: the flat walk that materialises a decoded body through the certified
# expander; 1: the walk that validates a body from the escape list without
# materialising it.
flat_validate=${FLAT_VALIDATE:-0}
# Per-feature overrides, all defaulting to the validate-only build's choice.
flat_emit_pos8=${FLAT_EMIT_POS8:-$flat_validate}
# The per-block emitter makes the whole-document pos8 choice itself, so it
# replaces that arm rather than stacking with it.
flat_emit_auto=${FLAT_EMIT_AUTO:-$flat_validate}
[ "$flat_emit_auto" = 1 ] && flat_emit_pos8=0
flat_empty=${FLAT_EMPTY_WALK:-$flat_validate}
flat_padded=${FLAT_PADDED_BASE:-$flat_validate}
flat_fast_num=${FLAT_FAST_NUM:-$flat_validate}
flat_runtime_noesc=${FLAT_RUNTIME_NOESC:-0}
flat_section=${FLAT_WALK_SECTION:-1}
flat_align=${FLAT_WALK_ALIGN:-4096}
flat_probe=${FLAT_PROBE_ANCHOR:-0}

check_only=0
bench_only=0
for arg in "$@"; do
  case "$arg" in
    --check-only) check_only=1 ;;
    --bench-only) bench_only=1 ;;
    --lib-only) lib_only=1 ;;
    -h|--help) sed -n '2,26p' "$0"; exit 0 ;;
    *) printf 'SETUP: unknown argument %s\n' "$arg" >&2; exit 2 ;;
  esac
done

die() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }

command -v "$cc" >/dev/null 2>&1 || die "no $cc on PATH; run this under nix develop"
command -v lake >/dev/null 2>&1 || die "no lake on PATH; run this under nix develop"
command -v leanc >/dev/null 2>&1 || die "no leanc on PATH; run this under nix develop"
command -v taskset >/dev/null 2>&1 || die "no taskset on PATH"

kflags=("$opt" -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")
leanflags=$(leanc --print-cflags)

rm -rf "$work"
mkdir -p "$work" || die "cannot create $work"

printf '# build\n'
printf 'compiler: %s (%s)\n' "$cc" "$("$cc" --version | head -1)"
printf 'kernel flags: %s\n' "${kflags[*]}"
printf 'adapter flags: -march=x86-64-v3 -mpclmul -std=gnu11 %s\n' "$leanflags"

# `tape_walk.c` is not its own archive member: `tape_native.c` includes it with
# `TAPE_WALK_DIRECT`, so the walk and the writer are one object and every sink
# call in the walk is a direct call.
objs=()
for f in s1_block entry escape utf8 tape_native tape_flat; do
  extra=()
  if [ "$f" = tape_flat ]; then
    # The validate-only endpoint's staging: the classifier's text inlined (the
    # proved unit's header, not a second version) and a block's escape-list
    # call skipped when the block cannot add a position.  The materialising
    # build keeps the per-block entry points.
    extra=(-DFLAT_INLINE_S1="$flat_validate"
           -DFLAT_ESCLIST_GATE="$flat_validate"
           -DFLAT_ASCII_UTF8_SKIP="$flat_validate"
           -DFLAT_EMIT_POS8="$flat_emit_pos8"
           -DFLAT_EMIT_AUTO="$flat_emit_auto"
           -DFLAT_EMPTY_WALK="$flat_empty")
    [ "$flat_probe" = 1 ] && extra+=(-DFLAT_PROBE_ANCHOR=1)
  fi
  "$cc" "${kflags[@]}" "${extra[@]}" -c "$repo/kernel/json/$f.c" -o "$work/$f.o" || die "kernel/json/$f.c did not build"
  objs+=("$work/$f.o")
done

# The delivery entry: the inline classifier and the all-ASCII UTF-8 skip, with
# no escape list.  The list existed only for the body check the shared
# materialiser now makes, so staging does not build one.
"$cc" "${kflags[@]}" -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_delivery \
  -DFLAT_WALK_NOPOL=leanllvm_json_walk_flat_delivery_nopol \
  -DFLAT_WALK_POL=leanllvm_json_walk_flat_delivery_pol \
  -DFLAT_INLINE_S1=1 -DFLAT_ABLATE_ESCLIST=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -c "$repo/kernel/json/tape_flat.c" -o "$work/tape_flat_delivery.o" ||
  die "tape_flat.c (delivery) did not build"
objs+=("$work/tape_flat_delivery.o")
# The flat entry's two walk instances: policy-free (the common call) and
# policy-guarding (documents with a 0xB7 or 0xBF byte).  Each carries its own
# renamed stage-2 entry, so both can live in one archive.
walkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1
           -DFLAT_VALIDATE_ONLY="$flat_validate"
           -DFLAT_BODYVAL_TABLE="$flat_validate"
           -DFLAT_PADDED_BASE="$flat_padded"
           -DFLAT_FAST_NUM="$flat_fast_num"
           -DFLAT_RUNTIME_NOESC="$flat_runtime_noesc")
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_nopol -DFLAT_POLICY=0 \
  -c "$repo/kernel/json/tape_flat_walk.c" \
  -o "$work/tape_flat_walk_nopol.o" || die "tape_flat_walk.c (nopol) did not build"
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_pol -DFLAT_POLICY=1 \
  -c "$repo/kernel/json/tape_flat_walk.c" \
  -o "$work/tape_flat_walk_pol.o" || die "tape_flat_walk.c (pol) did not build"
# The empty-escape-list walk: its own translation unit and its own page-aligned
# section, so the link cannot move it and unrelated code cannot change it.
if [ "$flat_empty" = 1 ]; then
  "$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_POLICY=0 \
    -DFLAT_WALK_SECTION="$flat_section" -DFLAT_WALK_ALIGN="$flat_align" \
    -c "$repo/kernel/json/tape_flat_walk_empty.c" \
    -o "$work/tape_flat_walk_empty.o" ||
    die "tape_flat_walk_empty.c did not build"
  objs+=("$work/tape_flat_walk_empty.o")
fi
objs+=("$work/tape_flat_walk_nopol.o" "$work/tape_flat_walk_pol.o")
# The delivery walk instances.  Neither a string body nor a number lexeme is
# checked here: the shared materialiser validates the body in the decode that
# copies its code points and the lexeme in the read that copies it, for both
# arms, so our arm pays neither check twice.  A malformed body is reported by
# that decode and the caller replays the certified parser for its `ParseError`.
# Without a body check the escape list has no reader, so the delivery staging
# does not build one; the source-body noncharacter policy is the walk's and is
# kept.
delwalk=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1
         -DFLAT_NO_ESCLIST=1 -DFLAT_ABLATE_NUMVAL=1)
"$cc" "${kflags[@]}" "${delwalk[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_delivery_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_delivery_nopol -DFLAT_POLICY=0 \
  -c "$repo/kernel/json/tape_flat_walk.c" \
  -o "$work/tape_flat_walk_delivery_nopol.o" || die "tape_flat_walk.c (delivery nopol) did not build"
"$cc" "${kflags[@]}" "${delwalk[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_delivery_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_delivery_pol -DFLAT_POLICY=1 \
  -c "$repo/kernel/json/tape_flat_walk.c" \
  -o "$work/tape_flat_walk_delivery_pol.o" || die "tape_flat_walk.c (delivery pol) did not build"
objs+=("$work/tape_flat_walk_delivery_nopol.o" "$work/tape_flat_walk_delivery_pol.o")
"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 $leanflags \
  -c "$repo/kernel/json/tape_abi.c" -o "$work/tape_abi.o" ||
  die "kernel/json/tape_abi.c did not build"
objs+=("$work/tape_abi.o")

ar rcs "$work/libnative_tape.a" "${objs[@]}" || die "ar failed"
printf 'archive: %s (%s objects, sha256=%s)\n' "$work/libnative_tape.a" \
  "${#objs[@]}" "$(sha256sum "$work/libnative_tape.a" | cut -d' ' -f1)"

if [ "${lib_only:-0}" = 1 ]; then
  printf 'mode: archive only\n'
  exit 0
fi

# The Lean entry's module is built by Lake, and the exe links the archive the
# `moreLinkArgs` entry names.  Lake does not treat that archive as an input of
# the exe, so a rebuilt archive alone leaves the old binary in place: the exe is
# removed first, and the link is the whole run's link step.
rm -f "$bin"
( cd "$repo" && lake build "$exe" ) || die "lake build $exe failed"
[ -x "$bin" ] || die "absent: $bin"
printf 'exe: %s (sha256=%s)\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
printf 'cpu: %s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
printf 'flags used by this binary: %s\n' "$(grep -o -m1 'avx512f\|avx2' /proc/cpuinfo | head -1 || true)"
printf 'host: %s\n\n' "$(uname -srm)"

rc=0

if [ "$check_only" = 0 ] && [ "$bench_only" = 0 ] || [ "$check_only" = 1 ]; then
  printf '# differential: the four one-MiB shapes\n'
  taskset -c "$cpu" "$bin" --suite
  s=$?
  [ "$s" = 0 ] || rc=1
  printf '\n'

  manifest=$work/corpus.txt
  { find "$repo/tests/json/corpus" "$repo/tests/json-adv/corpus" \
         "$repo/tests/json-fair/corpus" "$repo/probes/bench/json" \
         -name '*.json' -print 2>/dev/null | sort; } > "$manifest"
  n=$(wc -l < "$manifest")
  printf '# differential: %s corpus documents (%s)\n' "$n" "$(sha256sum "$manifest" | cut -d' ' -f1)"
  [ "$n" -gt 0 ] || die "no corpus documents found"
  taskset -c "$cpu" "$bin" --list "$manifest"
  s=$?
  [ "$s" = 0 ] || rc=1
  printf '\n'

  # The minimized documents for the refusal diagnostics the replay covers, one
  # per semantic cause.  They are a separate manifest so the 372-document
  # corpus above stays the comparable series.
  rejdir=$here/native-tape-errors
  if [ -d "$rejdir" ]; then
    rmanifest=$work/rejections.txt
    find "$rejdir" -name '*.json' -print | sort > "$rmanifest"
    rn=$(wc -l < "$rmanifest")
    if [ "$rn" -gt 0 ]; then
      printf '# regression: %s minimized refusal documents (%s)\n' "$rn" "$(sha256sum "$rmanifest" | cut -d' ' -f1)"
      taskset -c "$cpu" "$bin" --list "$rmanifest"
      s=$?
      [ "$s" = 0 ] || rc=1
      printf '\n'
    fi
  fi

  # The counterexamples for the walk's end-of-input read.  The build is at the
  # shipped padded-base setting with AddressSanitizer, where a load at `doc[n]`
  # is a heap-buffer-overflow; each document is a heap block of exactly its
  # own length.  It is a separate build from the differential's.
  printf '# regression: the sentinel bound (AddressSanitizer)\n'
  WORK=$work/sentinel-bound bash "$here/flat/sentinel-bound.sh"
  s=$?
  [ "$s" = 0 ] || rc=1
  printf '\n'
fi

if [ "$check_only" = 0 ]; then
  rows=$work/rounds.tsv
  : > "$rows"
  printf '# paired measurement: reps=%s trials=%s cpu=%s\n' "$reps" "$trials" "$cpu"
  for k in $(seq 1 "$trials"); do
    load=$(cut -d' ' -f1 /proc/loadavg)
    steal0=$(awk '/^cpu / { print $9 }' /proc/stat)
    total0=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)
    taskset -c "$cpu" "$bin" --paired --trial "$k" --reps "$reps" |
      awk -v r="$k" '{ print "round=" r "\t" $0 }' |
      tee -a "$rows"
    s=${PIPESTATUS[0]}
    [ "$s" = 0 ] || rc=3
    steal1=$(awk '/^cpu / { print $9 }' /proc/stat)
    total1=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)
    printf 'ROUND round=%s load1=%s steal_ticks=%s cpu_ticks=%s loadavg=%s\n' \
      "$k" "$load" "$((steal1 - steal0))" "$((total1 - total0))" "$(cat /proc/loadavg)"
    printf '\n'
  done

  printf '# per-shape and suite: median over the %s trials of each arm, and the\n' "$trials"
  printf '# median of the per-trial paired ratios.  Each shape is 1 MiB.\n'
  awk -F'[ =\t]+' '
    function sortn(a, n,   i, j, t) { for (i = 2; i <= n; i++) { t = a[i]; for (j = i - 1; j >= 1 && a[j] > t; j--) a[j+1] = a[j]; a[j+1] = t } }
    function medof(a, n) { if (n == 0) return 0; if (n % 2) return a[(n + 1) / 2]; return 0.5 * (a[n / 2] + a[n / 2 + 1]) }
    {
      round = ""; shape = ""; arm = ""; medns = ""; bytes = ""; tok = ""; rat = ""
      for (i = 1; i <= NF; i++) {
        if ($i == "round") round = $(i+1)
        else if ($i == "shape") shape = $(i+1)
        else if ($i == "arm") arm = $(i+1)
        else if ($i == "median_ns") medns = $(i+1)
        else if ($i == "bytes") bytes = $(i+1)
        else if ($i == "tokens") tok = $(i+1)
        else if ($i == "ratio") rat = $(i+1)
      }
      if (shape == "" || round == "") next
      key = shape SUBSEP round
      if (!(key in seen)) { seen[key] = 1; order[++n] = key }
      B[shape] = bytes; T[shape] = tok
      if (arm == "shipped") S[key] = medns + 0
      else if (arm == "native") N[key] = medns + 0
      else if (shape == "suite" && rat != "") R[key] = rat + 0
    }
    END {
      printf "shape\tbytes\ttokens\tshipped_ms\tnative_ms\tper_mib_ms\tratio\ttrials\n"
      for (k = 1; k <= n; k++) { split(order[k], p, SUBSEP); if (p[1] != "suite" && !(p[1] in ord)) ord[p[1]] = ++ns }
      for (si = 1; si <= ns; si++) {
        shape = ""
        for (s in ord) if (ord[s] == si) { shape = s; break }
        m = 0
        for (k = 1; k <= n; k++) {
          split(order[k], p, SUBSEP); if (p[1] != shape) continue
          key = order[k]
          sh[++m] = S[key]; na[m] = N[key]; qs[m] = (S[key] > 0 ? N[key] / S[key] : 0)
        }
        sortn(sh, m); sortn(na, m); sortn(qs, m)
        printf "%s\t%s\t%s\t%.3f\t%.3f\t%.3f\t%.4f\t%d\n", shape, B[shape], T[shape], medof(sh, m) / 1e6, medof(na, m) / 1e6, medof(na, m) / 1e6, medof(qs, m), m
      }
      m = 0; q = 0
      for (k = 1; k <= n; k++) {
        split(order[k], p, SUBSEP); if (p[1] != "suite") continue
        key = order[k]; sh2[++m] = S[key]; na2[m] = N[key]
        if (key in R) rs[++q] = R[key]
      }
      if (m > 0) {
        sortn(sh2, m); sortn(na2, m); if (q > 0) sortn(rs, q)
        printf "suite\t4194304\t-\t%.3f\t%.3f\t%.3f\t%.4f\t%d\n", medof(sh2, m) / 1e6, medof(na2, m) / 1e6, medof(na2, m) / 1e6 / 4, (q > 0 ? medof(rs, q) : 0), m
      }
    }
  ' "$rows"
  printf '\nrows: %s\n' "$rows"
fi

exit "$rc"
