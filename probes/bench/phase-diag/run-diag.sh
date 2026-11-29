#!/usr/bin/env bash
# Build and run the arm-A phase probe on the reserved host.
#
#   nix develop --command bash probes/bench/phase-diag/run-diag.sh --build
#   nix develop --command bash probes/bench/phase-diag/run-diag.sh --run \
#       --corpus ~/diag/corpus/corpus --manifest ~/diag/corpus/manifest.tsv \
#       --expect <expect.tsv> --pair <pair exe>
#
# The probe compiles its own copy of `kernel/json/tape_native.c` once per sink
# variant, each including the measured `kernel/json/tape_walk.c` directly (the
# measured entry's own `TAPE_WALK_DIRECT` inclusion, with the brackets and the
# ablations), beside the unmodified proved units they call.  The measured
# archive is never rebuilt here: `--build` compiles the probe only, and `--run`
# uses the pair executable `structural-bench.sh` and `lake build` produced.
#
# `measured-hashes.txt` records the measured units' C sources and objects (from
# `--measured`, default this tree); the diffs of the probe copies against those
# sources are the whole diagnostic modification, and are recorded beside the
# probe's own binary hashes.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
measured=${MEASURED:-$repo}

work=${WORK:-$HOME/diag/work/phase}
cpu=${CPU:-0}
reps=${REPS:-15}
rounds=${ROUNDS:-4}
cc=${CC:-clang}
cxx=${CXX:-clang++}
dev=${SIMDJSON_DEV:-/nix/store/m2i8165bayxxgzj3fbvdg6gihz6na93d-simdjson-5.0.5-dev}
lib=${SIMDJSON_LIB:-/nix/store/jglxdk9y0yfk3mc9dbr675pfmv42a89y-simdjson-5.0.5}
pair=${PAIR:-$repo/.lake/build/bin/leanllvm-json-structural-pair}
corpus=${CORPUS:-$HOME/diag/corpus/corpus}
manifest=${MANIFEST:-$HOME/diag/corpus/manifest.tsv}
expect=${EXPECT:-$repo/probes/bench/structural/run-gate-competitive-01a21253-20261129/preflight/expect.tsv}

do_build=0
do_run=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --build) do_build=1; shift ;;
    --run) do_run=1; shift ;;
    --all) do_build=1; do_run=1; shift ;;
    --work) work=${2:-}; shift 2 ;;
    --corpus) corpus=${2:-}; shift 2 ;;
    --manifest) manifest=${2:-}; shift 2 ;;
    --expect) expect=${2:-}; shift 2 ;;
    --pair) pair=${2:-}; shift 2 ;;
    --measured) measured=${2:-}; shift 2 ;;
    --reps) reps=${2:-}; shift 2 ;;
    --rounds) rounds=${2:-}; shift 2 ;;
    -h|--help) sed -n '2,20p' "$0"; exit 0 ;;
    *) echo "run-diag: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ "$do_build" = 1 ] || [ "$do_run" = 1 ] || do_build=1

die() { printf 'DIAG: %s\n' "$*" >&2; exit 2; }

mkdir -p "$work" || die "cannot create $work"
out=$repo/.lake/build/phase-diag

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json" -I "$here")

build() {
  rm -rf "$out"
  mkdir -p "$out"
  printf 'compiler: %s\n' "$("$cc" --version | head -1)"
  printf 'cxx: %s\n' "$("$cxx" --version | head -1)"

  for f in s1_block entry escape utf8; do
    "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" -o "$out/$f.o" ||
      die "$f.c did not build"
  done
  # The measured entry under a renamed symbol: no brackets, no ablations.
  "$cc" "${kflags[@]}" -Dleanllvm_json_tape=leanllvm_json_tape_bare \
    -c "$repo/kernel/json/tape_native.c" -o "$out/tape_native_bare.o" ||
    die "the bare entry did not build"
  # One translation unit per sink variant: the walk is included directly in
  # each, exactly as the measured entry includes it, and the walk's own
  # external symbols are renamed so the four can be linked together.
  for v in real nochar count stats; do
    case "$v" in
      real)   dv=0 ;;
      nochar) dv=1 ;;
      count)  dv=2 ;;
      stats)  dv=3 ;;
    esac
    "$cc" "${kflags[@]}" -DDIAG_VARIANT="$dv" -Ddiag_tape="diag_tape_$v" \
      -Dleanllvm_json_walk="leanllvm_json_walk_$v" \
      -Dleanllvm_json_stage2_lib="leanllvm_json_stage2_lib_$v" \
      -c "$here/diag_tape.c" -o "$out/diag_tape_$v.o" ||
      die "diag_tape.c ($v) did not build"
  done
  # The expander replayed over a call's own records; its external symbols are
  # renamed so the stage2 text can coexist with the walk's copies.
  "$cc" "${kflags[@]}" -Dnum_el_el1=num_el_el1_rp \
    -c "$here/diag_expand.c" -o "$out/diag_expand.o" ||
    die "diag_expand.c did not build"
  "$cc" "${kflags[@]}" -c "$here/diag_native_main.c" -o "$out/diag_main.o" ||
    die "diag_native_main.c did not build"
  "$cc" -O2 -march=x86-64-v3 -o "$out/diag_native" "$out"/*.o -lm ||
    die "diag_native did not link"

  "$cxx" -O3 -march=x86-64-v3 -mpclmul -std=c++17 -falign-loops=64 \
    -falign-functions=64 -I "$dev/include" -I "$here" \
    "$here/diag_simdjson.cc" -o "$out/diag_simdjson" \
    -L"$lib/lib" -lsimdjson -Wl,-rpath,"$lib/lib" ||
    die "diag_simdjson did not build"

  sha256sum "$out"/diag_native "$out"/diag_simdjson "$out"/*.o \
    > "$work/diag-hashes.txt"
  diff -u "$repo/kernel/json/tape_native.c" "$here/diag_tape.c" \
    > "$work/diag_tape.diff"
  # The probe's copies of the proved units are the measured sources; the build
  # directory's object hashes are compared with the measured archive's below.
  for f in s1_block entry escape utf8; do
    printf 'probe_%s_sha256=%s\n' "$f" \
      "$(sha256sum "$out/$f.o" | cut -d' ' -f1)"
  done > "$work/probe-unit-objects.txt"
  sha256sum "$measured"/kernel/json/{s1_block,entry,escape,utf8,tape_native,tape_walk,tape_abi}.c \
    > "$work/measured-sources.txt"
  sha256sum "$measured"/kernel/json/{s1_block,entry,escape,utf8,tape_native,tape_bodyscan,tape_sink}.h \
    >> "$work/measured-sources.txt"
  {
    printf 'measured_tree=%s\n' "$measured"
    printf 'pair=%s\n' "$pair"
    printf 'pair_sha256=%s\n' "$(sha256sum "$pair" | cut -d' ' -f1)"
    printf 'archive=%s\n' "$measured/.lake/build/native-tape/libnative_tape.a"
    printf 'archive_sha256=%s\n' \
      "$(sha256sum "$measured/.lake/build/native-tape/libnative_tape.a" | cut -d' ' -f1)"
    for o in entry escape s1_block tape_abi tape_native utf8; do
      printf 'object_%s_sha256=%s\n' "$o" \
        "$(sha256sum "$measured/.lake/build/native-tape/$o.o" | cut -d' ' -f1)"
    done
    printf 'adapter_archive_sha256=%s\n' \
      "$(sha256sum "$measured/.lake/build/simdjson-adapter/libll_simdjson_lean.a" | cut -d' ' -f1)"
  } > "$work/measured-hashes.txt"
  cat "$work/diag-hashes.txt"
  cat "$work/measured-hashes.txt"
}

if [ "$do_build" = 1 ]; then
  build
fi

mkdir -p "$work/shapes"
"$pair" --mode emit-shapes --dir "$work/shapes" > "$work/shapes-emitted.txt" ||
  die "emit-shapes failed"
sha256sum "$work"/shapes/*.json >> "$work/shapes-emitted.txt"

list=$work/documents.txt
: > "$list"
for d in api-64k config-16k escaped-32k geo-64k log-64k unicode-32k; do
  printf '%s\t%s\n' "$d.json" "$corpus/heldout/$d.json" >> "$list"
done
for d in dense-1m escaped-1m nested-1m numeric-1m; do
  printf '%s\t%s\n' "$d.json" "$work/shapes/$d.json" >> "$list"
done
cat "$list"

stat_steal() { awk '/^cpu / { print $9 }' /proc/stat; }
stat_steal0() { awk '/^cpu0 / { print $9 }' /proc/stat; }
mhz() { awk -F: '/^cpu MHz/ { sub(/^ /, "", $2); printf "%s ", $2 }' /proc/cpuinfo; }

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'reps=%s rounds=%s\n' "$reps" "$rounds"
  printf 'corpus=%s\n' "$corpus"
  printf 'manifest_sha256=%s\n' "$(sha256sum "$manifest" | cut -d' ' -f1)"
  printf 'expect=%s\n' "$expect"
} > "$work/meta.txt"
cat "$work/meta.txt"

if [ "$do_run" = 1 ]; then
  for k in $(seq 1 "$rounds"); do
    if [ $((k % 2)) = 1 ]; then order=ab; else order=ba; fi
    load0=$(cut -d' ' -f1 /proc/loadavg)
    s0=$(stat_steal); s00=$(stat_steal0); m0=$(mhz)
    printf 'ROUND k=%s order=%s load0=%s mhz="%s"\n' "$k" "$order" "$load0" "$m0" \
      > "$work/round-$k-meta.txt"
    printf 'ROUND k=%s order=%s load0=%s mhz="%s"\n' "$k" "$order" "$load0" "$m0"

    taskset -c "$cpu" "$out/diag_native" --list "$list" --expect "$expect" \
      --reps "$reps" > "$work/native-r$k.tsv" 2> "$work/native-r$k.err"
    printf 'native rc=%s\n' "$?" | tee -a "$work/round-$k-meta.txt"

    taskset -c "$cpu" "$out/diag_simdjson" --list "$list" --expect "$expect" \
      --reps "$reps" > "$work/simdjson-r$k.tsv" 2> "$work/simdjson-r$k.err"
    printf 'simdjson rc=%s\n' "$?" | tee -a "$work/round-$k-meta.txt"

    : > "$work/pair-r$k.tsv"
    if [ "$order" = ba ]; then export STRUCTURAL_ORDER=ba; else unset STRUCTURAL_ORDER; fi
    taskset -c "$cpu" "$pair" --mode bench --set heldout --corpus "$corpus" \
      --manifest "$manifest" --expect "$expect" --run "diag-r$k-$order" \
      --reps "$reps" --batch 1000 >> "$work/pair-r$k.tsv" 2>&1
    taskset -c "$cpu" "$pair" --mode shapes --corpus "$corpus" \
      --manifest "$manifest" --expect "$expect" --run "diag-r$k-$order" \
      --reps "$reps" --batch 1000 >> "$work/pair-r$k.tsv" 2>&1
    taskset -c "$cpu" "$pair" --mode small --corpus "$corpus" \
      --manifest "$manifest" --expect "$expect" --run "diag-r$k-$order" \
      --reps "$reps" --batch 1000 >> "$work/pair-r$k.tsv" 2>&1

    s1=$(stat_steal); s01=$(stat_steal0); m1=$(mhz)
    printf 'round=%s load1=%s cpu0_steal_ticks=%s all_steal_ticks=%s mhz_after="%s"\n' \
      "$k" "$(cut -d' ' -f1 /proc/loadavg)" "$((s01 - s00))" \
      "$((s1 - s0))" "$m1" | tee -a "$work/round-$k-meta.txt"
  done
fi

printf 'work: %s\n' "$work"
