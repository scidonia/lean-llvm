#!/usr/bin/env bash
# Build the Zig stage-2 walk on the worker and compare it with the shipped C
# walk through the same staging pass.
#
#   bash kernel/json/zig/build.sh --safe
#   bash kernel/json/zig/build.sh --fast
#   bash kernel/json/zig/build.sh --adapter --fast
#   bash kernel/json/zig/build.sh --matched --safe
#   bash kernel/json/zig/build.sh --matched --adapter --fast
#
# `--parity` (the default) builds the general walk (`walk_parity.zig`) with no
# lane staging defines; `--matched` builds the validate-only pair and the empty
# instance (`walk_matched.zig`) with the scored lane's staging defines and walk
# names.  Each arm compiles its walk root at `x86_64-linux-gnu
# -mcpu=x86_64_v3+pclmul` (the C build's `-march=x86-64-v3 -mpclmul`), the four
# C objects, and the differential driver.  The baseline objects and archive
# come from `probes/bench/native-tape.sh --lib-only` at the mode's
# `FLAT_VALIDATE`, unchanged; each build's own harness runs pair it with the
# same `FLAT_VALIDATE`.
#
# `--adapter` builds the Lean executable twice -- once against the baseline
# archive and once against the archive whose `tape_abi.o` is replaced by
# `tape_abi_zig.o` -- runs `--suite` and `--list` on both, and compares the
# outputs byte for byte.  The baseline archive is restored on exit.
#
# Zig is not in the dev shell; this is the pinned store path.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
work=$repo/.lake/build/zig-walk
zig=${ZIG:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}
archive=$repo/.lake/build/native-tape/libnative_tape.a
exe=$repo/.lake/build/bin/leanllvm-native-tape-check

arm=
mode=parity
adapter=0
usage() { printf 'usage: build.sh --safe|--fast [--parity|--matched] [--adapter]\n' >&2; }
for arg in "$@"; do
  case "$arg" in
    --safe) arm=safe ;;
    --fast) arm=fast ;;
    --parity) mode=parity ;;
    --matched) mode=matched ;;
    --adapter) adapter=1 ;;
    *) usage; exit 2 ;;
  esac
done
[ -n "$arm" ] || { usage; exit 2; }

die() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }

if [ "$mode" = matched ]; then
  walk_root=walk_matched.zig
  lane_validate=1
  lane_staging=(-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1
                -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1
                -DFLAT_EMPTY_WALK=1)
  walk_names=(-DFLAT_WALK_NOPOL=leanllvm_json_zig_walk_val_nopol
              -DFLAT_WALK_POL=leanllvm_json_zig_walk_val_pol
              -DFLAT_WALK_EMPTY=leanllvm_json_zig_walk_empty)
  walk_exports=val_nopol,val_pol,empty
else
  walk_root=walk_parity.zig
  lane_validate=0
  lane_staging=()
  walk_names=(-DFLAT_WALK_NOPOL=leanllvm_json_zig_walk_nopol
              -DFLAT_WALK_POL=leanllvm_json_zig_walk_pol)
  walk_exports=nopol,pol
fi

[ -x "$zig" ] || die "missing Zig at $zig"
command -v clang >/dev/null 2>&1 || die "no clang on PATH; run this under nix develop"
command -v leanc >/dev/null 2>&1 || die "no leanc on PATH; run this under nix develop"
command -v lake >/dev/null 2>&1 || die "no lake on PATH; run this under nix develop"
command -v ar >/dev/null 2>&1 || die "no ar on PATH"
command -v nm >/dev/null 2>&1 || die "no nm on PATH"

mkdir -p "$work" || die "cannot create $work"
adir=$work/$mode/$arm
rm -rf "$adir"
mkdir -p "$adir" || die "cannot create $adir"

if [ "$arm" = safe ]; then opt=ReleaseSafe; else opt=ReleaseFast; fi
cpu=x86_64_v3+pclmul

"$zig" version > "$work/zig-version.txt" 2>&1 || die "zig version failed"
"$zig" targets > "$work/zig-targets.json" 2>&1 || die "zig targets failed"
if ! grep -q 'x86_64_v3' "$work/zig-targets.json"; then
  printf 'warning: zig targets does not name x86_64_v3\n'
fi
{
  printf 'zig: %s\n' "$(cat "$work/zig-version.txt")"
  printf 'uname -m: %s\n' "$(uname -m)"
  printf 'clang: %s\n' "$(clang --version | head -1)"
  printf 'leanc --print-cflags: %s\n' "$(leanc --print-cflags)"
} > "$work/compilers.txt"
cat "$work/compilers.txt"

# The baseline archive is the shipped C build at this mode's configuration; it
# is also the differential's C side.  A copy survives so the adapter run can
# restore the path it swaps.
printf '\n# baseline: probes/bench/native-tape.sh --lib-only (FLAT_VALIDATE=%s)\n' "$lane_validate"
CC=leanc FLAT_VALIDATE="$lane_validate" bash "$repo/probes/bench/native-tape.sh" --lib-only \
  > "$work/baseline-build.txt" 2>&1 ||
  { cat "$work/baseline-build.txt" >&2; die "baseline archive build failed"; }
[ -f "$archive" ] || die "baseline archive missing at $archive"
# The mode's `flat_validate` is the configuration the Zig walk transcribes.
if ! grep -q 'mode: archive only' "$work/baseline-build.txt"; then
  cat "$work/baseline-build.txt" >&2
  die "baseline build did not report archive-only mode"
fi
cp -f "$archive" "$work/libnative_tape_baseline.a"

restored_sha=
restore_archive() {
  if [ ! -f "$work/libnative_tape_baseline.a" ]; then
    printf 'FAIL: baseline archive copy missing at %s\n' \
      "$work/libnative_tape_baseline.a" >&2
    return 1
  fi
  if ! cp -f "$work/libnative_tape_baseline.a" "$archive"; then
    printf 'FAIL: could not copy the baseline archive to %s\n' "$archive" >&2
    return 1
  fi
  want=$(sha256sum "$work/libnative_tape_baseline.a" | cut -d' ' -f1)
  have=$(sha256sum "$archive" | cut -d' ' -f1)
  if [ "$want" != "$have" ]; then
    printf 'FAIL: %s sha256=%s, baseline sha256=%s\n' "$archive" "$have" "$want" >&2
    return 1
  fi
  restored_sha=$have
  return 0
}
on_exit() {
  if ! restore_archive; then
    printf 'FAIL: the baseline archive was not restored on exit\n' >&2
    return 1
  fi
}
trap on_exit EXIT INT TERM

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")
leanflags=$(leanc --print-cflags)
# The baseline recipe is invoked as `CC=leanc`; its C objects are that driver's
# output.  The Zig arm's C objects use the same driver.
cc=${CC:-leanc}
command -v "$cc" >/dev/null 2>&1 || die "no $cc on PATH"
printf 'c compiler: %s (%s)\n' "$cc" "$("$cc" --version | head -1)"

# The Zig walk.  `-fcompiler-rt` embeds the builtin the ReleaseSafe object
# needs (`__divti3`) and the stack-probe entry (`__zig_probe_stack`), which the
# Zig object names but the Lean link does not provide from libc.  If the CPU
# model spelling is rejected, the fallback CPU spelling this build records is
# used and the deviation appended.
build_walk() {
  "$zig" build-obj "$here/$walk_root" -target x86_64-linux-gnu \
    -mcpu="$cpu" -O "$opt" -fPIC -fcompiler-rt -I "$repo/kernel/json" \
    -femit-bin="$adir/walk_$arm.o"
}
printf '\n# zig walk: %s -target x86_64-linux-gnu -mcpu=%s -O %s\n' "$walk_root" "$cpu" "$opt"
if ! build_walk 2> "$adir/walk-build.err"; then
  cat "$adir/walk-build.err" >&2
  if [ "$cpu" = x86_64_v3+pclmul ]; then
    cpu=x86_64+avx2+bmi1+bmi2+fma+lzcnt+movbe+pclmul
    printf 'deviation: -mcpu=x86_64_v3+pclmul rejected; using %s\n' "$cpu" |
      tee -a "$work/deviations.txt"
    build_walk 2> "$adir/walk-build.err" ||
      { cat "$adir/walk-build.err" >&2; die "Zig walk build failed"; }
  else
    die "Zig walk build failed"
  fi
fi

printf '\n# c helpers\n'
# The baseline archive is compiled by `CC=leanc`; the Zig arm's C translation
# units use the same driver so the shared staging and shim are the same
# compiler on both sides and a difference is the walk's.
"$cc" "${kflags[@]}" -c "$here/c_helpers.c" -o "$adir/c_helpers.o" ||
  die "c_helpers.c did not build"
printf '# staging (second entry name)\n'
"$cc" "${kflags[@]}" \
  -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_zig \
  "${lane_staging[@]}" \
  "${walk_names[@]}" \
  -c "$repo/kernel/json/tape_flat.c" -o "$adir/tape_flat_zig.o" ||
  die "tape_flat.c (zig entry) did not build"
printf '# adapter (TAPE_ABI_ZIG=1)\n'
"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 $leanflags \
  -I "$repo/kernel/json" -DTAPE_ABI_ZIG=1 \
  -c "$repo/kernel/json/tape_abi.c" -o "$adir/tape_abi_zig.o" ||
  die "tape_abi.c (TAPE_ABI_ZIG=1) did not build"

# The undefined-symbol gate.  The Zig walk may name the declared C helpers and
# libc; anything else is reported and stops the build.
undef=$(nm -u "$adir/walk_$arm.o" | awk '{print $NF}' | sort -u)
printf '\n# nm -u %s\n' "$adir/walk_$arm.o"
if [ -n "$undef" ]; then printf '%s\n' "$undef" | sed 's/^/  /'; fi
bad=$(printf '%s\n' "$undef" |
  grep -Ev '^(llzig_[A-Za-z0-9_]+|memcpy|memset|memmove|abort|write|getauxval|__tls_get_addr|_DYNAMIC|__stack_chk_fail)$' ||
  true)
if [ -n "$bad" ]; then
  printf 'GATE: unresolved symbols in the Zig walk: %s\n' "$bad" >&2
  exit 1
fi
printf '\n# nm -u %s\n' "$adir/c_helpers.o"
nm -u "$adir/c_helpers.o" | awk '{print "  " $NF}' | sort -u || true

sha256sum "$adir/walk_$arm.o" "$adir/c_helpers.o" "$adir/tape_flat_zig.o" \
  "$adir/tape_abi_zig.o" > "$adir/objects.sha256"
cat "$adir/objects.sha256"

# The Zig archive: the baseline archive with the adapter object replaced and
# the Zig objects added.
cp -f "$work/libnative_tape_baseline.a" "$adir/libnative_tape_zig.a"
ar d "$adir/libnative_tape_zig.a" tape_abi.o || die "ar d tape_abi.o failed"
ar rcs "$adir/libnative_tape_zig.a" "$adir/tape_abi_zig.o" \
  "$adir/tape_flat_zig.o" "$adir/c_helpers.o" "$adir/walk_$arm.o" ||
  die "ar rcs (zig archive) failed"
if ! ar t "$adir/libnative_tape_zig.a" | grep -x 'tape_abi_zig.o' >/dev/null; then
  die "zig archive is missing tape_abi_zig.o"
fi
if ar t "$adir/libnative_tape_zig.a" | grep -x 'tape_abi.o' >/dev/null; then
  die "zig archive still contains tape_abi.o"
fi
nm "$adir/libnative_tape_zig.a" | grep -F ' T leanllvm_json_tape_flat_zig' >/dev/null ||
  die "zig archive does not define leanllvm_json_tape_flat_zig"

# The flag and object record, written before the differential and adapter so a
# later failure still leaves an account of what was built.
{
  printf 'mode=%s\n' "$mode"
  printf 'arm=%s\n' "$arm"
  printf 'zig=%s\n' "$(cat "$work/zig-version.txt")"
  printf 'uname_m=%s\n' "$(uname -m)"
  printf 'target=x86_64-linux-gnu\n'
  printf 'mcpu=%s\n' "$cpu"
  printf 'opt=%s\n' "$opt"
  printf 'flat_validate=%s\n' "$lane_validate"
  if [ "${#lane_staging[@]}" -gt 0 ]; then
    printf 'staging_flags=%s\n' "${lane_staging[*]}"
  else
    printf 'staging_flags=none\n'
  fi
  printf 'walk_root=%s\n' "$walk_root"
  printf 'walk_exports=%s\n' "$walk_exports"
  printf 'walk_flags=build-obj %s -target x86_64-linux-gnu -mcpu=%s -O %s -fPIC -fcompiler-rt -I kernel/json\n' "$walk_root" "$cpu" "$opt"
  printf 'c_compiler=%s\n' "$cc"
  printf 'c_flags=%s\n' "${kflags[*]}"
  printf 'adapter_flags=-O2 -march=x86-64-v3 -mpclmul -std=gnu11 %s -I kernel/json -DTAPE_ABI_ZIG=1\n' "$leanflags"
  printf 'baseline_archive_sha256=%s\n' \
    "$(sha256sum "$work/libnative_tape_baseline.a" | cut -d' ' -f1)"
  printf 'zig_archive_sha256=%s\n' \
    "$(sha256sum "$adir/libnative_tape_zig.a" | cut -d' ' -f1)"
  cat "$adir/objects.sha256"
  printf 'deviation=-fcompiler-rt embedded (resolves __divti3 in ReleaseSafe and __zig_probe_stack)\n'
} > "$adir/flags.txt"
printf '\n# %s\n' "$adir/flags.txt"
cat "$adir/flags.txt"

# The differential: both producers in one process over every corpus document,
# the four one-MiB shapes, and the generated cases.
find "$repo/tests/json/corpus" -type f | sort > "$work/corpus.list"
printf '\n# corpus manifest: %s documents (%s)\n' \
  "$(wc -l < "$work/corpus.list")" \
  "$(sha256sum "$work/corpus.list" | cut -d' ' -f1)"
diffflags=(-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I "$repo/kernel/json")
clang "${diffflags[@]}" -c "$here/diff_driver.c" -o "$adir/diff_driver.o" ||
  die "diff_driver.c did not build"
clang "${diffflags[@]}" "$adir/diff_driver.o" "$adir/walk_$arm.o" \
  "$adir/c_helpers.o" "$adir/tape_flat_zig.o" \
  "$work/libnative_tape_baseline.a" -o "$adir/diff_driver" ||
  die "diff_driver link failed"
printf '# differential: %s\n' "$adir/diff_driver"
"$adir/diff_driver" "$work/corpus.list" > "$adir/differential.txt" 2>&1
diff_rc=$?
rows=$(grep -c '^row ' "$adir/differential.txt" || true)
printf 'differential rows: %s\n' "$rows"
tail -2 "$adir/differential.txt"
if [ "$diff_rc" != 0 ]; then
  cat "$adir/differential.txt" >&2
  die "differential diverged (exit $diff_rc)"
fi
if ! tail -1 "$adir/differential.txt" | grep -F 'divergences=0' >/dev/null; then
  cat "$adir/differential.txt" >&2
  die "differential did not report divergences=0"
fi

# The adapter selection, through the unchanged public Lean entry.
if [ "$adapter" = 1 ]; then
  command -v systemd-run >/dev/null 2>&1 || die "no systemd-run on PATH"
  # Already inside the dev shell: the scope wraps `lake` itself.  If the
  # worker's user bus is unavailable (no `/run/user/<uid>`), the scope cannot
  # start; the build then runs directly under the active shell and the
  # deviation is recorded.
  lake_build() {
    local log=$1
    if ( cd "$repo" &&
         XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/run/user/$(id -u)} \
           systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=4G \
           --quiet lake build leanllvm-native-tape-check ) > "$log" 2>&1; then
      return 0
    fi
    printf 'deviation: systemd-run --user scope unavailable or terminated; lake build run directly under the active dev shell (worker 125G)\n' \
      | tee -a "$work/deviations.txt" >> "$log"
    ( cd "$repo" && lake build leanllvm-native-tape-check ) >> "$log" 2>&1
  }
  printf '\n# adapter: C archive\n'
  cp -f "$work/libnative_tape_baseline.a" "$archive" ||
    die "could not install the C archive at $archive"
  rm -f "$exe"
  lake_build "$adir/c-build.txt" ||
    { tail -20 "$adir/c-build.txt" >&2; die "lake build (C archive) failed"; }
  [ -x "$exe" ] || die "C-linked exe missing"
  cp -f "$exe" "$adir/exe-c"
  "$adir/exe-c" --suite > "$adir/c-suite.txt" 2>&1
  c_suite_rc=$?
  "$adir/exe-c" --list "$work/corpus.list" > "$adir/c-list.txt" 2>&1
  c_list_rc=$?
  printf 'c: suite rc=%s list rc=%s\n' "$c_suite_rc" "$c_list_rc"

  printf '\n# adapter: Zig archive\n'
  cp -f "$adir/libnative_tape_zig.a" "$archive" ||
    die "could not install the Zig archive at $archive"
  rm -f "$exe"
  lake_build "$adir/zig-build.txt" ||
    { tail -20 "$adir/zig-build.txt" >&2; die "lake build (Zig archive) failed"; }
  [ -x "$exe" ] || die "Zig-linked exe missing"
  cp -f "$exe" "$adir/exe-zig"
  "$adir/exe-zig" --suite > "$adir/zig-suite.txt" 2>&1
  z_suite_rc=$?
  "$adir/exe-zig" --list "$work/corpus.list" > "$adir/zig-list.txt" 2>&1
  z_list_rc=$?
  printf 'zig: suite rc=%s list rc=%s\n' "$z_suite_rc" "$z_list_rc"
  if [ "$c_suite_rc" != "$z_suite_rc" ] || [ "$c_list_rc" != "$z_list_rc" ]; then
    die "adapter run exit statuses differ"
  fi

  cmp -s "$adir/c-suite.txt" "$adir/zig-suite.txt" ||
    die "--suite output differs between the C and Zig archives"
  cmp -s "$adir/c-list.txt" "$adir/zig-list.txt" ||
    die "--list output differs between the C and Zig archives"
  printf 'adapter: --suite and --list outputs are byte-identical\n'
  tail -1 "$adir/zig-suite.txt"
  tail -1 "$adir/zig-list.txt"

  objdump -dr "$adir/tape_abi_zig.o" |
    grep -F leanllvm_json_tape_flat_zig > "$adir/adapter-reloc.txt" || true
  nm "$adir/exe-zig" |
    grep -F ' T leanllvm_json_tape_flat_zig' > "$adir/adapter-symbol.txt" || true
  [ -s "$adir/adapter-reloc.txt" ] ||
    die "tape_abi_zig.o does not name the Zig producer"
  [ -s "$adir/adapter-symbol.txt" ] ||
    die "the Zig-linked exe does not export the Zig producer"
  printf '# relocation in tape_abi_zig.o:\n'
  head -3 "$adir/adapter-reloc.txt"
  printf '# exported by the Zig-linked exe:\n'
  cat "$adir/adapter-symbol.txt"

  if ! restore_archive; then
    die "baseline archive restore failed"
  fi
  printf 'adapter: baseline archive restored (sha256=%s)\n' "$restored_sha"
fi

# The repository's differential and benchmark harnesses, when present: the Zig
# producer as one relocatable object, named through EXTRA_OBJS.  Neither path is
# edited.  The differential harness carries its own provenance guards -- its
# corpus and a base tree whose `tape_abi.c` matches HEAD -- and accepts the
# documented `TAPE_ABI_ZIG` selection delta, so an adapter tree is a supported
# input; a refusal is still reported as `harness_rc` and a first reason rather
# than failing this build.
for h in kernel/json/diff/differential.sh kernel/json/bench/baseline.sh; do
  if [ -f "$repo/$h" ]; then
    printf '\n# harness: %s\n' "$h"
    log=$adir/harness-$(basename "$h" .sh).txt
    ld -r -o "$adir/zig_entry.o" "$adir/walk_$arm.o" "$adir/c_helpers.o" \
      "$adir/tape_flat_zig.o" || die "ld -r for EXTRA_OBJS failed"
    rc=0
    EXTRA_OBJS="$adir/zig_entry.o" FLAT_VALIDATE="$lane_validate" \
      bash "$repo/$h" > "$log" 2>&1 || rc=$?
    printf 'harness_rc=%s\n' "$rc"
    if [ "$rc" -eq 0 ]; then
      printf 'harness: %s passed\n' "$h"
    else
      reason=$(grep -m1 -E '^(SETUP|BUILD|FAIL|ERROR):' "$log" || head -1 "$log")
      printf 'harness: %s reported %s\n' "$h" "$reason"
      printf 'harness_first_refusal=%s\n' "$reason"
    fi
  else
    printf '\n# harness: %s not present\n' "$h"
  fi
done

printf '\n# done: %s (%s)\n' "$arm" "$opt"
