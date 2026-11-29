#!/usr/bin/env bash
# Build and run the competitive structural benchmark, arm A.
#
#   nix develop -c bash probes/bench/structural-bench.sh --build --all \
#       --corpus ~/bench/corpus --manifest ~/bench/manifest.tsv
#
# What it does, in order: checks the manifest's pinned sha256 and every document
# it names; rebuilds the native tape archive with `native-tape.sh --lib-only`
# (same objects and flags as the paired native instrument); compiles the
# address observable; relinks the arm-A exe; emits the four one-MiB shapes; runs
# the *independent* tree-walk oracle over the corpus and the shapes; checks the
# reference oracle, the pinned fold vectors and the no-reuse self-check; then
# times the held-out population, the shapes, the small documents and the
# refusals in separate rows.
#
# Every timed call runs under `taskset` on `CPU` (default 0).  The rows in
# `rows.tsv` are labelled `run=<LABEL>`; this script's rows are indicative
# unless a reserved host and the captain's pin say otherwise.  The competitive
# gate belongs to the timing worker.
#
# Arguments:
#   --build            build the archive, observable and exe (otherwise run only)
#   --check            run the oracle/self-check modes only
#   --rows             run the timed modes only
#   --all              both (default when neither --check nor --rows is given)
#   --corpus DIR       corpus directory (required; also CORPUS=)
#   --manifest TSV     manifest.tsv (required; also MANIFEST=)
#   --label NAME       row label (default indicative-bench-harness)
#   --cpu N            pinned CPU (default 0; also CPU=)
#   --reps N           samples per document (default 21; also REPS=)
#   --batch N          calls per small-document sample (default 1000; also BATCH=)
#   --rounds N         timed rounds (default 1; also ROUNDS=)
#   --work DIR         artifact directory (default probes/bench/structural/run-…)
#   --arm-b            use STRUCTURAL_PAIR_BIN instead of the arm-A exe; the
#                      paired build belongs to the adapter lane
#
# Environment: CC (leanc), OPT (-O2), CPU, REPS, BATCH, ROUNDS, LABEL, WORK.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)

pinned_manifest=768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae

cc=${CC:-clang}
kernel_cc=${KERNEL_CC:-$cc}
lean_cc=${LEAN_CC:-leanc}
opt=${OPT:--O2}
cpu=${CPU:-0}
reps=${REPS:-21}
batch=${BATCH:-1000}
rounds=${ROUNDS:-1}
label=${LABEL:-indicative-bench-harness}
corpus=${CORPUS:-}
manifest=${MANIFEST:-}
work=${WORK:-}
arm_b=${STRUCTURAL_PAIR_BIN:-}
bin=$repo/.lake/build/bin/leanllvm-json-structural-bench
lib=$repo/.lake/build/native-tape/libnative_tape.a
obs=$repo/.lake/build/structural/structural_ptr.o

build=0
check=0
rows=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --build) build=1; shift ;;
    --check) check=1; shift ;;
    --rows) rows=1; shift ;;
    --all) check=1; rows=1; shift ;;
    --arm-b) [ -n "$arm_b" ] || { echo "structural-bench: --arm-b needs STRUCTURAL_PAIR_BIN; the paired build is the adapter lane's" >&2; exit 3; }; shift ;;
    --corpus) corpus=${2:-}; shift 2 ;;
    --manifest) manifest=${2:-}; shift 2 ;;
    --label) label=${2:-}; shift 2 ;;
    --cpu) cpu=${2:-0}; shift 2 ;;
    --reps) reps=${2:-21}; shift 2 ;;
    --batch) batch=${2:-1000}; shift 2 ;;
    --rounds) rounds=${2:-1}; shift 2 ;;
    --work) work=${2:-}; shift 2 ;;
    -h|--help) sed -n '2,40p' "$0"; exit 0 ;;
    *) echo "structural-bench: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ "$check" = 1 ] || [ "$rows" = 1 ] || { check=1; rows=1; }

die() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }

[ -n "$corpus" ] || die "--corpus is required (the defaults are tied to one workstation)"
[ -n "$manifest" ] || die "--manifest is required"
[ -d "$corpus" ] || die "no corpus directory: $corpus"
[ -f "$manifest" ] || die "no manifest: $manifest"

if [ -z "$work" ]; then
  work=$repo/probes/bench/structural/run-$(hostname)-$(date +%Y%m%dT%H%M%S)
fi
mkdir -p "$work" || die "cannot create $work"

if [ "$build" = 1 ]; then
  command -v "$kernel_cc" >/dev/null 2>&1 || die "no $kernel_cc on PATH; run this under nix develop"
  command -v "$lean_cc" >/dev/null 2>&1 || die "no $lean_cc on PATH; run this under nix develop"
  command -v lake >/dev/null 2>&1 || die "no lake on PATH; run this under nix develop"

  printf '# build\n'
  CC=$kernel_cc bash "$here/native-tape.sh" --lib-only || die "native tape archive did not build"

  mkdir -p "$repo/.lake/build/structural"
  leanflags=$("$lean_cc" --print-cflags)
  "$lean_cc" "$opt" -march=x86-64-v3 -std=gnu11 $leanflags \
    -c "$here/structural_ptr.c" -o "$obs" || die "structural_ptr.c did not build"

  # A rebuilt archive alone leaves the old binary in place: remove the exe so
  # the link is this run's link step.
  rm -f "$bin"
  ( cd "$repo" && lake build leanllvm-json-structural-bench \
      LeanLLVM.JSON.StructuralArmB ) ||
    die "lake build leanllvm-json-structural-bench failed"
  [ -x "$bin" ] || die "absent: $bin"
  printf 'exe: %s (sha256=%s)\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
  printf 'archive: %s (sha256=%s)\n' "$lib" "$(sha256sum "$lib" | cut -d' ' -f1)"
  printf 'observable: %s (sha256=%s)\n' "$obs" "$(sha256sum "$obs" | cut -d' ' -f1)"
  printf '\n'
fi

if [ -n "$arm_b" ]; then
  [ -x "$arm_b" ] || die "STRUCTURAL_PAIR_BIN is not executable: $arm_b"
  bin=$arm_b
else
  [ -x "$bin" ] || die "absent: $bin (use --build)"
fi

# --- the corpus is pinned before any clock -------------------------------------------------

got=$(sha256sum "$manifest" | cut -d' ' -f1)
[ "$got" = "$pinned_manifest" ] ||
  die "manifest sha256=$got, pinned $pinned_manifest"
awk -F'\t' 'NR > 1 && NF >= 6 { print $6 "  " $1 }' "$manifest" > "$work/sums.txt"
( cd "$corpus" && sha256sum -c "$work/sums.txt" ) > "$work/sha256.txt" 2>&1 ||
  { cat "$work/sha256.txt" >&2; die "a corpus document does not match the manifest"; }
printf 'corpus: %s documents verified against manifest sha256=%s\n' \
  "$(wc -l < "$work/sums.txt")" "$got"

# --- the independent oracle ---------------------------------------------------------------

mkdir -p "$work/shapes"
"$bin" --mode emit-shapes --dir "$work/shapes" > "$work/shapes.txt" ||
  die "emit-shapes failed"
python3 "$here/structural-oracle.py" --corpus "$corpus" --manifest "$manifest" \
  --shapes "$work/shapes" --out "$work/expect.tsv" > "$work/oracle.txt" ||
  { cat "$work/oracle.txt" >&2; die "the independent oracle failed"; }
printf 'independent oracle rows: %s\n' "$(wc -l < "$work/expect.tsv")"

# --- host record --------------------------------------------------------------------------

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'cc_kernel=%s (%s)\n' "$kernel_cc" "$("$kernel_cc" --version 2>/dev/null | head -1)"
  printf 'cc_lean=%s\n' "$lean_cc"
  printf 'opt=%s\n' "$opt"
  printf 'reps=%s batch=%s rounds=%s\n' "$reps" "$batch" "$rounds"
  printf 'manifest_sha256=%s\n' "$got"
  printf 'exe_sha256=%s\n' "$(sha256sum "$bin" | cut -d' ' -f1)"
  printf 'archive_sha256=%s\n' "$(sha256sum "$lib" | cut -d' ' -f1)"
} > "$work/meta.txt"
cat "$work/meta.txt"
printf '\n'

run_mode() {
  local mode=$1; shift
  taskset -c "$cpu" "$bin" --mode "$mode" --corpus "$corpus" --manifest "$manifest" \
    --expect "$work/expect.tsv" --run "$label" --reps "$reps" --batch "$batch" "$@"
}

# --- checks (no clock) ---------------------------------------------------------------------

rc=0
if [ "$check" = 1 ]; then
  {
    printf '# checks: pinned fold vectors, the reference oracle, the independent oracle,\n'
    printf '# the no-reuse self-check.  No timed row is in this block.\n'
  } > "$work/check.txt"
  run_mode self-check >> "$work/check.txt" 2>&1
  s1=$?
  run_mode check >> "$work/check.txt" 2>&1
  s2=$?
  cat "$work/check.txt"
  [ "$s1" = 0 ] || rc=1
  [ "$s2" = 0 ] || rc=1
  printf '\n'
fi

# --- timed rows -----------------------------------------------------------------------------

if [ "$rows" = 1 ]; then
  {
    printf '# INDICATIVE ROWS.  Not the competitive gate: these ran on %s, pinned to CPU %s,\n' \
      "$(hostname)" "$cpu"
    printf '# while this lane kept working.  The gate belongs to the reserved timing host\n'
    printf '# after the captain pins the integrated harness; do not divide these.\n'
    printf '# run=%s\n' "$label"
  } > "$work/rows.tsv"

  for k in $(seq 1 "$rounds"); do
    load0=$(cut -d' ' -f1 /proc/loadavg)
    steal0=$(awk '/^cpu / { print $9 }' /proc/stat)
    total0=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)

    run_mode bench --set heldout >> "$work/rows.tsv"
    r1=$?
    run_mode shapes >> "$work/rows.tsv"
    r2=$?
    run_mode small >> "$work/rows.tsv"
    r3=$?
    run_mode reject >> "$work/rows.tsv"
    r4=$?

    steal1=$(awk '/^cpu / { print $9 }' /proc/stat)
    total1=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)
    printf 'ROUND round=%s load1=%s steal_ticks=%s cpu_ticks=%s loadavg=%s\n' \
      "$k" "$load0" "$((steal1 - steal0))" "$((total1 - total0))" "$(cat /proc/loadavg)" \
      | tee -a "$work/rows.tsv"
    for s in "$r1" "$r2" "$r3" "$r4"; do [ "$s" = 0 ] || rc=1; done
  done
fi

printf '\nwork: %s\n' "$work"
[ "$rc" = 0 ] || printf 'structural-bench: a check or row failed; see %s\n' "$work" >&2
exit "$rc"
