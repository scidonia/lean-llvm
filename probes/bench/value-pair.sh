#!/usr/bin/env bash
# value-pair.sh -- build and run the delivery instrument.
#
#   nix develop -c env KERNEL_CC=clang SIMDJSON_DEV=<dev> SIMDJSON_LIB=<lib> \
#     bash probes/bench/value-pair.sh --build --all
#
# The measured pair is bytes -> one Lean `LeanLLVM.JSON.Value`, built by our
# native tape's materialiser and by simdjson's adapter + the same materialiser.
# The conversion from each parser's output into that value is inside the timed
# region on both sides.
#
# Rows per document and round:
#
#   A-native parse      the native tape entry (parse + validation)
#   A-native delivery   parse + materialise into `Value`
#   B-simdjson iterate  simdjson `iterate` (stage 1 only)
#   B-simdjson stream   ondemand walk that emits the shared packed records
#   B-simdjson delivery stream + the same materialiser
#   B-simdjson-dom parse the DOM parse-only row (the endpoint gate's comparator)
#   R-reference ...     `parseBytes` and `parseBytes` + `decodeTape` (round 1)
#
# Every document's three values must share a digest before it is timed; a
# mismatch stops the run.
#
# Environment: KERNEL_CC/CXX (clang), SIMDJSON_DEV, SIMDJSON_LIB, CPU (0),
# REPS (21), REF_REPS (3), ROUNDS (6), LABEL, WORK.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)

pinned_manifest=890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2

cc=${KERNEL_CC:-clang}
cxx=${CXX:-clang++}
opt=${OPT:--O3}
cpu=${CPU:-0}
reps=${REPS:-21}
ref_reps=${REF_REPS:-3}
rounds=${ROUNDS:-6}
label=${LABEL:-value-pair}
corpus=${CORPUS:-$repo/probes/bench/flat/corpus}
manifest=${MANIFEST:-$corpus/manifest.tsv}
work=${WORK:-$repo/probes/bench/value-pair/run-$(hostname)-$(date +%Y%m%dT%H%M%S)}

build=0
check=0
rows=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --build) build=1; shift ;;
    --check) check=1; shift ;;
    --rows) rows=1; shift ;;
    --all) check=1; rows=1; shift ;;
    --corpus) corpus=${2:-}; shift 2 ;;
    --manifest) manifest=${2:-}; shift 2 ;;
    --label) label=${2:-}; shift 2 ;;
    --cpu) cpu=${2:-0}; shift 2 ;;
    --reps) reps=${2:-21}; shift 2 ;;
    --ref-reps) ref_reps=${2:-3}; shift 2 ;;
    --rounds) rounds=${2:-6}; shift 2 ;;
    --work) work=${2:-}; shift 2 ;;
    -h|--help) sed -n '2,40p' "$0"; exit 0 ;;
    *) echo "value-pair: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ "$check" = 1 ] || [ "$rows" = 1 ] || { check=1; rows=1; }

die() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }

[ -n "${SIMDJSON_DEV:-}" ] || die "set SIMDJSON_DEV to the simdjson 5.0.5 dev output"
[ -n "${SIMDJSON_LIB:-}" ] || die "set SIMDJSON_LIB to the simdjson 5.0.5 lib output"
[ -f "$SIMDJSON_DEV/include/simdjson.h" ] || die "absent $SIMDJSON_DEV/include/simdjson.h"
[ -f "$SIMDJSON_LIB/lib/libsimdjson.so" ] || die "absent $SIMDJSON_LIB/lib/libsimdjson.so"
[ -d "$corpus" ] || die "no corpus directory: $corpus"
[ -f "$manifest" ] || die "no manifest: $manifest"

mkdir -p "$work" || die "cannot create $work"

bin=$repo/.lake/build/bin/leanllvm-json-value-pair
lib=$repo/.lake/build/native-tape/libnative_tape.a
vlib=$repo/.lake/build/value-pair/libll_simdjson_value.a

if [ "$build" = 1 ]; then
  command -v "$cc" >/dev/null 2>&1 || die "no $cc on PATH; run this under nix develop"
  command -v "$cxx" >/dev/null 2>&1 || die "no $cxx on PATH"
  command -v leanc >/dev/null 2>&1 || die "no leanc on PATH"
  command -v lake >/dev/null 2>&1 || die "no lake on PATH"

  printf '# build\n'
  CC=$cc OPT=$opt bash "$here/native-tape.sh" --lib-only || die "native tape archive did not build"

  lean_prefix=$(dirname "$(dirname "$(command -v lean)")")
  OUT="$repo/.lake/build/simdjson-adapter" CXX="$cxx" \
    SIMDJSON_DEV="$SIMDJSON_DEV" SIMDJSON_LIB="$SIMDJSON_LIB" \
    LEAN_INCLUDE="$lean_prefix/include" \
    bash "$here/simdjson-adapter/build.sh" || die "simdjson adapter did not build"

  mkdir -p "$repo/.lake/build/value-pair"
  "$cxx" "$opt" -march=x86-64-v3 -mpclmul -std=c++17 \
    -falign-loops=64 -falign-functions=64 -Wall -Wextra \
    -I"$SIMDJSON_DEV/include" -I"$here/simdjson-adapter" \
    -I"$lean_prefix/include" \
    -c "$here/simdjson-adapter/ll_simdjson_value.cc" \
    -o "$repo/.lake/build/value-pair/ll_simdjson_value.o" ||
    die "ll_simdjson_value.cc did not build"

  "$cc" "$opt" -march=x86-64-v3 -std=gnu11 \
    -falign-loops=64 -falign-functions=64 -Wall -Wextra \
    -I"$lean_prefix/include" -I"$repo/kernel/json" \
    -c "$here/simdjson-adapter/ll_num_lexeme.c" \
    -o "$repo/.lake/build/value-pair/ll_num_lexeme.o" ||
    die "ll_num_lexeme.c did not build"

  ar rcs "$vlib" \
    "$repo/.lake/build/simdjson-adapter/ll_simdjson_summary.o" \
    "$repo/.lake/build/simdjson-adapter/ll_simdjson_lean.o" \
    "$repo/.lake/build/value-pair/ll_simdjson_value.o" \
    "$repo/.lake/build/value-pair/ll_num_lexeme.o" ||
    die "ar failed"

  rm -f "$bin"
  ( cd "$repo" && lake build leanllvm-json-value-pair ) ||
    die "lake build leanllvm-json-value-pair failed"
  [ -x "$bin" ] || die "absent: $bin"
  printf 'exe: %s (sha256=%s)\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
  printf 'native-tape archive: %s (sha256=%s)\n' "$lib" "$(sha256sum "$lib" | cut -d' ' -f1)"
  printf 'adapter archive: %s (sha256=%s)\n' "$vlib" "$(sha256sum "$vlib" | cut -d' ' -f1)"
  printf '\n'
fi
[ -x "$bin" ] || die "absent: $bin (use --build)"

# --- the corpus is pinned before any clock -----------------------------------------

got=$(sha256sum "$manifest" | cut -d' ' -f1)
[ "$got" = "$pinned_manifest" ] ||
  die "manifest sha256=$got, pinned $pinned_manifest"
awk -F'\t' 'NR > 1 && NF >= 3 { print $3 "  " $1 }' "$manifest" > "$work/sums.txt"
( cd "$corpus" && sha256sum -c "$work/sums.txt" ) > "$work/sha256.txt" 2>&1 ||
  { cat "$work/sha256.txt" >&2; die "a corpus document does not match the manifest"; }
printf 'corpus: %s documents verified against manifest sha256=%s\n' \
  "$(wc -l < "$work/sums.txt")" "$got"

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'cc_kernel=%s (%s)\n' "$cc" "$("$cc" --version 2>/dev/null | head -1)"
  printf 'cc_adapter=%s (%s)\n' "$cxx" "$("$cxx" --version 2>/dev/null | head -1)"
  printf 'lean=%s\n' "$(lean --version)"
  printf 'simdjson_dev=%s\n' "$SIMDJSON_DEV"
  printf 'simdjson_lib=%s\n' "$SIMDJSON_LIB"
  printf 'opt=%s (kernel+adapter; Lean uses the Lake default) reps=%s ref_reps=%s rounds=%s\n' "$opt" "$reps" "$ref_reps" "$rounds"
  printf 'manifest_sha256=%s\n' "$got"
  printf 'exe_sha256=%s\n' "$(sha256sum "$bin" | cut -d' ' -f1)"
} > "$work/meta.txt"
cat "$work/meta.txt"
printf '\n'

run_bin() { taskset -c "$cpu" "$bin" "$@"; }

# --- checks (no clock) -------------------------------------------------------------

rc=0
if [ "$check" = 1 ]; then
  run_bin --mode check --corpus "$corpus" --manifest "$manifest" \
    --run "$label" > "$work/check.txt" 2>&1
  s=$?
  cat "$work/check.txt"
  [ "$s" = 0 ] || rc=1
  printf '\n'
  [ "$s" = 0 ] || { printf 'value-pair: a value digest disagreed; no rows timed\n' >&2; exit 1; }
fi

# --- timed rows --------------------------------------------------------------------

if [ "$rows" = 1 ]; then
  {
    printf '# delivery rows: ours and simdjson return the same Lean Value.\n'
    printf '# run=%s rounds=%s reps=%s cpu=%s\n' "$label" "$rounds" "$reps" "$cpu"
  } > "$work/rows.tsv"

  for k in $(seq 1 "$rounds"); do
    load0=$(cut -d' ' -f1 /proc/loadavg)
    steal0=$(awk '/^cpu / { print $9 }' /proc/stat)
    total0=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)

    if [ $((k % 2)) = 1 ]; then order=ab; else order=ba; fi
    run_bin --mode bench --corpus "$corpus" --manifest "$manifest" \
      --run "$label" --round "$k" --order "$order" \
      --reps "$reps" --ref-reps "$ref_reps" >> "$work/rows.tsv"
    s=$?
    [ "$s" = 0 ] || rc=1

    steal1=$(awk '/^cpu / { print $9 }' /proc/stat)
    total1=$(awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat)
    printf 'ROUND round=%s order=%s load1=%s steal_ticks=%s cpu_ticks=%s loadavg=%s\n' \
      "$k" "$order" "$load0" "$((steal1 - steal0))" "$((total1 - total0))" \
      "$(cat /proc/loadavg)" | tee -a "$work/rows.tsv"
  done
fi

if [ "$rows" = 1 ]; then
  python3 "$here/value-pair-summary.py" "$work/rows.tsv" | tee "$work/summary.txt"
  s=${PIPESTATUS[0]}
  [ "$s" = 0 ] || rc=1
fi

printf '\nwork: %s\n' "$work"
[ "$rc" = 0 ] || printf 'value-pair: a check or row failed; see %s\n' "$work" >&2
exit "$rc"
