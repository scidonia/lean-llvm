#!/usr/bin/env bash
# run.sh -- run the flat producer's paired rounds.
#
#   CORPUS=DIR [WORK=DIR] [ROUNDS=6] [REPS=21] [CPU=0] \
#       bash probes/bench/flat/run.sh
#
# CORPUS holds dense-1m.json, nested-1m.json, escaped-32k.json, config-16k.json
# and api-64k.json.  One process runs every round pinned to CPU 0; the arms
# alternate order by round; load, steal and the reported MHz are recorded at
# each round's boundaries.  The executable and archive hashes are recorded
# beside the rows.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
bin=$repo/.lake/build/flat/flat-bench
corpus=${CORPUS:-}
work=${WORK:-}
cpu=${CPU:-0}
reps=${REPS:-21}
rounds=${ROUNDS:-6}

[ -n "$corpus" ] && [ -d "$corpus" ] || {
  echo "SETUP: CORPUS=DIR is required" >&2; exit 2; }
[ -x "$bin" ] || { echo "SETUP: run probes/bench/flat/build.sh first" >&2; exit 2; }

if [ -z "$work" ]; then
  work=$repo/probes/bench/flat/run-$(hostname)-$(date +%Y%m%dT%H%M%S)
fi
mkdir -p "$work"

docs=(dense-1m.json nested-1m.json escaped-32k.json config-16k.json api-64k.json)
args=()
for d in "${docs[@]}"; do
  [ -f "$corpus/$d" ] || { echo "SETUP: no $corpus/$d" >&2; exit 2; }
  args+=("$corpus/$d")
done

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' \
      "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'reps=%s rounds=%s\n' "$reps" "$rounds"
  printf 'governor=%s\n' \
      "$(cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || echo n/a)"
  printf 'isa_flags=%s\n' \
      "$(grep -m1 '^flags' /proc/cpuinfo | cut -d: -f2 | tr ' ' '\n' | \
         grep -E '^(avx2|avx512f|avx512bw|avx512vl|avx512vbmi|pclmulqdq)$' | \
         sort -u | tr '\n' ' ')"
  for d in "${docs[@]}"; do
    printf 'doc_sha256=%s %s\n' "$(sha256sum "$corpus/$d" | cut -d' ' -f1)" "$d"
  done
  printf 'exe_sha256=%s\n' "$(sha256sum "$bin" | cut -d' ' -f1)"
  for a in measured h r e f ne ns s1; do
    printf '%s_archive_sha256=%s\n' "$a" \
        "$(sha256sum "$repo/.lake/build/flat/$a/libflat.a" | cut -d' ' -f1)"
  done
  printf 'cc=%s\n' "$(clang --version | head -1)"
} | tee "$work/meta.txt"

echo "== rounds =="
taskset -c "$cpu" "$bin" --reps "$reps" --rounds "$rounds" "${args[@]}" \
    | tee "$work/rounds.tsv"
rc=${PIPESTATUS[0]}
[ "$rc" = 0 ] || { echo "SETUP: rounds failed (rc=$rc)" >&2; exit 3; }

echo "== analysis =="
python3 "$here/analyze.py" "$work" | tee "$work/analysis.txt"
echo "done: $work"
