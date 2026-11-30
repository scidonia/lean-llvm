#!/usr/bin/env bash
# run.sh -- paired rounds of the five arms and the attribution bracket.
#
#   nix develop -c bash probes/bench/alloc-contract/run.sh \
#       --corpus DIR --manifest TSV [--expect TSV] [--work DIR] \
#       [--rounds 6] [--reps 21] [--cpu 0]
#
# One process per mode per round; the arm order alternates by round through
# STRUCTURAL_ORDER (odd: A,V1,V2,V3,B; even: reversed).  Every round records
# loadavg and the steal ticks of cpu0 and the whole package.  Preflight checks
# every arm's digest against the reference oracle and the independent oracle
# file before any round is scored.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
bin=$repo/.lake/build/bin/leanllvm-json-alloc-contract
corpus=${CORPUS:-}
manifest=${MANIFEST:-}
expect=${EXPECT:-}
work=${WORK:-}
cpu=${CPU:-0}
reps=${REPS:-21}
rounds=${ROUNDS:-6}
[ -n "$corpus" ] && [ -n "$manifest" ] || {
  echo "SETUP: --corpus and --manifest are required" >&2; exit 2; }
[ -d "$corpus" ] || { echo "SETUP: no corpus $corpus" >&2; exit 2; }
[ -f "$manifest" ] || { echo "SETUP: no manifest $manifest" >&2; exit 2; }
[ -x "$bin" ] || { echo "SETUP: no exe $bin" >&2; exit 2; }
if [ -z "$work" ]; then
  work=$repo/probes/bench/alloc-contract/run-$(hostname)-$(date +%Y%m%dT%H%M%S)
fi
mkdir -p "$work"

args=(--corpus "$corpus" --manifest "$manifest")
[ -n "$expect" ] && args+=(--expect "$expect")

stat_steal() { awk '/^cpu / { print $9 }' /proc/stat; }
stat_steal0() { awk '/^cpu0 / { print $9 }' /proc/stat; }
stat_total() { awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat; }
mhz() { awk -F: '/^cpu MHz/ { sub(/^ /, "", $2); printf "%s ", $2 }' /proc/cpuinfo; }

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'reps=%s rounds=%s\n' "$reps" "$rounds"
  printf 'exe=%s sha256=%s\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
  printf 'archive_native_sha256=%s\n' "$(sha256sum "$repo/.lake/build/native-tape/libnative_tape.a" | cut -d' ' -f1)"
  printf 'archive_variants_sha256=%s\n' "$(sha256sum "$repo/.lake/build/alloc-contract/liballoc_contract.a" | cut -d' ' -f1)"
  printf 'archive_adapter_sha256=%s\n' "$(sha256sum "$repo/.lake/build/simdjson-adapter/libll_simdjson_lean.a" | cut -d' ' -f1)"
  printf 'compiler_kernel=%s\n' "$(clang --version | head -1)"
  printf 'compiler_adapter=%s\n' "$(clang --version | head -1)"
  printf 'lean=%s\n' "$(lean --version)"
  printf 'isa_flags=%s\n' "$(grep -m1 '^flags' /proc/cpuinfo | cut -d: -f2 | tr ' ' '\n' | grep -E '^(avx2|avx512f|avx512bw|avx512vl|avx512vbmi|avx512vbmi2|pclmulqdq|vaes|gfni|avx_vnni)$' | sort -u | tr '\n' ' ')"
  printf 'governor=%s\n' "$(cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || echo n/a)"
} | tee "$work/meta.txt"

echo "== preflight =="
taskset -c "$cpu" "$bin" --mode self-check "${args[@]}" | tee "$work/selfcheck.txt"
taskset -c "$cpu" "$bin" --mode check "${args[@]}" --set heldout | tee "$work/check-heldout.txt"
taskset -c "$cpu" "$bin" --mode check "${args[@]}" | tee "$work/check-all.txt"
taskset -c "$cpu" "$bin" --mode shapes "${args[@]}" --run preflight --reps 1 \
    > "$work/shapes-check.txt" 2>&1
printf 'preflight rc=%s\n' "$?"

echo "== warmup =="
for mode in bench shapes bracket; do
  setarg=(); [ "$mode" = bench ] && setarg=(--set heldout)
  taskset -c "$cpu" "$bin" --mode "$mode" "${args[@]}" "${setarg[@]}" \
      --run warmup --reps 3 > "$work/warmup-$mode.txt" 2>&1
done

for k in $(seq 1 "$rounds"); do
  if [ $((k % 2)) = 1 ]; then order=ab; else order=ba; fi
  out=$work/round-$k-$order.tsv
  load0=$(cut -d' ' -f1 /proc/loadavg)
  s0=$(stat_steal); s00=$(stat_steal0); t0=$(stat_total); m0=$(mhz)
  : > "$out"
  for mode in bench shapes bracket; do
    setarg=(); [ "$mode" = bench ] && setarg=(--set heldout)
    if [ "$order" = ba ]; then export STRUCTURAL_ORDER=ba; else unset STRUCTURAL_ORDER; fi
    taskset -c "$cpu" "$bin" --mode "$mode" "${args[@]}" "${setarg[@]}" \
        --run "r$k-$order" --reps "$reps" >> "$out" 2>&1
    printf 'MODE_RC round=%s order=%s mode=%s rc=%s\n' "$k" "$order" "$mode" "$?" >> "$out"
  done
  s1=$(stat_steal); s01=$(stat_steal0); t1=$(stat_total); m1=$(mhz)
  printf 'ROUND k=%s order=%s load0=%s load1=%s cpu0_steal_ticks=%s all_steal_ticks=%s cpu_ticks=%s mhz_before="%s" mhz_after="%s" loadavg_end=%s\n' \
      "$k" "$order" "$load0" "$(cut -d' ' -f1 /proc/loadavg)" \
      "$((s01 - s00))" "$((s1 - s0))" "$((t1 - t0))" "$m0" "$m1" \
      "$(cat /proc/loadavg)" | tee -a "$out"
done
echo "done: $work"
