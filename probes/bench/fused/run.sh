#!/usr/bin/env bash
# run.sh -- paired rounds of the fused producer against native arm A.
#
#   nix develop -c bash probes/bench/fused/run.sh
#
# One process per round; rows alternate A-first and F-first by round.  Every
# round records loadavg and the steal ticks of cpu0 and the whole package.
# Preflight compares A's tape with F's byte for byte, F's checksum with the fold
# of A's tape, and both summaries with the pinned expectations when present.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
work=${WORK:-$repo/.lake/build/fused}
docs=${DOCS:-$repo/.lake/build/fused/docs.tsv}
expect=${EXPECT:-}
bin=${BIN:-$work/fused-bench}
diag=$work/fused-diag
out=${OUT:-$work/run}
cpu=${CPU:-0}
reps=${REPS:-21}
rounds=${ROUNDS:-6}
warm=${WARM:-3}
mkdir -p "$out"

stat_steal() { awk '/^cpu / { print $9 }' /proc/stat; }
stat_steal0() { awk '/^cpu0 / { print $9 }' /proc/stat; }
stat_total() { awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat; }
mhz() { awk -F: '/^cpu MHz/ { sub(/^ /, "", $2); printf "%s ", $2 }' /proc/cpuinfo; }

{
  printf 'host=%s\n' "$(hostname)"
  printf 'zone=%s\n' "${ZONE:-unknown}"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'reps=%s rounds=%s warm=%s\n' "$reps" "$rounds" "$warm"
  printf 'mhz=%s\n' "$(mhz)"
  printf 'exe=%s sha256=%s\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
  printf 'diag=%s sha256=%s\n' "$diag" "$(sha256sum "$diag" | cut -d' ' -f1)"
  printf 'archive_native_sha256=%s\n' "$(sha256sum "$work/libnative_tape.a" | cut -d' ' -f1)"
  printf 'fused_o_sha256=%s\n' "$(sha256sum "$work/tape_fused.o" | cut -d' ' -f1)"
  printf 'compiler=%s\n' "$(clang --version | head -1)"
  printf 'isa_flags=%s\n' "$(grep -m1 '^flags' /proc/cpuinfo | cut -d: -f2 | tr ' ' '\n' | grep -E '^(avx2|avx512f|avx512bw|avx512vl|avx512vbmi|pclmulqdq|gfni|avx_vnni)$' | sort -u | tr '\n' ' ')"
  printf 'governor=%s\n' "$(cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || echo n/a)"
} | tee "$out/meta.txt"

args=(--docs "$docs")
[ -n "$expect" ] && args+=(--expect "$expect")

echo "== check =="
taskset -c "$cpu" "$bin" --mode check "${args[@]}" | tee "$out/check.txt"

echo "== warmup =="
taskset -c "$cpu" "$bin" --mode time "${args[@]}" --rounds 1 --reps "$warm" \
    --order ab > "$out/warmup.txt" 2>&1
printf 'warmup rc=%s\n' "$?"

for k in $(seq 1 "$rounds"); do
  if [ $((k % 2)) = 1 ]; then order=ab; else order=ba; fi
  outk=$out/round-$k-$order.tsv
  load0=$(cut -d' ' -f1 /proc/loadavg)
  s0=$(stat_steal); s00=$(stat_steal0); t0=$(stat_total); m0=$(mhz)
  taskset -c "$cpu" "$bin" --mode time "${args[@]}" --rounds 1 --reps "$reps" \
      --order "$order" > "$outk" 2>&1
  rc=$?
  s1=$(stat_steal); s01=$(stat_steal0); t1=$(stat_total); m1=$(mhz)
  printf 'ROUND k=%s order=%s rc=%s load0=%s load1=%s cpu0_steal_ticks=%s all_steal_ticks=%s cpu_ticks=%s mhz_before="%s" mhz_after="%s"\n' \
      "$k" "$order" "$rc" "$load0" "$(cut -d' ' -f1 /proc/loadavg)" \
      "$((s01 - s00))" "$((s1 - s0))" "$((t1 - t0))" "$m0" "$m1" \
      | tee -a "$outk"
done

echo "== diag =="
taskset -c "$cpu" "$diag" --mode diag "${args[@]}" --reps "${DIAG_REPS:-11}" \
    > "$out/diag.tsv" 2>&1
printf 'diag rc=%s\n' "$?"
echo "done"
