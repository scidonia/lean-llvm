#!/usr/bin/env bash
# Paired timing rounds for the structural gate, on the reserved host.
# One process per mode per round; arm order alternates by round through
# STRUCTURAL_ORDER (odd: A then B, even: B then A).
set -uo pipefail
export LC_ALL=C

cd "$HOME/gate/repo" || exit 2
BIN=$PWD/.lake/build/bin/leanllvm-structural-pair
CORPUS=$HOME/gate/corpus/corpus
MANIFEST=$HOME/gate/manifest.tsv
EXPECT=$HOME/gate/work/preflight/expect.tsv
W=$HOME/gate/work/timing
CPU=${CPU:-0}
REPS=${REPS:-21}
BATCH=${BATCH:-1000}
ROUNDS=${ROUNDS:-6}
mkdir -p "$W"

stat_steal() { awk '/^cpu / { print $9 }' /proc/stat; }
stat_steal0() { awk '/^cpu0 / { print $9 }' /proc/stat; }
stat_total() { awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat; }
mhz() { awk -F: '/^cpu MHz/ { sub(/^ /, "", $2); printf "%s ", $2 }' /proc/cpuinfo; }

meta=$W/meta.txt
{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$CPU"
  printf 'reps=%s batch=%s rounds=%s\n' "$REPS" "$BATCH" "$ROUNDS"
  printf 'exe=%s sha256=%s\n' "$BIN" "$(sha256sum "$BIN" | cut -d' ' -f1)"
  printf 'archive_native_sha256=%s\n' "$(sha256sum .lake/build/native-tape/libnative_tape.a | cut -d' ' -f1)"
  printf 'archive_adapter_sha256=%s\n' "$(sha256sum .lake/build/simdjson-adapter/libll_simdjson_lean.a | cut -d' ' -f1)"
  printf 'compiler_kernel=%s\n' "$(nix develop --command clang --version | head -1)"
  printf 'compiler_adapter=%s\n' "$(nix develop --command clang++ --version | head -1)"
  printf 'lean=%s\n' "$(nix develop --command lean --version)"
  printf 'isa_flags=%s\n' "$(grep -m1 '^flags' /proc/cpuinfo | cut -d: -f2 | tr ' ' '\n' | grep -E '^(avx2|avx512f|avx512bw|avx512vl|avx512vbmi|avx512vbmi2|pclmulqdq|vaes|gfni|avx_vnni)$' | sort -u | tr '\n' ' ')"
  printf 'simdjson_impl=%s\n' "$($HOME/gate/simdjson-isa | tr '\n' ' ')"
  printf 'governor=%s\n' "$(cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || echo n/a)"
} > "$meta"
cat "$meta"

# Warm-up round: fills caches, the retained simdjson parser and padding buffer.
# It is not part of any scored round.
for mode in bench shapes small reject; do
  setarg=()
  [ "$mode" = bench ] && setarg=(--set heldout)
  taskset -c "$CPU" "$BIN" --mode "$mode" "${setarg[@]}" --corpus "$CORPUS" \
    --manifest "$MANIFEST" --expect "$EXPECT" --run warmup --reps 3 --batch "$BATCH" \
    > "$W/warmup-$mode.txt" 2>&1
done
printf 'warmup done\n'

for k in $(seq 1 "$ROUNDS"); do
  if [ $((k % 2)) = 1 ]; then order=ab; else order=ba; fi
  out=$W/round-$k-$order.tsv
  load0=$(cut -d' ' -f1 /proc/loadavg)
  s0=$(stat_steal); s00=$(stat_steal0); t0=$(stat_total); m0=$(mhz)
  : > "$out"
  for mode in bench shapes small reject; do
    setarg=()
    [ "$mode" = bench ] && setarg=(--set heldout)
    if [ "$order" = ba ]; then export STRUCTURAL_ORDER=ba; else unset STRUCTURAL_ORDER; fi
    taskset -c "$CPU" "$BIN" --mode "$mode" "${setarg[@]}" --corpus "$CORPUS" \
      --manifest "$MANIFEST" --expect "$EXPECT" --run "r$k-$order" --reps "$REPS" \
      --batch "$BATCH" >> "$out" 2>&1
    printf 'MODE_RC round=%s order=%s mode=%s rc=%s\n' "$k" "$order" "$mode" "$?" >> "$out"
  done
  s1=$(stat_steal); s01=$(stat_steal0); t1=$(stat_total); m1=$(mhz)
  printf 'ROUND k=%s order=%s load0=%s load1=%s cpu0_steal_ticks=%s all_steal_ticks=%s cpu_ticks=%s mhz_before="%s" mhz_after="%s" loadavg_end=%s\n' \
    "$k" "$order" "$load0" "$(cut -d' ' -f1 /proc/loadavg)" "$((s01 - s00))" \
    "$((s1 - s0))" "$((t1 - t0))" "$m0" "$m1" "$(cat /proc/loadavg)" | tee -a "$out"
done
printf 'rounds done\n'
