#!/usr/bin/env bash
# Alternate two arm-A executables over the ten priority documents, one round at
# a time, and record each round's per-document medians with the host's own
# load and steal counters.  $1 $2 are the executables; $3 rounds; $4 reps.
set -uo pipefail
A=$1; B=$2; ROUNDS=${3:-6}; REPS=${4:-21}
corpus=$HOME/bench/corpus
manifest=$HOME/bench/manifest.tsv
expect=$HOME/work/baseline-clang/expect.tsv
out=${OUT:-$HOME/work/pair.tsv}
: > "$out"
now_load() { cut -d' ' -f1 /proc/loadavg; }
now_steal() { awk '/^cpu / { print $9 }' /proc/stat; }
now_total() { awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print s }' /proc/stat; }
arm() {
  local tag=$1 exe=$2 round=$3 s0 t0 l0
  l0=$(now_load); s0=$(now_steal); t0=$(now_total)
  taskset -c 0 "$exe" --mode bench --set heldout --corpus "$corpus" \
    --manifest "$manifest" --expect "$expect" --run "r$round-$tag" \
    --reps "$REPS" --batch 1000 >> "$out"
  taskset -c 0 "$exe" --mode shapes --corpus "$corpus" \
    --manifest "$manifest" --expect "$expect" --run "r$round-$tag" \
    --reps "$REPS" --batch 1000 >> "$out"
  printf 'ROUND tag=%s round=%s load0=%s load1=%s steal_ticks=%s cpu_ticks=%s loadavg=%s\n' \
    "$tag" "$round" "$l0" "$(now_load)" "$(( $(now_steal) - s0 ))" \
    "$(( $(now_total) - t0 ))" "$(cat /proc/loadavg)" >> "$out"
}
# one warmup per executable, outside every round
taskset -c 0 "$A" --mode bench --set heldout --corpus "$corpus" --manifest "$manifest" --expect "$expect" --run warmup --reps "$REPS" --batch 1000 >/dev/null
taskset -c 0 "$B" --mode bench --set heldout --corpus "$corpus" --manifest "$manifest" --expect "$expect" --run warmup --reps "$REPS" --batch 1000 >/dev/null
taskset -c 0 "$A" --mode shapes --corpus "$corpus" --manifest "$manifest" --expect "$expect" --run warmup --reps 3 --batch 1000 >/dev/null
taskset -c 0 "$B" --mode shapes --corpus "$corpus" --manifest "$manifest" --expect "$expect" --run warmup --reps 3 --batch 1000 >/dev/null
for r in $(seq 1 "$ROUNDS"); do
  if [ $((r % 2)) = 1 ]; then arm A "$A" "$r"; arm B "$B" "$r"; else arm B "$B" "$r"; arm A "$A" "$r"; fi
done
printf 'DONE rounds=%s reps=%s\n' "$ROUNDS" "$REPS" >> "$out"
