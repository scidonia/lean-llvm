#!/usr/bin/env bash
# One-session comparison: ours (native tape endpoint, shipped fast fold),
# simdjson 5.0.5 (parse + shared digest), yyjson 0.13.0 (digest and full).
#
#   REPO=... WORK=... bash xlib-run.sh
#
# Six rounds, actor order rotated, every actor pinned to CPU 0, 21 reps.
# Load and steal are recorded per actor and per round.  The corpus manifest is
# the oracle; no row is timed before the gates have been recorded.
set -uo pipefail
export LC_ALL=C

repo=${REPO:-$HOME/xlib/src}
corpus=${CORPUS:-$repo/probes/bench/flat/corpus}
manifest=$corpus/manifest.tsv
work=${WORK:-$HOME/xlib/run}
pair=$repo/.lake/build/bin/leanllvm-json-structural-pair
simd=$repo/.lake/build/simdjson-adapter/digest-bench
yj=$repo/probes/bench/yyjson/build/yyjson-arm
cpu=${CPU:-0}
reps=${REPS:-21}
rounds=${ROUNDS:-6}
mkdir -p "$work/rows" "$work/gate"

[ -f "$manifest" ] || { echo "SETUP: no $manifest" >&2; exit 2; }
for b in "$pair" "$simd" "$yj"; do
  [ -x "$b" ] || { echo "SETUP: no $b" >&2; exit 2; }
done

# The Lean driver reads an eight-column manifest; the committed five-column one
# is the oracle.  This view keeps every name, byte count, sha, tag count and
# digest unchanged, and classifies the four -1m documents as the shape set.
awk -F'\t' 'NR==1{next} {
  set = ($1 ~ /-1m\.json$/) ? "shape" : "heldout";
  shape = ($1 ~ /-1m\.json$/) ? "1m" : "small";
  print $1 "\t" set "\t" shape "\t" $2 "\t" $2 "\t" $3 "\t" $4 "\t128";
}' "$manifest" > "$work/lean-manifest.tsv"

awk -F'\t' 'NR==1{next} { print $1 "\t" $2 "\t" $4 "\t" $5 }' \
  "$manifest" > "$work/expect.tsv"

awk -F'\t' -v corpus="$corpus" 'NR==1{next} { print $1 "\t" corpus "/" $1 }' \
  "$manifest" > "$work/simdjson-rows.tsv"

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' \
      "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'topology=%s\n' \
      "$(lscpu | sed -n 's/^Thread(s) per core: *//p; s/^Core(s) per socket: *//p; s/^Socket(s): *//p' | paste -sd';' -)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'reps=%s rounds=%s\n' "$reps" "$rounds"
  printf 'manifest_sha256=%s\n' "$(sha256sum "$manifest" | cut -d' ' -f1)"
  for d in $(awk -F'\t' 'NR>1{print $1}' "$manifest"); do
    printf 'doc_sha256=%s %s\n' "$(sha256sum "$corpus/$d" | cut -d' ' -f1)" "$d"
  done
  printf 'pair_sha256=%s\n' "$(sha256sum "$pair" | cut -d' ' -f1)"
  printf 'native_archive_sha256=%s\n' \
      "$(sha256sum "$repo/.lake/build/native-tape/libnative_tape.a" | cut -d' ' -f1)"
  printf 'simdjson_adapter_sha256=%s\n' \
      "$(sha256sum "$repo/.lake/build/simdjson-adapter/libll_simdjson_lean.a" | cut -d' ' -f1)"
  printf 'simdjson_bench_sha256=%s\n' "$(sha256sum "$simd" | cut -d' ' -f1)"
  printf 'yyjson_arm_sha256=%s\n' "$(sha256sum "$yj" | cut -d' ' -f1)"
  printf 'clang=%s\n' "$(clang --version 2>/dev/null | head -1 || echo n/a)"
  printf 'clangxx=%s\n' "$(clang++ --version 2>/dev/null | head -1 || echo n/a)"
  printf 'lean=%s\n' "$(lean --version 2>/dev/null | head -1 || echo n/a)"
} | tee "$work/meta.txt"

printf '== gate: ours (Lean reference oracle + independent expect) ==\n'
{
  taskset -c "$cpu" "$pair" --mode check --corpus "$corpus" \
      --manifest "$work/lean-manifest.tsv" --expect "$work/expect.tsv" \
      --set heldout
  taskset -c "$cpu" "$pair" --mode check --corpus "$corpus" \
      --manifest "$work/lean-manifest.tsv" --expect "$work/expect.tsv" \
      --set shape
} > "$work/gate/ours.txt" 2>&1
grep -E '^(CHECK|ORACLE|CHECKSUM)' "$work/gate/ours.txt" | tail -40

printf '== gate: simdjson ==\n'
taskset -c "$cpu" "$simd" --kernel --rows "$work/simdjson-rows.tsv" --reps 1 \
  > "$work/gate/simdjson.txt" 2>&1
cat "$work/gate/simdjson.txt"

printf '== gate: yyjson ==\n'
"$yj" --corpus "$corpus" --manifest "$manifest" --verify-only \
  > "$work/gate/yyjson.txt" 2>&1
cat "$work/gate/yyjson.txt"

: > "$work/rounds.tsv"
for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) = 1 ]; then order="ours simdjson yyjson"; else order="yyjson simdjson ours"; fi
  load0=$(cut -d' ' -f1 /proc/loadavg)
  s0=$(awk '/^cpu / { print $9 }' /proc/stat)
  s00=$(awk '/^cpu0 / { print $9 }' /proc/stat)
  printf 'ROUND_START round=%s order=%s load0=%s uptime=%s\n' \
      "$r" "$order" "$load0" "$(cut -d' ' -f1 /proc/uptime)" | tee -a "$work/rounds.tsv"

  for actor in $order; do
    l0=$(cut -d' ' -f1 /proc/loadavg)
    a0=$(awk '/^cpu / { print $9 }' /proc/stat)
    a00=$(awk '/^cpu0 / { print $9 }' /proc/stat)
    t0=$(date +%s%N)
    case "$actor" in
      ours)
        STRUCTURAL_ORDER=ab taskset -c "$cpu" "$pair" --mode bench --set heldout \
            --corpus "$corpus" --manifest "$work/lean-manifest.tsv" \
            --reps "$reps" --run "r$r" >> "$work/rows/ours.txt" 2>&1
        STRUCTURAL_ORDER=ab taskset -c "$cpu" "$pair" --mode bench --set shape \
            --corpus "$corpus" --manifest "$work/lean-manifest.tsv" \
            --reps "$reps" --run "r$r" >> "$work/rows/ours.txt" 2>&1
        ;;
      simdjson)
        taskset -c "$cpu" "$simd" --kernel --rows "$work/simdjson-rows.tsv" \
            --reps "$reps" >> "$work/rows/simdjson.txt" 2>&1
        ;;
      yyjson)
        taskset -c "$cpu" "$yj" --corpus "$corpus" --manifest "$manifest" \
            --cpu "$cpu" --reps "$reps" --warmup 5 \
            >> "$work/rows/yyjson.txt" 2>&1
        ;;
    esac
    t1=$(date +%s%N)
    a1=$(awk '/^cpu / { print $9 }' /proc/stat)
    a01=$(awk '/^cpu0 / { print $9 }' /proc/stat)
    printf 'ACTOR round=%s actor=%s load0=%s steal_all=%s steal_cpu0=%s wall_ns=%s loadavg=%s\n' \
        "$r" "$actor" "$l0" "$((a1 - a0))" "$((a01 - a00))" "$((t1 - t0))" \
        "$(cat /proc/loadavg)" | tee -a "$work/rounds.tsv"
  done

  s1=$(awk '/^cpu / { print $9 }' /proc/stat)
  s01=$(awk '/^cpu0 / { print $9 }' /proc/stat)
  printf 'ROUND_END round=%s order=%s steal_all=%s steal_cpu0=%s loadavg=%s\n' \
      "$r" "$order" "$((s1 - s0))" "$((s01 - s00))" "$(cat /proc/loadavg)" \
      | tee -a "$work/rounds.tsv"
done

printf '\nrows: %s\n' "$work/rows"
