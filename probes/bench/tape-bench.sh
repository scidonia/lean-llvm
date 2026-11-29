#!/usr/bin/env bash
# Paired rows for the value-free entry.
#
#   bash probes/bench/tape-bench.sh <leanllvm-json-tape-bench> [reps]
#
# Three arms on the same generated documents and in one linked artifact: `tree`
# (the reference wrapper over `parseValue`, i.e. the discarded `Value` tree),
# `tape` (`parseBytesTape` called directly), and `entry` (`parseBytes`, compiled
# to `parseBytesTape` by `implemented_by`).  Each arm runs in its own process,
# pinned to one CPU, because a tree parse and a tape parse in one process share a
# heap and their collection pauses land on whichever arm follows.
#
# Every row prints `doc_fnv` and `out_fnv`; two arms whose digests disagree
# measured different work and their times are not comparable.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
exe=${1:?usage: tape-bench.sh <leanllvm-json-tape-bench> [reps]}
reps=${2:-9}
[ -x "$exe" ] || { echo "tape-bench: $exe is not executable" >&2; exit 2; }
cpu=${BENCH_CPU:-2}
artifact=$(sha256sum "$exe" | cut -d' ' -f1)

printf 'artifact_sha256=%s\n' "$artifact"
printf 'host=%s; cpu=%s\n' "$(uname -srm)" \
  "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)" \
  "$cpu"
for arm in tree entry; do
  taskset -c "$cpu" "$exe" --artifact "$artifact" --arm "$arm" --reps "$reps"
done
