#!/usr/bin/env bash
# Run the public entry's baseline instrument over its generated corpora.
#
#   bash probes/bench/public-bench.sh <leanllvm-json-public-bench> [reps]
#   bash probes/bench/public-bench.sh <leanllvm-json-public-bench> --scenario dense-1m --reps 5
#
# The artifact's digest and byte size are computed here, once, and passed to
# every row, so a row's `artifact_sha256` names the exact linked binary that
# produced it.  Rows also carry `doc_fnv` (the parsed bytes) and `out_fnv` (the
# token spans and kinds); two artifacts must agree on both before their times
# are compared.  Exit status is the instrument's.
set -euo pipefail

exe=${1:?usage: public-bench.sh <leanllvm-json-public-bench> [reps] [--scenario NAME]}
[ -x "$exe" ] || { echo "public-bench: $exe is not executable" >&2; exit 2; }
shift

artifact=$(sha256sum "$exe" | cut -d' ' -f1)
bytes=$(stat -c %s "$exe")
echo "artifact_path=$exe artifact_bytes=$bytes artifact_sha256=$artifact"

exec "$exe" --artifact "$artifact" "$@"
