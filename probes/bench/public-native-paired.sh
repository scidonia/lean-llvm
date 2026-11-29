#!/usr/bin/env bash
# Run the paired scalar/native instrument over its generated corpora.
#
#   bash probes/bench/public-native-paired.sh <leanllvm-json-public-native-paired> [reps]
#   bash probes/bench/public-native-paired.sh <exe> --scenario dense-1m --reps 9
#
# The artifact's digest and byte size are computed here, once, and passed to
# every row, so a row's `artifact_sha256` names the exact linked binary that
# produced it.  Exit status is the instrument's, which is nonzero when any
# row's native result differs from the scalar entry's.
set -euo pipefail

exe=${1:?usage: public-native-paired.sh <leanllvm-json-public-native-paired> [reps] [--scenario NAME]}
[ -x "$exe" ] || { echo "public-native-paired: $exe is not executable" >&2; exit 2; }
shift

artifact=$(sha256sum "$exe" | cut -d' ' -f1)
bytes=$(stat -c %s "$exe")
echo "artifact_path=$exe artifact_bytes=$bytes artifact_sha256=$artifact"

exec "$exe" --artifact "$artifact" "$@"
