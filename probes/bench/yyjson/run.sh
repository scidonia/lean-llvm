#!/usr/bin/env bash
# Run the yyjson structural arm against a corpus directory + manifest.
#
#   CORPUS=~/bench/corpus MANIFEST=~/bench/manifest.tsv bash run.sh
#   bash run.sh --corpus DIR --manifest FILE [--refusals FILE]
#               [--cpu N] [--reps N] [--out DIR]
#
# Order: build-info echo, self-test, agreement only (no clock), then timed rows
# pinned to --cpu (default 0).  The manifest's bytes and sha256 are verified per
# document inside the harness; a mismatch stops before any timing.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
bin=${BIN:-$here/build/yyjson-arm}
info=${BUILD_INFO:-$here/build/build-info.txt}
corpus=${CORPUS:-}
manifest=${MANIFEST:-}
refusals=${REFUSALS:-}
cpu=${CPU:-0}
reps=${REPS:-21}
warmup=${WARMUP:-5}
out=${OUT:-}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --corpus) corpus=${2:-}; shift 2 ;;
    --manifest) manifest=${2:-}; shift 2 ;;
    --refusals) refusals=${2:-}; shift 2 ;;
    --cpu) cpu=${2:-}; shift 2 ;;
    --reps) reps=${2:-}; shift 2 ;;
    --warmup) warmup=${2:-}; shift 2 ;;
    --out) out=${2:-}; shift 2 ;;
    -h|--help) sed -n '2,12p' "$0"; exit 0 ;;
    *) echo "run.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done

[ -x "$bin" ] || { echo "run.sh: build first (bash build.sh)" >&2; exit 2; }
[ -n "$corpus" ] && [ -n "$manifest" ] || { echo "run.sh: --corpus and --manifest are required" >&2; exit 2; }
if [ -f "$info" ]; then cat "$info"; fi

if [ -n "$out" ]; then
  mkdir -p "$out"
  timed=$out/timed.tsv
  verify=$out/verify.tsv
  ref=$out/refusals.txt
else
  timed=/dev/stdout
  verify=/dev/stdout
  ref=/dev/stdout
fi

"$bin" --self-test

"$bin" --corpus "$corpus" --manifest "$manifest" --verify-only >"$verify"
echo "run.sh: agreement written to $verify"

if [ -n "$refusals" ]; then
  # Refusal expectations are acceptance policy, not the digest gate; record
  # the verdicts and carry on to the timed rows.
  "$bin" --refusals "$refusals" | tee "$ref" || echo "run.sh: refusal disagreement recorded in $ref" >&2
fi

"$bin" --corpus "$corpus" --manifest "$manifest" \
  --cpu "$cpu" --reps "$reps" --warmup "$warmup" | tee "$timed"
echo "run.sh: timed rows written to $timed"
