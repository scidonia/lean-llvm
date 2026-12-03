#!/usr/bin/env bash
# endpoint-run.sh -- six alternating rounds of the paired tape endpoint.
#
#   CORPUS=DIR MANIFEST=FILE [WORK=DIR] [ROUNDS=6] [REPS=21] [CPU=0] \
#       bash probes/bench/flat/endpoint-run.sh
#
# MANIFEST is the pair's eight-column driver manifest, not the frozen
# three-column corpus manifest.  Derive it with `probes/bench/flat/mkdriver.py`;
# a three-column manifest selects no heldout documents.  The run fails if the
# heldout selection is empty or does not cover the manifest's heldout rows.
#
# The pair exe runs arm A (shipped fold), A-fastfold (summaryOfTapeKind) and
# B (simdjson) in one process.  The arm order alternates by round through
# STRUCTURAL_ORDER.  Held-out documents and the four one-MiB shapes are timed
# in separate passes; load, steal and the reported MHz are recorded at each
# round's boundaries.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
pair=${PAIR:-$repo/.lake/build/bin/leanllvm-json-structural-pair}
corpus=${CORPUS:-}
manifest=${MANIFEST:-}
work=${WORK:-}
cpu=${CPU:-0}
reps=${REPS:-21}
rounds=${ROUNDS:-6}

[ -n "$corpus" ] && [ -d "$corpus" ] || {
  echo "SETUP: CORPUS=DIR is required" >&2; exit 2; }
[ -n "$manifest" ] && [ -f "$manifest" ] || {
  echo "SETUP: MANIFEST=FILE is required" >&2; exit 2; }
[ -x "$pair" ] || { echo "SETUP: run endpoint-build.sh first" >&2; exit 2; }

if [ -z "$work" ]; then
  work=$repo/probes/bench/flat/endpoint-$(hostname)-$(date +%Y%m%dT%H%M%S)
fi
mkdir -p "$work"
rows=$work/rows.tsv
: > "$rows"

{
  printf 'host=%s\n' "$(hostname)"
  printf 'kernel=%s\n' "$(uname -srm)"
  printf 'cpu_model=%s\n' \
      "$(awk -F: '/^model name/ { sub(/^ /, "", $2); print $2; exit }' /proc/cpuinfo)"
  printf 'nproc=%s\n' "$(nproc)"
  printf 'affinity_cpu=%s\n' "$cpu"
  printf 'reps=%s rounds=%s\n' "$reps" "$rounds"
  printf 'manifest_sha256=%s\n' "$(sha256sum "$manifest" | cut -d' ' -f1)"
  printf 'pair_sha256=%s\n' "$(sha256sum "$pair" | cut -d' ' -f1)"
  have_archive=$(sha256sum "$repo/.lake/build/native-tape/libnative_tape.a" | cut -d' ' -f1)
  if [ -n "${FLAT_EXPECT_ARCHIVE_SHA:-}" ] && [ "$have_archive" != "$FLAT_EXPECT_ARCHIVE_SHA" ]; then
    echo "endpoint-run: installed archive $have_archive is not the one this build made (${FLAT_EXPECT_ARCHIVE_SHA})" >&2
    exit 2
  fi
  printf 'archive_sha256=%s\n' "${FLAT_EXPECT_ARCHIVE_SHA:-$have_archive}"
  printf 'cc=%s\n' "$(clang --version 2>/dev/null | head -1 || echo n/a)"
} | tee "$work/meta.txt"

for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) = 1 ]; then order=ab; else order=ba; fi
  load0=$(cut -d' ' -f1 /proc/loadavg)
  steal0=$(awk '/^cpu / { print $9 }' /proc/stat)
  steal00=$(awk '/^cpu0 / { print $9 }' /proc/stat)

  STRUCTURAL_ORDER=$order taskset -c "$cpu" "$pair" --mode bench --set heldout \
      --corpus "$corpus" --manifest "$manifest" --reps "$reps" --run "r$r" \
      >> "$rows" 2>&1
  STRUCTURAL_ORDER=$order taskset -c "$cpu" "$pair" --mode shapes \
      --reps "$reps" --run "r$r" >> "$rows" 2>&1

  steal1=$(awk '/^cpu / { print $9 }' /proc/stat)
  steal01=$(awk '/^cpu0 / { print $9 }' /proc/stat)
  printf 'ROUND round=%s order=%s load0=%s steal_all=%s steal_cpu0=%s loadavg=%s\n' \
      "$r" "$order" "$load0" "$((steal1 - steal0))" "$((steal01 - steal00))" \
      "$(cat /proc/loadavg)" | tee -a "$rows"
done

printf '\nrows: %s\n' "$rows"

heldout_rows=$(awk '$1 == "ROW" && $2 == "set=heldout" { c++ } END { print c + 0 }' "$rows")
heldout_docs=$(awk '$1 == "ROW" && $2 == "set=heldout" {
    for (i = 3; i <= NF; i++) if ($i ~ /^doc=/) { sub(/^doc=/, "", $i); print $i }
  }' "$rows" | sort -u | wc -l)
if [ "$heldout_rows" -eq 0 ] || [ "$heldout_docs" -eq 0 ]; then
  echo "endpoint-run: no heldout rows; the manifest did not select the frozen documents" >&2
  exit 2
fi

# A TSV driver manifest states the heldout population explicitly.  Check that
# every document appeared and that every arm/mode produced one row per round.
if head -n1 "$manifest" | grep -q $'\t'; then
  expected_docs=$(awk -F'\t' 'NR > 1 && $2 == "heldout" { c++ } END { print c + 0 }' "$manifest")
  if [ "$expected_docs" -gt 0 ] && [ "$heldout_docs" -ne "$expected_docs" ]; then
    echo "endpoint-run: heldout rows cover $heldout_docs documents, manifest names $expected_docs" >&2
    exit 2
  fi
  if [ "$expected_docs" -gt 0 ]; then
    arms=$(awk '$1 == "ROW" && $2 == "set=heldout" {
        for (i = 3; i <= NF; i++) if ($i ~ /^arm=/) print $i
      }' "$rows" | sort -u | wc -l)
    modes=$(awk '$1 == "ROW" && $2 == "set=heldout" {
        for (i = 3; i <= NF; i++) if ($i ~ /^mode=/) print $i
      }' "$rows" | sort -u | wc -l)
    expected_rows=$((rounds * expected_docs * arms * modes))
    if [ "$heldout_rows" -ne "$expected_rows" ]; then
      echo "endpoint-run: $heldout_rows heldout rows, expected $expected_rows" >&2
      exit 2
    fi
  fi
fi
