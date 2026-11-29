#!/usr/bin/env bash
# Binary64 rounding and behaviour-matrix probes for JSON decoders.
#
#   WORK=/tmp/float-round SITE=/tmp/site bash run.sh
#
# Environment:
#   WORK            scratch directory (corpus, binaries, JSONL, reports)
#   PYTHON          interpreter that can import the decoders (default python3)
#   SITE            directory prepended to PYTHONPATH (unpacked or installed
#                   decoders); defaults to empty
#   SIMDJSON_DEV    simdjson 5.0.5 dev output (header)
#   SIMDJSON_LIB    simdjson 5.0.5 library output
#   CXX             C++ compiler (default clang++)
#   PROBE_BIN       prebuilt simdjson_probe; skips its compile
#   MATRIX_BIN      prebuilt simdjson_matrix; skips its compile
#   WHEEL           wheel filename, recorded in the report
#   WHEEL_SHA256    wheel digest, recorded in the report
#
# The script writes, under WORK:
#   corpus/{named,random}.txt, corpus/meta.json
#   simdjson-{named,random}.jsonl   rounding probe raw rows
#   records.jsonl, records.summary.json
#   rounding-report.txt             bit-pattern table
#   matrix-records.jsonl            one row per (decoder, case)
#   matrix-report.txt               acceptance/integer/float/object tables
#   report.txt                      the two reports concatenated
#
# Exit status: 0 when both probes ran, 2 on a setup failure.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
work=${WORK:?set WORK to a scratch directory}
python=${PYTHON:-python3}
site=${SITE:-}
cxx=${CXX:-clang++}
dev=${SIMDJSON_DEV:-/nix/store/m2i8165bayxxgzj3fbvdg6gihz6na93d-simdjson-5.0.5-dev}
lib=${SIMDJSON_LIB:-/nix/store/jglxdk9y0yfk3mc9dbr675pfmv42a89y-simdjson-5.0.5}

die() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }

[ -f "$here/gen_corpus.py" ] || die "missing gen_corpus.py"
[ -f "$here/probe.py" ] || die "missing probe.py"
[ -f "$here/matrix.py" ] || die "missing matrix.py"
[ -d "$lib/lib" ] || die "missing $lib/lib"
if [ -z "${PROBE_BIN:-}" ] || [ -z "${MATRIX_BIN:-}" ]; then
  [ -f "$dev/include/simdjson.h" ] || die "missing $dev/include/simdjson.h"
  [ -f "$here/simdjson_probe.cc" ] || die "missing simdjson_probe.cc"
  [ -f "$here/simdjson_matrix.cc" ] || die "missing simdjson_matrix.cc"
fi
mkdir -p "$work/corpus"

"$python" "$here/gen_corpus.py" --out "$work/corpus" > "$work/corpus/gen.log"

bin=${PROBE_BIN:-$work/simdjson_probe}
if [ -n "${PROBE_BIN:-}" ]; then
  [ -x "$bin" ] || die "PROBE_BIN $bin is not executable"
else
  "$cxx" -O2 -std=c++17 -I "$dev/include" "$here/simdjson_probe.cc" \
    -L "$lib/lib" -Wl,-rpath,"$lib/lib" -lsimdjson -o "$bin"
fi

matrix_bin=${MATRIX_BIN:-$work/simdjson_matrix}
if [ -n "${MATRIX_BIN:-}" ]; then
  [ -x "$matrix_bin" ] || die "MATRIX_BIN $matrix_bin is not executable"
else
  "$cxx" -O2 -std=c++17 -I "$dev/include" "$here/simdjson_matrix.cc" \
    -L "$lib/lib" -Wl,-rpath,"$lib/lib" -lsimdjson -o "$matrix_bin"
fi

"$bin" named "$work/corpus/named.txt" > "$work/simdjson-named.jsonl"
"$bin" random "$work/corpus/random.txt" > "$work/simdjson-random.jsonl"

PYTHONPATH="$site${PYTHONPATH:+:$PYTHONPATH}" "$python" "$here/probe.py" \
  --named "$work/corpus/named.txt" \
  --random "$work/corpus/random.txt" \
  --simdjson-jsonl "$work/simdjson-named.jsonl,$work/simdjson-random.jsonl" \
  --simdjson-lib "$lib/lib/libsimdjson.so.34.0.0" \
  --wheel "${WHEEL:-}" --wheel-sha256 "${WHEEL_SHA256:-}" \
  --jsonl-out "$work/records.jsonl" > "$work/rounding-report.txt"

PYTHONPATH="$site${PYTHONPATH:+:$PYTHONPATH}" "$python" "$here/matrix.py" \
  --simdjson-bin "$matrix_bin" \
  --corpus-meta "$work/corpus/meta.json" \
  --jsonl-out "$work/matrix-records.jsonl" \
  --report-out "$work/matrix-report.txt" > /dev/null

cat "$work/rounding-report.txt" "$work/matrix-report.txt" > "$work/report.txt"
cat "$work/report.txt"
