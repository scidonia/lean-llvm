#!/usr/bin/env bash
# Run the decoded-value comparison: Lean's parseBytes+decodeTape+fold, simdjson
# 5.0.5's dom::parser::parse+walk and parse+owned-tree+fold, and yjson, over one
# corpus, on one pinned core.  The Lean tape row and simdjson's stage 1 row are
# timed too; the driver keeps them in separate reports and prints no quotient
# for them.  The owned-tree pair is the like-for-like row; the DOM pair is
# cross-representation continuity.
#
#   bash probes/bench/same-output.sh --build
#   bash probes/bench/same-output.sh --label session-1
#
# `--build` builds both arms: the Lean exe through `nix develop -c env CC=leanc
# lake build`, the C++ arm against the realised simdjson dev and lib outputs.
# A run does not build.  Everything is overridable from the environment:
#
#   LEAN_BIN, SIMDJSON_BIN, SIMDJSON_DEV, SIMDJSON_LIB
#   CORPUS, MANIFEST, CANONICAL_PY
#   PYTHON, YJSON_PATH, YJSON_LD_LIBRARY_PATH
#   CPU, ROUNDS, REPS, RAW, SUMMARY, LABEL
#
# The corpus is `experiments/python-loads/corpus/` with its `manifest.tsv`
# (sha256 768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae).
# The driver verifies every document's sha256 before any row is timed.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)

lean_bin=${LEAN_BIN:-$repo/.lake/build/bin/leanllvm-json-file-bench}
simdjson_bin=${SIMDJSON_BIN:-$repo/.lake/build/bin/simdjson-dom-bench}
dev=${SIMDJSON_DEV:-/nix/store/m2i8165bayxxgzj3fbvdg6gihz6na93d-simdjson-5.0.5-dev}
lib=${SIMDJSON_LIB:-/nix/store/jglxdk9y0yfk3mc9dbr675pfmv42a89y-simdjson-5.0.5}
corpus=${CORPUS:-/home/gavin/.omp/wt/python-loads/experiments/python-loads/corpus}
manifest=${MANIFEST:-/home/gavin/.omp/wt/python-loads/experiments/python-loads/manifest.tsv}
canonical_py=${CANONICAL_PY:-/home/gavin/.omp/wt/python-loads/experiments/python-loads/bench/canonical.py}
python=${PYTHON:-python3}
yjson_path=${YJSON_PATH:-}
yjson_ld=${YJSON_LD_LIBRARY_PATH:-}
cpu=${CPU:-0}
rounds=${ROUNDS:-3}
reps=${REPS:-9}
raw=${RAW:-$repo/probes/bench/same-machine/raw-same-output.jsonl}
summary=${SUMMARY:-$repo/probes/bench/same-machine/summary-same-output.json}
label=${LABEL:-same-output}

build=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --build) build=1; shift ;;
    --label) label=${2:?}; shift 2 ;;
    *) echo "same-output: unknown argument $1" >&2; exit 2 ;;
  esac
done

if [ "$build" = 1 ]; then
  [ -f "$dev/include/simdjson.h" ] || {
    echo "same-output: absent $dev; realise it with" >&2
    echo "  nix build --no-link --print-out-paths 'nixpkgs#simdjson.dev'" >&2
    exit 3
  }
  [ -f "$lib/lib/libsimdjson.so" ] || {
    echo "same-output: absent $lib; realise it with" >&2
    echo "  nix build --no-link --print-out-paths 'nixpkgs#simdjson'" >&2
    exit 3
  }
  ( cd "$repo" && nix develop -c env CC=leanc lake build leanllvm-json-file-bench )
  mkdir -p "$(dirname "$simdjson_bin")"
  ( cd "$repo" && nix develop -c env CC=leanc clang++ \
      -O3 -march=x86-64-v3 -mpclmul -std=c++17 \
      -falign-loops=64 -falign-functions=64 \
      -I"$dev/include" \
      -o "$simdjson_bin" probes/bench/simdjson-dom-bench.cc \
      -L"$lib/lib" -lsimdjson -Wl,-rpath,"$lib/lib" )
fi

for exe in "$lean_bin" "$simdjson_bin"; do
  [ -x "$exe" ] || { echo "same-output: $exe is not executable (use --build)" >&2; exit 3; }
done

exec env \
  ${yjson_path:+PYTHONPATH="$yjson_path"} \
  ${yjson_ld:+LD_LIBRARY_PATH="$yjson_ld"} \
  "$python" "$here/same-machine-compare.py" \
    --corpus "$corpus" \
    --manifest "$manifest" \
    --lean-bin "$lean_bin" \
    --simdjson-bin "$simdjson_bin" \
    --canonical-py "$canonical_py" \
    --cpu "$cpu" \
    --rounds "$rounds" \
    --reps "$reps" \
    --raw "$raw" \
    --summary "$summary" \
    --label "$label"
