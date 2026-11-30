#!/usr/bin/env bash
# endpoint-build.sh -- build the Lean tape endpoint with the flat entry.
#
#   nix develop -c bash probes/bench/flat/endpoint-build.sh
#
# The native archive is the committed recipe with the flat entry and its two
# walk instances added; the Lean adapter calls `leanllvm_json_tape_flat`.  The
# paired exe links that archive beside the simdjson adapter, and the tape-check
# exe drives the end-to-end differential through the same entry.
#
# The simdjson and Lean store paths are the ones the gate's build record names;
# they are realised on the worker.
set -euo pipefail
export LC_ALL=C

repo=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$repo"

# The endpoint is compiled at the gate's compiler, not the dev shell's
# CC=leanc: the dev shell exports CC/CXX as gcc wrappers, and inheriting them
# built the pair's producer and adapter with gcc 16.2.0.
cc=${KERNEL_CC:-clang}
export FLAT_VALIDATE=${FLAT_VALIDATE:-0}
export TAPE_BATCH=${TAPE_BATCH:-0}
cxx=${VARIANT_CXX:-clang++}
dev=/nix/store/m2i8165bayxxgzj3fbvdg6gihz6na93d-simdjson-5.0.5-dev
lib=/nix/store/jglxdk9y0yfk3mc9dbr675pfmv42a89y-simdjson-5.0.5
leaninc=/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/include

command -v lake >/dev/null || { echo "SETUP: run under nix develop" >&2; exit 2; }
command -v "$cc" >/dev/null || { echo "SETUP: no $cc" >&2; exit 2; }

mkdir -p .lake/build/structural .lake/build/simdjson-adapter

printf '# native archive (flat entry)\n'
CC="$cc" bash probes/bench/native-tape.sh --lib-only

printf '# simdjson adapter\n'
SIMDJSON_DEV="$dev" SIMDJSON_LIB="$lib" LEAN_INCLUDE="$leaninc" CXX="$cxx" \
  OUT="$PWD/.lake/build/simdjson-adapter" \
  bash probes/bench/simdjson-adapter/build.sh

printf '# address observable\n'
leanflags=$(leanc --print-cflags)
"$cc" -O3 -march=x86-64-v3 -std=gnu11 $leanflags \
  -c probes/bench/structural_ptr.c \
  -o .lake/build/structural/structural_ptr.o

printf '# Lean exes\n'
rm -f .lake/build/bin/leanllvm-json-structural-pair
lake build leanllvm-json-structural-pair
rm -f .lake/build/bin/leanllvm-native-tape-check
lake build leanllvm-native-tape-check

# The fold is pinned by kernel/json/structural-fold.ld. A KEEP that matches
# nothing leaves the script silently ineffective, so check the address the
# link produced: the hot loop must sit at the fixed 0x20 phase in its page.
printf '# fold placement\n'
fold_addr=$(nm -an .lake/build/bin/leanllvm-json-structural-pair 2>/dev/null |
  awk '$3 ~ /_StructuralSummary_foldWordLoop___redArg$/ { print $1 }')
case "$fold_addr" in
  *020) printf 'foldWordLoop=%s (pinned phase 0x20)\n' "$fold_addr" ;;
  *) printf 'SETUP: fold is not pinned: foldWordLoop at %s\n' "${fold_addr:-absent}" >&2
     exit 2 ;;
esac

printf '# hashes\n'
sha256sum \
  .lake/build/native-tape/libnative_tape.a \
  .lake/build/simdjson-adapter/libll_simdjson_lean.a \
  .lake/build/structural/structural_ptr.o \
  .lake/build/bin/leanllvm-json-structural-pair \
  .lake/build/bin/leanllvm-native-tape-check
