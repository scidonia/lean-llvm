#!/usr/bin/env bash
# build-simdjson.sh -- build the arm-B rows into a fused-bench binary.
#
#   SIMDJSON_DEV=/nix/store/...-simdjson-5.0.5-dev \
#   SIMDJSON_LIB=/nix/store/...-simdjson-5.0.5 \
#   nix develop -c bash probes/bench/fused/build-simdjson.sh
#
# The adapter sources and flags are the competitive gate's
# (probes/bench/simdjson-adapter/build.sh); the fused and arm-A objects must
# already exist from probes/bench/fused/build.sh.  The result is a separate
# binary, so the measured fused build keeps no simdjson dependency.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
work=${WORK:-$repo/.lake/build/fused}
dev=${SIMDJSON_DEV:?set SIMDJSON_DEV}
lib=${SIMDJSON_LIB:?set SIMDJSON_LIB}
cc=${KERNEL_CC:-clang}
cxx=${SIMDJSON_CXX:-clang++}

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11
        -falign-loops=64 -falign-functions=64 -I "$repo/kernel/json")

OUT="$work/simdjson" CXX="$cxx" SIMDJSON_DEV="$dev" SIMDJSON_LIB="$lib" \
    bash "$repo/probes/bench/simdjson-adapter/build.sh"

"$cc" "${kflags[@]}" -DHAVE_SIMDJSON -I "$repo/probes/bench/simdjson-adapter" \
    -c "$here/fused-bench.c" -o "$work/fused-bench-simdjson.o"

"$cxx" -O2 -o "$work/fused-bench-simdjson" "$work/fused-bench-simdjson.o" \
    "$work/libnative_tape.a" "$work/tape_fused.o" "$work/tape_fused_buf.o" \
    "$work/simdjson/libll_simdjson_summary.a" \
    -L"$lib/lib" -lsimdjson -Wl,-rpath,"$lib/lib"

sha256sum "$work/fused-bench-simdjson" "$work/simdjson/libll_simdjson_summary.a"
