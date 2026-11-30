#!/usr/bin/env bash
# build.sh -- build the output-contract instrument.
#
#   nix develop -c bash probes/bench/alloc-contract/build.sh
#
# Arm A's archive is the measured recipe (`probes/bench/native-tape.sh
# --lib-only`): clang at -O3 -march=x86-64-v3 -mpclmul -std=gnu11
# -falign-loops=64 -falign-functions=64.  The variant adapters are compiled by
# the same clang at the adapter's flags (`tape_abi.c`'s: -O2 plus leanc's
# cflags), because they are Lean-facing wrappers, not parser units.  The
# simdjson adapter is the adapter lane's own build.  All artifacts' sha256 are
# printed and the exe is relinked, never left stale.
#
# Environment: CC (clang), KERNEL_CC (clang), SIMDJSON_DEV, SIMDJSON_LIB, OUT.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
cc=${KERNEL_CC:-clang}
accc=${VARIANT_CC:-clang}
work=$repo/.lake/build/alloc-contract
bin=$repo/.lake/build/bin/leanllvm-json-alloc-contract
dev=${SIMDJSON_DEV:?set SIMDJSON_DEV}
lib=${SIMDJSON_LIB:?set SIMDJSON_LIB}
simd=$repo/.lake/build/simdjson-adapter
lean_prefix=$(dirname "$(dirname "$(command -v lean)")")
mkdir -p "$work"

command -v "$cc" >/dev/null 2>&1 || { echo "SETUP: no $cc" >&2; exit 2; }
command -v leanc >/dev/null 2>&1 || { echo "SETUP: no leanc" >&2; exit 2; }

printf '# arm A: the measured archive recipe\n'
CC=$cc bash "$repo/probes/bench/native-tape.sh" --lib-only

printf '# variants: the Lean-facing adapters\n'
leanflags=$(leanc --print-cflags)
"$accc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 $leanflags \
    -c "$repo/kernel/json/tape_variants.c" -o "$work/tape_variants.o"
ar rcs "$work/liballoc_contract.a" "$work/tape_variants.o"

printf '# address observable\n'
mkdir -p "$repo/.lake/build/structural"
"$accc" -O2 -march=x86-64-v3 -std=gnu11 $leanflags \
    -c "$repo/probes/bench/structural_ptr.c" \
    -o "$repo/.lake/build/structural/structural_ptr.o"

printf '# arm B: the simdjson adapter\n'
OUT="$simd" CXX=clang++ SIMDJSON_DEV="$dev" SIMDJSON_LIB="$lib" \
    LEAN_INCLUDE="$lean_prefix/include" \
    bash "$repo/probes/bench/simdjson-adapter/build.sh"

printf '# link\n'
rm -f "$bin"
( cd "$repo" && lake build leanllvm-json-alloc-contract )
[ -x "$bin" ] || { echo "SETUP: absent $bin" >&2; exit 2; }

printf '\nartifacts\n'
sha256sum "$repo/.lake/build/native-tape/libnative_tape.a" \
    "$work/liballoc_contract.a" "$work/tape_variants.o" \
    "$repo/.lake/build/simdjson-adapter/libll_simdjson_lean.a" \
    "$repo/.lake/build/structural/structural_ptr.o" "$bin"
printf 'compiler_kernel=%s\n' "$("$cc" --version | head -1)"
printf 'compiler_variants=%s\n' "$("$accc" --version | head -1)"
printf 'compiler_lean_c=%s\n' "$(leanc --version 2>&1 | head -1)"
printf 'lean=%s\n' "$(lean --version)"
