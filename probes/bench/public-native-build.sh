#!/usr/bin/env bash
# Build the public entry with the mask operation selected.
#
#   nix develop -c bash probes/bench/public-native-build.sh
#
# The kernel is outside Lake (`kernel/json/README.md`), so this script is the
# link's object half: it compiles the stage-1 mask unit at the measured line and
# the Lean FFI adapter, into `.lake/build/callsite/`, which the two `lean_exe`
# entries' `moreLinkArgs` names.  It then builds the check and bench
# executables.  `CC=leanc` is the image's correction: the dev shell's `CC=gcc`
# orders `-lLean` before `-lLeanExport` and the link fails.
#
# Assertions, so a silent fallback is a failure rather than a pass:
#   * the adapter imports `leanllvm_json_s1_masks`;
#   * the kernel object defines it, and the adapter does not;
#   * each executable defines the kernel, the adapter, and the extern the Lean
#     code names.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
build=$repo/.lake/build/callsite
mkdir -p "$build"

# The stage-1 unit's measured compiler line (`build49.sh:17`, the route's and
# the masks test's kernel line).
kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 \
        -falign-functions=64 -I "$repo/kernel/json")
clang "${kflags[@]}" -c "$repo/kernel/json/s1_block.c" -o "$build/s1_block.o"

# The adapter at -O2, at the same target features so the two objects agree on
# the instruction set the linked unit uses.
clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 $(leanc --print-cflags) \
  -I "$repo/kernel/json" -c "$here/mask_skip.c" -o "$build/mask_skip.o"

if [ "$(nm -u "$build/mask_skip.o" | grep -c ' leanllvm_json_s1_masks$')" -ne 1 ]; then
  echo "build: the adapter does not import leanllvm_json_s1_masks" >&2
  exit 1
fi
if [ "$(nm --defined-only "$build/s1_block.o" | grep -c ' T leanllvm_json_s1_masks$')" -ne 1 ]; then
  echo "build: the kernel object does not define leanllvm_json_s1_masks" >&2
  exit 1
fi
if [ "$(nm --defined-only "$build/mask_skip.o" | grep -c ' leanllvm_json_s1_masks$')" -ne 0 ]; then
  echo "build: the adapter defines the kernel it is supposed to call" >&2
  exit 1
fi

cd "$repo"
CC=leanc lake build leanllvm-json-public-native-check \
  leanllvm-json-public-native-bench

check_exe=$repo/.lake/build/bin/leanllvm-json-public-native-check
bench_exe=$repo/.lake/build/bin/leanllvm-json-public-native-bench
for exe in "$check_exe" "$bench_exe"; do
  [ -x "$exe" ] || { echo "build: absent executable: $exe" >&2; exit 1; }
done

# The check executable only reads the theorem values, so its `main` names no
# skip and the linker drops the two objects.  The bench is the linked unit: its
# parse calls the adapter, which calls the kernel, and both symbols must be in
# the executable's symbol table.
if [ "$(nm "$bench_exe" | grep -c ' T leanllvm_json_s1_masks$')" -ne 1 ]; then
  echo "build: the bench does not define the stage-1 mask unit" >&2
  exit 1
fi
if [ "$(nm "$bench_exe" | grep -cE ' [Tt] leanllvm_json_mask_skip$')" -ne 1 ]; then
  echo "build: the bench does not define the FFI adapter" >&2
  exit 1
fi
if [ "$(nm "$bench_exe" | grep -cE ' [Tt] leanllvm_json_mask_stats$')" -ne 1 ]; then
  echo "build: the bench does not define the counter reader" >&2
  exit 1
fi

echo "ok: linked unit built"
