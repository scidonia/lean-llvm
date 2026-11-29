#!/usr/bin/env bash
# Build the public entry with the mask operation selected.
#
#   nix develop -c bash probes/bench/public-native-build.sh
#
# The kernel is outside Lake (`kernel/json/README.md`), so this script is the
# link's object half: it compiles the stage-1 mask unit at the measured line and
# the Lean FFI adapter, into `.lake/build/callsite/`, which the `lean_exe`
# entries' `moreLinkArgs` name.  It then builds the check and bench executables.
# `CC=leanc` is the image's correction: the dev shell's `CC=gcc` orders `-lLean`
# before `-lLeanExport` and the link fails.
#
# The adapter is compiled twice from the one source:
#   * `mask_skip.o` — the release object.  No counters, so the skip is a pure
#     scan and concurrent parses share no C state.  The timing executable links
#     this, because it times the configuration intended to ship.
#   * `mask_skip_counted.o` — the certification object, with
#     `LEANLLVM_MASK_SKIP_COUNTERS`.  It carries the per-thread counters the
#     eligibility assertions read.  The certification executable links this.
#
# Assertions, so a silent fallback is a failure rather than a pass:
#   * each adapter object imports `leanllvm_json_s1_masks` and defines neither
#     it nor the kernel;
#   * each defines the counter reader and the presence word, so the linked
#     symbol set is the same in both configurations;
#   * the counted object carries the counter storage and the release object
#     does not;
#   * each executable defines the kernel, the adapter, the counter reader and
#     the presence word.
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
# the instruction set the linked unit uses.  Two objects from one source: the
# release adapter has no counters, the certification adapter does.
clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 $(leanc --print-cflags) \
  -I "$repo/kernel/json" -c "$here/mask_skip.c" -o "$build/mask_skip.o"
clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -DLEANLLVM_MASK_SKIP_COUNTERS \
  $(leanc --print-cflags) \
  -I "$repo/kernel/json" -c "$here/mask_skip.c" -o "$build/mask_skip_counted.o"

for obj in "$build/mask_skip.o" "$build/mask_skip_counted.o"; do
  if [ "$(nm -u "$obj" | grep -c ' leanllvm_json_s1_masks$')" -ne 1 ]; then
    echo "build: $obj does not import leanllvm_json_s1_masks" >&2
    exit 1
  fi
  if [ "$(nm --defined-only "$obj" | grep -c ' leanllvm_json_s1_masks$')" -ne 0 ]; then
    echo "build: $obj defines the kernel it is supposed to call" >&2
    exit 1
  fi
  if [ "$(nm --defined-only "$obj" | grep -c ' T leanllvm_json_mask_stats$')" -ne 1 ]; then
    echo "build: $obj does not define the counter reader" >&2
    exit 1
  fi
  if [ "$(nm --defined-only "$obj" | grep -c ' T leanllvm_json_mask_counters$')" -ne 1 ]; then
    echo "build: $obj does not define the counter presence word" >&2
    exit 1
  fi
done
if [ "$(nm --defined-only "$build/s1_block.o" | grep -c ' T leanllvm_json_s1_masks$')" -ne 1 ]; then
  echo "build: the kernel object does not define leanllvm_json_s1_masks" >&2
  exit 1
fi

# The flag's effect on storage: the counted object holds the three counter
# words, the release object holds none.  These are local symbols, so they are
# present only where the increments are compiled in.
if [ "$(nm --defined-only "$build/mask_skip_counted.o" | grep -c ' skip_entries$')" -ne 1 ]; then
  echo "build: the counted adapter has no entry counter" >&2
  exit 1
fi
if [ "$(nm --defined-only "$build/mask_skip.o" | grep -c ' skip_entries$')" -ne 0 ]; then
  echo "build: the release adapter still carries the entry counter" >&2
  exit 1
fi

cd "$repo"
CC=leanc lake build leanllvm-json-public-native-check \
  leanllvm-json-public-native-bench \
  leanllvm-json-public-native-paired

check_exe=$repo/.lake/build/bin/leanllvm-json-public-native-check
bench_exe=$repo/.lake/build/bin/leanllvm-json-public-native-bench
paired_exe=$repo/.lake/build/bin/leanllvm-json-public-native-paired
for exe in "$check_exe" "$bench_exe" "$paired_exe"; do
  [ -x "$exe" ] || { echo "build: absent executable: $exe" >&2; exit 1; }
done

# The check executable only reads the theorem values, so its `main` names no
# skip and the linker drops the objects.  The two benchmarks are the linked
# unit: their parse calls the adapter, which calls the kernel, and the adapter
# surface — the skip, the counter reader and the presence word — is the same
# four symbols in both.  Which counter configuration each carries is asserted
# at run time by `public-native-check.sh`, since that is a property of the
# object the link selected, not of the symbol table.
for exe in "$bench_exe" "$paired_exe"; do
  if [ "$(nm "$exe" | grep -c ' T leanllvm_json_s1_masks$')" -ne 1 ]; then
    echo "build: $exe does not define the stage-1 mask unit" >&2
    exit 1
  fi
  if [ "$(nm "$exe" | grep -cE ' [Tt] leanllvm_json_mask_skip$')" -ne 1 ]; then
    echo "build: $exe does not define the FFI adapter" >&2
    exit 1
  fi
  if [ "$(nm "$exe" | grep -cE ' [Tt] leanllvm_json_mask_stats$')" -ne 1 ]; then
    echo "build: $exe does not define the counter reader" >&2
    exit 1
  fi
  if [ "$(nm "$exe" | grep -cE ' [Tt] leanllvm_json_mask_counters$')" -ne 1 ]; then
    echo "build: $exe does not define the counter presence word" >&2
    exit 1
  fi
done

echo "ok: linked unit built"
