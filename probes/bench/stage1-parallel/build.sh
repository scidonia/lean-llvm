#!/usr/bin/env bash
# build.sh -- build the stage-1-parallel probe and its measured arm.
#
#   CC=clang bash probes/bench/stage1-parallel/build.sh
#
# The measured arm is `kernel/json/tape_native.c` over the proved stage-1 units,
# at the competitive gate's flags.  Its objects are compiled once into
# `measured/`, archived, and hashed; the probe's translation unit is compiled
# separately and links those same objects.  No measured object is compiled with
# a probe macro.
#
# Environment: CC (clang), REPO (this tree), WORK (default .lake/build/stage1-parallel).
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=${REPO:-$(cd "$here/../../.." && pwd)}
cc=${CC:-clang}
work=${WORK:-$repo/.lake/build/stage1-parallel}
bin=$work/s1par
ar=${AR:-}

if ! command -v "$cc" >/dev/null 2>&1; then
  for c in /nix/store/*-clang-wrapper-21.1.8/bin/clang; do
    [ -x "$c" ] && cc=$c && break
  done
fi
command -v "$cc" >/dev/null 2>&1 || { echo "SETUP: no clang (set CC)" >&2; exit 2; }
if [ -z "$ar" ]; then
  if command -v ar >/dev/null 2>&1; then
    ar=$(command -v ar)
  else
    for a in /nix/store/*-binutils-wrapper-2.46/bin/ar /nix/store/*-binutils-2.46/bin/ar; do
      [ -x "$a" ] && ar=$a && break
    done
  fi
fi
command -v "$ar" >/dev/null 2>&1 || { echo "SETUP: no ar (set AR)" >&2; exit 2; }

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")
bflags=(-O2 -march=x86-64-v3 -std=gnu11 -pthread -I "$repo/kernel/json" -I "$here")

rm -rf "$work"
mkdir -p "$work/measured" "$work/probe"

for f in s1_block entry escape utf8; do
  "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" -o "$work/measured/$f.o"
  cp "$work/measured/$f.o" "$work/probe/$f.o"
done
"$cc" "${kflags[@]}" -c "$repo/kernel/json/tape_native.c" \
    -o "$work/measured/tape_native.o"
"$ar" rcs "$work/measured/libmeasured.a" "$work"/measured/*.o

"$cc" "${kflags[@]}" -pthread -c "$here/s1par.c" -o "$work/probe/s1par.o"
"$cc" "${bflags[@]}" -c "$here/s1par_main.c" -o "$work/probe/s1par_main.o"

"$cc" -O2 -march=x86-64-v3 -pthread -o "$bin" \
    "$work/probe/s1par_main.o" "$work/probe/s1par.o" \
    "$work/measured/libmeasured.a"

printf '== build ==\n'
printf 'compiler: %s\n' "$("$cc" --version | head -1)"
printf 'kernel_flags: %s\n' "${kflags[*]}"
printf 'bench_flags: %s\n' "${bflags[*]}"
printf 'exe=%s sha256=%s\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
printf 'measured_archive=%s sha256=%s\n' "$work/measured/libmeasured.a" \
    "$(sha256sum "$work/measured/libmeasured.a" | cut -d' ' -f1)"
printf '\n== measured objects ==\n'
sha256sum "$work"/measured/*.o
printf '\n== probe objects ==\n'
sha256sum "$work"/probe/*.o
printf '\n== sources ==\n'
sha256sum "$repo"/kernel/json/s1_block.c "$repo"/kernel/json/entry.c \
    "$repo"/kernel/json/escape.c "$repo"/kernel/json/utf8.c \
    "$repo"/kernel/json/tape_native.c "$repo"/kernel/json/tape_walk.c \
    "$repo"/kernel/json/s1_block.h "$repo"/kernel/json/entry.h \
    "$repo"/kernel/json/escape.h "$repo"/kernel/json/utf8.h \
    "$repo"/kernel/json/tape_native.h "$repo"/kernel/json/tape_pos.h \
    "$repo"/kernel/json/tape_bodyscan.h "$repo"/kernel/json/tape_sink.h \
    "$here"/s1par.c "$here"/s1par.h "$here"/s1par_pos.h \
    "$here"/s1par_walk_array.c "$here"/s1par_main.c
