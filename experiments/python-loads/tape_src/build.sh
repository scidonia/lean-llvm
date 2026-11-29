#!/usr/bin/env bash
# Build the record-driven extension against the repository's native tape.
#
#   PY=<python3.12> CC=<clang> bash experiments/python-loads/tape_src/build.sh
#
# The parser objects are compiled with `probes/bench/native-tape.sh`'s kernel
# flags, so the parse inside this extension is the one the gate measured; the
# Python builder is compiled with the same flags plus `-fPIC` and `-shared`.
# Nothing under `kernel/json/` is edited: the file list below is the gate's own
# `s1_block entry escape utf8 tape_walk tape_native` set.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
exp=$(cd "$here/.." && pwd)
repo=$(cd "$exp/../.." && pwd)
out=${OUT:-$exp/build}

PY=${PY:?set PY to a CPython 3.12 interpreter}
CC=${CC:-clang}
OPT=${OPT:--O3}

kflags=("$OPT" -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64)
inc=$("$PY" -c 'import sysconfig; print(sysconfig.get_paths()["include"])')
suffix=$("$PY" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')

mkdir -p "$out"
objs=()
for f in s1_block entry escape utf8 tape_walk tape_native; do
  o=$out/$f.o
  "$CC" "${kflags[@]}" -fPIC -I "$repo/kernel/json" -c "$repo/kernel/json/$f.c" -o "$o"
  objs+=("$o")
done
"$CC" "${kflags[@]}" -fPIC -I "$repo/kernel/json" -I "$inc" \
  -c "$here/module_tape.c" -o "$out/module_tape.o"
objs+=("$out/module_tape.o")
"$CC" -shared -o "$out/tape_native$suffix" "${objs[@]}" -lm

printf 'cc=%s\n' "$("$CC" --version | head -1)"
printf 'kernel_flags=%s\n' "${kflags[*]}"
printf 'python=%s\n' "$("$PY" -c 'import sys; print(sys.version.split()[0])')"
printf 'include=%s\n' "$inc"
printf 'so=%s\n' "$out/tape_native$suffix"
printf 'so_sha256=%s\n' "$(sha256sum "$out/tape_native$suffix" | cut -d' ' -f1)"
for f in s1_block entry escape utf8 tape_walk tape_native; do
  printf 'src=%s sha256=%s\n' "kernel/json/$f.c" \
    "$(sha256sum "$repo/kernel/json/$f.c" | cut -d' ' -f1)"
done
printf 'src=module_tape.c sha256=%s\n' \
  "$(sha256sum "$here/module_tape.c" | cut -d' ' -f1)"
