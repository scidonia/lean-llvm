#!/usr/bin/env bash
# build.sh -- build the paired producer measurement.
#
#   CC=clang bash probes/bench/pipeline/build.sh
#
# The measured arm is built from the pristine sources at the tree the script
# runs in, with `probes/bench/native-tape.sh`'s kernel flags.  The experimental
# arm is `kernel/json/tape_pipe.c` over its own copies of the same proved
# units.  Both archives and every object's sha256 are printed; the exe is
# relinked from scratch.
#
# Environment: CC (clang), REPO (default: this tree root).
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=${REPO:-$(cd "$here/../../.." && pwd)}
cc=${CC:-clang}
work=$repo/.lake/build/pipeline
bin=$work/pipeline-bench
probe=$work/pipeline-probe

command -v "$cc" >/dev/null 2>&1 || { echo "SETUP: no $cc" >&2; exit 2; }

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$repo/kernel/json")
bflags=(-O2 -march=x86-64-v3 -std=gnu11 -I "$repo/kernel/json")

proved=(s1_block entry escape utf8)

rm -rf "$work"
mkdir -p "$work/measured" "$work/pipe" "$work/probe"

for f in "${proved[@]}"; do
  "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" \
      -o "$work/measured/$f.o"
  "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" \
      -o "$work/pipe/$f.o"
  "$cc" "${kflags[@]}" -c "$repo/kernel/json/$f.c" \
      -o "$work/probe/$f.o"
done

"$cc" "${kflags[@]}" -c "$repo/kernel/json/tape_native.c" \
    -o "$work/measured/tape_native.o"
"$cc" "${kflags[@]}" -c "$repo/kernel/json/tape_pipe.c" \
    -o "$work/pipe/tape_pipe.o"
"$cc" "${kflags[@]}" -DTAPE_PIPE_PROBE -c "$repo/kernel/json/tape_pipe.c" \
    -o "$work/probe/tape_pipe.o"

ar rcs "$work/measured/libmeasured.a" "$work"/measured/*.o
ar rcs "$work/pipe/libpipe.a" "$work"/pipe/*.o
ar rcs "$work/probe/libpipe_probe.a" "$work"/probe/*.o

"$cc" "${bflags[@]}" -c "$here/pipeline-bench.c" -o "$work/bench.o"
"$cc" "${bflags[@]}" -DTAPE_PIPE_PROBE -c "$here/pipeline-bench.c" \
    -o "$work/bench_probe.o"

rm -f "$bin" "$probe"
"$cc" -o "$bin" "$work/bench.o" "$work/measured/libmeasured.a" \
    "$work/pipe/libpipe.a"
"$cc" -o "$probe" "$work/bench_probe.o" "$work/measured/libmeasured.a" \
    "$work/probe/libpipe_probe.a"

printf '\n== build ==\n'
printf 'compiler: %s\n' "$("$cc" --version | head -1)"
printf 'kernel_flags: %s\n' "${kflags[*]}"
printf 'bench_flags: %s\n' "${bflags[*]}"
printf 'exe=%s sha256=%s\n' "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)"
printf 'probe=%s sha256=%s\n' "$probe" "$(sha256sum "$probe" | cut -d' ' -f1)"
printf 'measured_archive sha256=%s\n' \
    "$(sha256sum "$work/measured/libmeasured.a" | cut -d' ' -f1)"
printf 'pipe_archive sha256=%s\n' \
    "$(sha256sum "$work/pipe/libpipe.a" | cut -d' ' -f1)"
printf 'probe_archive sha256=%s\n' \
    "$(sha256sum "$work/probe/libpipe_probe.a" | cut -d' ' -f1)"
printf '\n== objects ==\n'
sha256sum "$work"/measured/*.o "$work"/pipe/*.o "$work"/probe/*.o
printf '\n== sources ==\n'
sha256sum "$repo/kernel/json/tape_native.c" "$repo/kernel/json/tape_walk.c" \
    "$repo/kernel/json/tape_pipe.c" "$repo/kernel/json/tape_walk_pipe.c" \
    "$repo/kernel/json/s1_block.c" "$repo/kernel/json/entry.c" \
    "$repo/kernel/json/escape.c" "$repo/kernel/json/utf8.c" \
    "$here/pipeline-bench.c"
