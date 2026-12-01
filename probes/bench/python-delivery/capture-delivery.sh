#!/usr/bin/env bash
# capture-delivery.sh -- build the diagnostic module and pin the delivery stream.
#
#   nix develop -c bash probes/bench/python-delivery/capture-delivery.sh
#
# The normal module is `build.sh`'s, and this script leaves it alone.  It adds
# one object compiled with `PDJSON_DUMP_DELIVER`, a hook that exists in no
# normal build: it runs the shipped `leanllvm_json_tape_deliver` through the
# binding's own `tape_records`, then the shipped `deliver_value_fast` over the
# words, and prints the record words, the arena bytes and a canonical rendering
# of the built object.  The output is `capture-delivery.txt`, the fixture the
# Lean model is checked against.
#
# The yyjson object is rebuilt here without LTO: binutils' linker cannot read
# the normal build's LTO object without the plugin, and this is a capture, not a
# measurement.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
cc=${CC:-clang}
py=${PYTHON:-python3}
out=${OUT:-$here/build}

command -v "$cc" >/dev/null 2>&1 || { echo "no $cc on PATH; run under nix develop" >&2; exit 2; }
command -v "$py" >/dev/null 2>&1 || { echo "no $py on PATH; run under nix develop" >&2; exit 2; }

SRC=$repo OUT=$out bash "$here/build.sh" >/dev/null

dump=$here/build/dump
mkdir -p "$dump"
pinc=$("$py" -c 'import sysconfig; print(sysconfig.get_paths()["include"])')
ext=$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
ydir=$repo/probes/bench/yyjson/build/yyjson-0.13.0/src

"$cc" -std=c11 -O3 -DNDEBUG -Wall -Wextra -Werror -fPIC -I "$ydir" \
  -c "$ydir/yyjson.c" -o "$dump/yyjson.o"
"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -fPIC -shared \
  -DPDJSON_DUMP_DELIVER -I "$pinc" -I "$repo/kernel/json" -I "$ydir" \
  "$here/pdjson.c" "$dump/yyjson.o" "$out/libnative_tape.a" \
  "$out/libdeliver_tape.a" -lm -o "$dump/pdjson$ext"

{
  printf '# capture\n'
  printf 'compiler: %s\n' "$("$cc" --version | head -1)"
  printf 'capture macro: PDJSON_DUMP_DELIVER\n'
  "$py" "$here/capture-delivery.py" "$dump/pdjson$ext" \
    "$here/delivery-fixture.json"
} | tee "$here/capture-delivery.txt"
