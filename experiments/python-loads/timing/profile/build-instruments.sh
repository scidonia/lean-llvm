#!/usr/bin/env bash
# Build the diagnostic artifacts on the worker.  Nothing here is shipped.
#
# PROBE must contain stageprobe.c, module_probe.c and presize.c (this
# directory).  ROOT is the experiment tree (include/, walk/, src/).
# Two tick configurations of the builder are built from the same source:
# llprobe/ is rdtscp (the default), llclock/ adds -DPROBE_CLOCK.
set -euo pipefail

ROOT=${ROOT:-$HOME/pyprof/python-loads}
PROBE=${PROBE:-$HOME/pyprof}
PY=/nix/store/x9ibaxp13lfxm9ksvr9j8mg7kv49qwdc-python3-3.12.16
GCC=/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin/gcc
PYINC=$("$PY/bin/python3" -c 'import sysconfig;print(sysconfig.get_paths()["include"])')
EXT=$("$PY/bin/python3" -c 'import sysconfig;print(sysconfig.get_config_var("EXT_SUFFIX"))')

CFLAGS="-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64"

WALK="$ROOT/walk"
INC="$ROOT/include"

mkdir -p "$PROBE/build" "$PROBE/llprobe"

cd "$ROOT"

echo "== stageprobe"
"$GCC" $CFLAGS -I"$INC" -I"$WALK" \
    "$PROBE/stageprobe.c" \
    "$WALK/stage2_noevent.c" "$WALK/escape.c" "$WALK/s1_block.c" \
    "$WALK/entry.c" "$WALK/utf8.c" \
    -o "$PROBE/build/stageprobe"

echo "== llprobe package"
cp src/leanllvm_json_loads/__init__.py "$PROBE/llprobe/__init__.py"
"$GCC" $CFLAGS -fPIC -shared -I"$INC" -I"$WALK" -I"$PYINC" \
    "$PROBE/module_probe.c" "$WALK/loads_run.c" \
    "$WALK/stage2_noevent.c" "$WALK/escape.c" "$WALK/s1_block.c" \
    "$WALK/entry.c" "$WALK/utf8.c" \
    -o "$PROBE/llprobe/_loads$EXT"

echo "== llclock package"
mkdir -p "$PROBE/llclock"
cp src/leanllvm_json_loads/__init__.py "$PROBE/llclock/__init__.py"
"$GCC" $CFLAGS -DPROBE_CLOCK -fPIC -shared -I"$INC" -I"$WALK" -I"$PYINC" \
    "$PROBE/module_probe.c" "$WALK/loads_run.c" \
    "$WALK/stage2_noevent.c" "$WALK/escape.c" "$WALK/s1_block.c" \
    "$WALK/entry.c" "$WALK/utf8.c" \
    -o "$PROBE/llclock/_loads$EXT"

echo "== presizeprobe"
"$GCC" $CFLAGS -fPIC -shared -I"$PYINC" \
    "$PROBE/presize.c" -o "$PROBE/build/presizeprobe$EXT"

echo "== done"
ls -l "$PROBE/build/stageprobe" "$PROBE/build/presizeprobe$EXT" \
      "$PROBE/llprobe/_loads$EXT" "$PROBE/llclock/_loads$EXT"
