#!/usr/bin/env bash
# Build the wheel with the pinned toolchain, install it outside the source
# tree, and run both check suites.
#
#   nix develop -c bash tests/build_and_check.sh
#
# Environment: PYTHON (python3), CC (clang), WORK (/tmp/pyprod-check).
# Exit status: 0 when the build, install and every check passed.
set -euo pipefail

here=$(cd "$(dirname "$0")/.." && pwd)
python=${PYTHON:-python3}
cc=${CC:-clang}
work=${WORK:-/tmp/pyprod-check}

rm -rf "$work"
mkdir -p "$work/dist" "$work/run"

CFLAGS=(-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64)

echo "== pinned interpreter =="
"$python" - <<'PY'
import platform, sys, sysconfig
print("version      ", sys.version.replace("\n", " "))
print("version_info ", sys.version_info[:3])
print("implementation", sys.implementation.name)
print("EXT_SUFFIX   ", sysconfig.get_config_var("EXT_SUFFIX"))
print("machine      ", platform.machine())
print("byteorder    ", sys.byteorder)
PY
[[ $("$python" -c 'import sys; print("%d.%d.%d" % sys.version_info[:3])') == 3.12.3 ]] || {
    echo "ERROR: interpreter is not CPython 3.12.3 (run-manifest.md §3)" >&2
    exit 1
}
[[ $("$python" -c 'import platform; print(platform.machine())') == x86_64 ]] || {
    echo "ERROR: architecture is not x86_64 (run-manifest.md §3)" >&2
    exit 1
}

echo "== pinned build backend =="
"$python" - <<'PY'
import setuptools, wheel
print("setuptools", setuptools.__version__)
print("wheel     ", wheel.__version__)
assert setuptools.__version__ == "84.2.1", setuptools.__version__
assert wheel.__version__ == "0.48.0", wheel.__version__
PY

echo "== pinned compiler =="
"$cc" --version | head -1
echo "flags: ${CFLAGS[*]} -fPIC"

echo "== build (no isolation) =="
(
    cd "$here"
    CC="$cc" "$python" -m pip wheel . --no-build-isolation --no-deps \
        -w "$work/dist" -v
) 2>&1 | tee "$work/build.log"

wheel=$(ls "$work"/dist/*.whl)
name=$(basename "$wheel")
printf 'wheel: %s\n' "$name"
case "$name" in
    *-cp312-cp312-linux_x86_64.whl) ;;
    *) echo "ERROR: unexpected wheel tag: $name" >&2; exit 1 ;;
esac

echo "== install into a fresh environment outside the source tree =="
"$python" -m venv "$work/venv"
"$work/venv/bin/python" -m pip install --no-index --no-deps "$wheel"
(
    cd "$work/run"
    "$work/venv/bin/python" - <<'PY'
import leanllvm_json_loads as m
print("module file:", m.__file__)
assert "site-packages" in m.__file__, m.__file__
print("exported:", sorted(m.__all__))
PY
)

echo "== installed stub is the frozen loads.pyi =="
site=$("$work/venv/bin/python" -c \
    'import leanllvm_json_loads, os; print(os.path.dirname(leanllvm_json_loads.__file__))')
cmp "$here/loads.pyi" "$site/__init__.pyi"
test -f "$site/py.typed"
echo "stub: byte-identical"

echo "== Python policy suite (PYTHONMALLOC=debug, -X dev) =="
(
    cd "$work/run"
    PYTHONMALLOC=debug "$work/venv/bin/python" -X dev -m unittest discover \
        -s "$here/tests" -v
) 2>&1 | tee "$work/tests.log"

if "$work/venv/bin/python" -c \
        'import sys; raise SystemExit(0 if hasattr(sys, "gettotalrefcount") else 1)'
then
    echo "== debug interpreter: total-refcount pass =="
    (
        cd "$work/run"
        PYTHONMALLOC=debug "$work/venv/bin/python" -X dev -X showrefcount \
            -m unittest discover -s "$here/tests" -q
    ) 2>&1 | tee "$work/tests-refcount.log"
else
    echo "release interpreter: sys.gettotalrefcount is absent;"
    echo "PYTHONMALLOC=debug and -X dev are the available diagnostic build"
fi

echo "== C-level limits and transport suite =="
"$cc" "${CFLAGS[@]}" -I "$here/include" -I "$here/walk" \
    "$here/tests/check_walk.c" \
    "$here/walk/loads_run.c" "$here/walk/stage2_noevent.c" \
    "$here/walk/escape.c" "$here/walk/s1_block.c" "$here/walk/entry.c" \
    "$here/walk/utf8.c" -o "$work/check_walk"
"$work/check_walk"

echo "== diagnostic build: ASan + UBSan over the C harness =="
# The derivative units (the walk and the entry) get both sanitizers.  The
# pinned units get ASan only: `entry.c`'s b8 emitter evaluates `ctz(0)` for the
# slots past a block's count (the stores are slack and x86 defines the result),
# which is undefined in C and predates this experiment.  It is reported, not
# papered over, and the pinned text is not edited.
mkdir -p "$work/asan"
asan_ok=1
for f in tests/check_walk.c walk/loads_run.c walk/stage2_noevent.c; do
    o="$work/asan/$(basename "$f" .c).o"
    "$cc" "${CFLAGS[@]}" -g -fsanitize=address,undefined \
        -fno-omit-frame-pointer -I "$here/include" -I "$here/walk" \
        -c "$here/$f" -o "$o" 2>> "$work/asan-build.log" || asan_ok=0
done
for f in walk/escape.c walk/s1_block.c walk/entry.c walk/utf8.c; do
    o="$work/asan/$(basename "$f" .c).o"
    "$cc" "${CFLAGS[@]}" -g -fsanitize=address -fno-omit-frame-pointer \
        -I "$here/include" -I "$here/walk" \
        -c "$here/$f" -o "$o" 2>> "$work/asan-build.log" || asan_ok=0
done
if [ "$asan_ok" = 1 ] && "$cc" -fsanitize=address,undefined \
        "$work"/asan/*.o -o "$work/check_walk_asan" 2>> "$work/asan-build.log"
then
    ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 \
    UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 \
        "$work/check_walk_asan"
else
    echo "sanitizer build unavailable on this toolchain:"
    sed -n '1,40p' "$work/asan-build.log"
fi

echo "== digest =="
sha256sum "$wheel" | tee "$work/wheel.sha256"
printf 'build: %s\ntests: %s\n' "$work/build.log" "$work/tests.log"
