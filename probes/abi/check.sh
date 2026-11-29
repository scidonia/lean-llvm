#!/usr/bin/env bash
# End-to-end check of the released JSON entry's pin.
#
#   nix develop -c bash probes/abi/check.sh
#
# 1. Build: exit 0, a published pin, and the executable's digest.  The build
#    re-elaborates the proved module under the repository lock and runs its own
#    verifier before publishing; this script records the digest it reports.
# 2. Verify accepts the built artifacts, and the executable answers the three
#    outcome shapes the entry has (ok, invalid, limit) on committed inputs.
# 3. Negative controls: a tampered executable, olean, emitted C, object,
#    module source or link response file is refused, and an object whose
#    emitted C still matches but whose recorded compile command was changed is
#    refused by the re-derivation step.  Each is restored, and the pin verifies
#    again afterwards.
# 4. The `CC` defect is located and tested.  This build's guard refuses
#    `CC=gcc` and names the fix; the underlying failure is reproduced by asking
#    Lake itself to relink the executable with `CC=gcc`, which fails on the
#    Lean runtime symbols, and the same link with the shell's `CC=leanc`
#    reproduces the pinned executable byte for byte.
# 5. Determinism: a second build publishes the identical pin.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
build=${BUILD_DIR:-"$here/build"}
exe=$repo/.lake/build/bin/leanllvm-public-pin
pin=$build/pin.env

fail() {
  echo "check: $*" >&2
  exit 1
}

pin_field() {
  sed -n "s/^$1=//p" "$pin"
}

echo "== build"
mkdir -p "$build"
if ! bash "$here/build.sh" >"$build/build.log" 2>&1; then
  tail -40 "$build/build.log" >&2
  fail "the pinned build failed"
fi
[ -s "$pin" ] || fail "the build published no pin"
pin_before=$(sha256sum "$pin" | cut -d' ' -f1)
exe_sha=$(pin_field executable_sha256)
[ -n "$exe_sha" ] || fail "the pin names no executable digest"
echo "abi: build exit 0; executable sha256=$exe_sha ($(pin_field executable_bytes) bytes)"

echo "== verify accepts the built artifacts"
bash "$here/verify.sh" >/dev/null

echo "== the executable answers every outcome shape"
outcome() { # input expected
  local got
  got=$("$exe" "$1") || fail "the executable failed on $1"
  case "$got" in
    *"$2"*) ;;
    *) fail "expected '$2' from $(basename "$1"), got: $got" ;;
  esac
  echo "abi: $(basename "$1"): $got"
}
outcome "$here/inputs/dense.json" "result=ok"
outcome "$here/inputs/invalid.json" "result=invalid"
outcome "$here/inputs/deep.json" "result=limit"

echo "== artifact mismatches are refused"
mkdir -p "$build/control"
refuse() { # label
  local label=$1
  local err=$build/control/verify.$label.err
  if bash "$here/verify.sh" >/dev/null 2>"$err"; then
    fail "verify accepted a mismatched $label"
  fi
  echo "abi: refused the $label mismatch: $(tail -1 "$err")"
}
restore() { # source backup
  cp -p "$2" "$1"
  bash "$here/verify.sh" >/dev/null || fail "the pin no longer verifies after restoring $1"
}

control_executable() {
  local bak=$build/control/exe.saved
  cp -p "$exe" "$bak"
  printf 'x' >>"$exe"
  refuse executable
  restore "$exe" "$bak"
}
control_module_olean() {
  local path olean
  olean=$(pin_field module_olean)
  path=$build/control/module.olean.saved
  cp -p "$olean" "$path"
  printf 'x' >>"$olean"
  refuse module_olean
  restore "$olean" "$path"
}
control_module_c() {
  local c path
  c=$(pin_field module_c)
  path=$build/control/module.c.saved
  cp -p "$c" "$path"
  printf '\n' >>"$c"
  refuse module_c
  restore "$c" "$path"
}
control_region_object() {
  local object path
  object=$(pin_field region_object)
  path=$build/control/region.object.saved
  cp -p "$object" "$path"
  printf 'x' >>"$object"
  refuse region_object
  restore "$object" "$path"
}
control_module_source() {
  local source path
  source=$(pin_field module_source)
  path=$build/control/module.source.saved
  cp -p "$source" "$path"
  printf '\n-- pin control\n' >>"$source"
  refuse module_source
  restore "$source" "$path"
}
control_link_rsp() {
  local rsp path
  rsp=$(pin_field link_rsp)
  path=$build/control/link.rsp.saved
  cp -p "$rsp" "$path"
  sed -i '1d' "$rsp"
  refuse link_rsp
  restore "$rsp" "$path"
}
# The C file and the object are unchanged, so every digest still matches; only
# the compile command Lake recorded for the object is pointed at a different
# translation unit.  The re-derivation step is what has to catch this.
control_object_rederive() {
  local trace object c tampered path
  object=$(pin_field region_object)
  trace=$object.trace
  c=$(pin_field region_c)
  [ -f "$trace" ] || fail "no compile trace at $trace"
  tampered=$build/control/tampered.c
  { cat "$c"; printf '\nstatic int abi_pin_control = 1;\n'; } >"$tampered"
  path=$build/control/region.trace.saved
  cp -p "$trace" "$path"
  sed -i "s|$c|$tampered|" "$trace"
  refuse region_object_rederive
  restore "$trace" "$path"
}

control_executable
control_module_olean
control_module_c
control_region_object
control_module_source
control_link_rsp
control_object_rederive

echo "== the dev shell names leanc as CC, and the pin records it"
[ "${CC:-}" = leanc ] || fail "the dev shell exports CC=${CC:-unset}, not leanc"
grep -qx 'object_compiler=leanc' "$pin" || fail "the pin does not record leanc as the object compiler"
grep -qx 'link_driver=leanc' "$pin" || fail "the pin does not record leanc as the link driver"
echo "abi: the shell's CC=leanc is what Lake compiled and linked with"

echo "== the CC defect is located and tested"
# The guard refuses a compiler that cannot link the program, before Lake runs,
# and leaves the published pin untouched.
case_guard_status=0
CC=gcc bash "$here/build.sh" >"$build/control/cc_guard.stdout" 2>"$build/control/cc_guard.stderr" ||
  case_guard_status=$?
[ "$case_guard_status" -ne 0 ] || fail "the build accepted CC=gcc"
grep -q 'export CC=leanc' "$build/control/cc_guard.stderr" ||
  fail "the build's CC refusal does not name the fix"
[ "$(sha256sum "$pin" | cut -d' ' -f1)" = "$pin_before" ] ||
  fail "the refused CC=gcc build changed the published pin"
echo "abi: the build refused CC=gcc and named export CC=leanc"

# A link by gcc is a different artifact even when the bytes coincide: the link
# trace names the driver, and the pin records it.  The executable and its
# response file are removed so Lake relinks under the requested compiler.
exe_trace=$exe.trace
rm -f "$exe" "$exe.rsp" "$exe_trace"
cc_raw_status=0
(cd "$repo" && CC=gcc lake build leanllvm-public-pin) \
  >"$build/control/cc_raw.stdout" 2>"$build/control/cc_raw.stderr" || cc_raw_status=$?
if [ "$cc_raw_status" -eq 0 ]; then
  gcc_driver=$(sed -n 's/.*"\.> \([^ ]*\) .*/\1/p' "$exe_trace" | head -1)
  [ "$(basename "$gcc_driver")" = gcc ] ||
    fail "Lake linked with $gcc_driver, not gcc, in the CC=gcc control"
  if bash "$here/verify.sh" >/dev/null 2>"$build/control/cc_verify.err"; then
    fail "verify accepted an executable the gcc driver linked"
  fi
  grep -q 'link_driver\|link command' "$build/control/cc_verify.err" ||
    fail "the gcc-linked refusal does not name the link driver: $(tail -1 "$build/control/cc_verify.err")"
  echo "abi: a gcc-linked executable is refused by link_driver"
else
  # On an image where the gcc driver cannot link this object set at all, the
  # failure is the defect itself; the rebuild below is the positive control.
  grep -q 'undefined reference' "$build/control/cc_raw.stderr" ||
    fail "the CC=gcc link failed without an undefined-reference diagnostic"
  echo "abi: CC=gcc could not link the executable (undefined references recorded)"
fi

# The shell's CC=leanc relinks the same object set to the pinned executable.
# The executable and its trace are removed so Lake relinks, rather than
# replaying the gcc link it already has.
rm -f "$exe" "$exe_trace"
(cd "$repo" && lake build leanllvm-public-pin) >/dev/null 2>&1 ||
  fail "the relink with the shell's CC failed"
[ "$(sha256sum "$exe" | cut -d' ' -f1)" = "$exe_sha" ] ||
  fail "the relink under CC=leanc did not reproduce the pinned executable"
bash "$here/verify.sh" >/dev/null || fail "the pin does not verify after the CC control"
echo "abi: CC=leanc relinks to the pinned bytes"

echo "== a second build publishes the identical pin"
bash "$here/build.sh" >"$build/build2.log" 2>&1 || {
  tail -40 "$build/build2.log" >&2
  fail "the second build failed"
}
[ "$(sha256sum "$pin" | cut -d' ' -f1)" = "$pin_before" ] ||
  fail "the second build published a different pin"
[ "$(pin_field executable_sha256)" = "$exe_sha" ] ||
  fail "the second build produced a different executable"
echo "abi: reproducible pin sha256=$pin_before"

echo "abi probe: ok"
