#!/usr/bin/env bash
# One build path for the released JSON entry, pinned end to end.
#
#   nix develop -c bash probes/abi/build.sh
#   -> probes/abi/build/pin.env
#
# The chain this produces and records:
#
#   LeanLLVM/JSON/Public.lean   the proved module (parseBytes_default_sound,
#                               parseBytes_default_complete)
#     -> .olean                 the proof-bearing artifact Lake elaborates
#     -> .c                     Lean's C backend emission for that module
#     -> .c.o.export            the object Lake compiles from that emission
#     -> executable             `leanllvm-public-pin`, linked by Lake from the
#                               whole import cone's objects plus the caller's
#
# Each arrow is a digest, the module source is re-elaborated from current text
# under the repository lock, and the theorem's axiom footprint is checked in
# the same run.  `verify.sh` re-checks every digest, recompiles the three pinned
# objects from their pinned C under the flags Lake recorded, relinks the
# executable from its response file, and re-runs the caller; a changed artifact
# at any point fails before the pin is published.  A build that cannot pass its
# own verification publishes nothing.
#
# What the pin does not claim: the pin is not the theorem.  The theorem is about
# `parseBytes` in the module; the object is Lean's C backend's compilation of
# that module, so the transfer from the proved function to the compiled function
# is the compiler trust row (docs/contract.md rows 8 and 9), and the pin is the
# identity of the artifact that transfer is claimed for.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
build=${BUILD_DIR:-"$here/build"}
# shellcheck source=probes/abi/lib.sh
. "$here/lib.sh"

module=LeanLLVM.JSON.Public
region=LeanLLVM.JSON.Parse
exe_name=leanllvm-public-pin

abi_require_cc || exit 1

# One source-elaboration writer at a time in this repository, as in the
# installation route: this build removes an olean and asks Lake to re-elaborate
# the module, so it takes the same lock directory and holds it through the
# link, the verification and the publication of the pin.
lock_dir="$repo/.lake/install-certificate.lock"
lock_held=0

acquire_lock() {
  mkdir -p "$repo/.lake"
  if ! mkdir "$lock_dir" 2>/dev/null; then
    echo "abi: another source elaboration holds $lock_dir" >&2
    echo "abi: if no such run exists, verify that and remove that directory" >&2
    return 1
  fi
  lock_held=1
}

release_lock() {
  [ "$lock_held" = 1 ] || return 0
  lock_held=0
  if ! rmdir "$lock_dir" 2>/dev/null; then
    echo "abi: could not remove $lock_dir" >&2
    echo "abi: verify that no run owns it and remove that directory" >&2
    return 1
  fi
}

staging=
cleanup() {
  local status=$?
  release_lock || status=1
  [ -n "$staging" ] && rm -rf "$staging"
  exit "$status"
}
trap cleanup EXIT

mkdir -p "$build"
if ! acquire_lock; then
  exit 1
fi
staging=$(mktemp -d "$build/staging.XXXXXX")

# The module paths.  `srcDir = "probes/abi"` puts the caller's emitted C beside
# the library's (`PinMain.c`), not under the probe directory.
ir=$repo/.lake/build/ir
lib=$repo/.lake/build/lib/lean
mod_source=$repo/LeanLLVM/JSON/Public.lean
mod_olean=$lib/LeanLLVM/JSON/Public.olean
mod_c=$ir/LeanLLVM/JSON/Public.c
mod_object=$mod_c.o.export
region_source=$repo/LeanLLVM/JSON/Parse.lean
region_olean=$lib/LeanLLVM/JSON/Parse.olean
region_c=$ir/LeanLLVM/JSON/Parse.c
region_object=$region_c.o.export
caller_source=$here/PinMain.lean
caller_c=$ir/PinMain.c
caller_object=$caller_c.o.export
executable=$repo/.lake/build/bin/$exe_name
link_rsp=$executable.rsp
program_input=$here/inputs/dense.json

[ -f "$mod_source" ] || abi_fail "the proved module is absent: $mod_source"
[ -f "$program_input" ] || abi_fail "no program input at $program_input"

# 1. Re-elaborate the proved module from its current text.  Lake accepts an
#    olean written by another process as current, so removing it is the force:
#    the rebuild is Lake's own module job and the olean is written by this run.
touch "$staging/stamp"
rm -f "$mod_olean"
(cd "$repo" && lake build "$module")
[ -f "$mod_olean" ] || abi_fail "the rebuild wrote no $mod_olean"
if [ ! "$mod_olean" -nt "$staging/stamp" ]; then
  abi_fail "the olean was not rewritten by this run: $mod_olean"
fi

# 2. Build the caller's executable.  This is the link step: Lake emits C for
#    every module in the executable's import cone, compiles each to an object
#    with `$CC`, and links them.  The three objects this pin names, and the
#    executable and the executable's trace (which names its driver), are
#    removed first: Lake accepts an up-to-date trace or object from another
#    process, and this run has to own the provenance it records.
rm -f "$mod_object" "$region_object" "$caller_object" \
  "$executable" "$executable.trace"
(cd "$repo" && lake build "$exe_name")
for f in "$mod_c" "$mod_object" "$region_c" "$region_object" \
         "$caller_c" "$caller_object" "$executable" "$link_rsp"; do
  [ -f "$f" ] || abi_fail "the build did not produce $f"
done

# 3. The proof side: the module states the two theorems under the approved
#    axioms.  A `sorryAx` anywhere in the footprint, or a changed signature,
#    changes this text.
(cd "$repo" && lake env lean probes/abi/PinCheck.lean) >"$staging/check.txt" 2>&1 ||
  abi_fail "the theorem check failed; output in $staging/check.txt"
grep -q "depends on axioms: \[propext, Quot.sound\]" "$staging/check.txt" ||
  abi_fail "the theorem's axiom footprint is not [propext, Quot.sound]"
if [ "$(grep -c "depends on axioms: \[propext, Quot.sound\]" "$staging/check.txt")" -ne 2 ]; then
  abi_fail "the two release theorems do not both report the approved footprint"
fi
if grep -q 'sorryAx' "$staging/check.txt"; then
  abi_fail "the axiom footprint names sorryAx"
fi

# 3b. The compiler the artifacts were built with.  Lake records its literal
#     `$CC` in each object's and the executable's trace; the pin records those
#     drivers, so an artifact compiled or linked by a different compiler is a
#     different artifact even when the bytes coincide.
exe_trace=$executable.trace
[ -f "$exe_trace" ] || abi_fail "the build wrote no link trace: $exe_trace"
object_compiler=$(abi_command_driver "$mod_object.trace") ||
  abi_fail "no compile trace for $mod_object"
[ "$(abi_command_driver "$region_object.trace")" = "$object_compiler" ] ||
  abi_fail "the module and region objects were compiled by different compilers"
[ "$(abi_command_driver "$caller_object.trace")" = "$object_compiler" ] ||
  abi_fail "the caller object was compiled by a different compiler"
link_driver=$(abi_command_driver "$exe_trace") || abi_fail "no link command in $exe_trace"
link_command=$(abi_trace_command "$exe_trace")
case "$(basename "$object_compiler")" in
  leanc) ;;
  *) abi_fail "the objects were compiled by $object_compiler, not leanc" ;;
esac
case "$(basename "$link_driver")" in
  leanc) ;;
  *) abi_fail "the executable was linked by $link_driver, not leanc" ;;
esac
case "$link_command" in
  *"@$link_rsp") ;;
  *) abi_fail "the link command does not use $link_rsp: $link_command" ;;
esac

# 4. The ABI: the caller's emitted C calls the region module's `parseBytes`, and
#    the linked executable carries that module's object.  A call the compiler
#    inlined would leave no symbol to name, so the call site is what is pinned.
abi_call=$(abi_call_line "$caller_c") || abi_fail "no parseBytes call in $caller_c"
[ -n "$abi_call" ] || abi_fail "the caller's emitted C has no parseBytes call"
abi_declaration=$(abi_decl_line "$caller_c") || abi_fail "no parseBytes declaration in $caller_c"
[ -n "$abi_declaration" ] || abi_fail "the caller's emitted C has no parseBytes declaration"
abi_parse_symbol=$(abi_call_symbol "$caller_c")
case "$abi_parse_symbol" in
  l*parseBytes*) ;;
  *) abi_fail "the call names $abi_parse_symbol, not a parseBytes symbol" ;;
esac
nm --defined-only "$region_object" |
  grep -q "[[:space:]][tT] $abi_parse_symbol\$" ||
  abi_fail "the region object does not define $abi_parse_symbol"
grep -qxF "\"$region_object\"" "$link_rsp" ||
  abi_fail "the link response file does not name $region_object"
grep -qxF "\"$mod_object\"" "$link_rsp" ||
  abi_fail "the link response file does not name $mod_object"
grep -qxF "\"$caller_object\"" "$link_rsp" ||
  abi_fail "the link response file does not name $caller_object"

# 5. Target and ABI facts.  The objects' target is clang's, and the flags are
#    `leanc`'s own; a feature flag must be named by `target_features`, so a
#    flag that appears without being recorded fails here.
target_triple=$(clang -print-target-triple) ||
  abi_fail "clang -print-target-triple failed"
data_layout=$(printf '' | clang -O0 -S -emit-llvm -x c - -o - |
  sed -n 's/^target datalayout = "\(.*\)"$/\1/p') || abi_fail "cannot read the data layout"
[ -n "$data_layout" ] || abi_fail "the data layout is empty"
cflags=$(leanc --print-cflags) || abi_fail "leanc --print-cflags failed"
case " $cflags " in
  *" -march="* | *" -mavx"* | *" -msse"* | *" -mfma"* | *" -mtune="*)
    abi_fail "the compiler flags carry a target feature not recorded: $cflags" ;;
esac
target_features=none
elf_class=$(readelf -h "$executable" |
  sed -n 's/^[[:space:]]*Class:[[:space:]]*\(.*\)$/\1/p') ||
  abi_fail "readelf failed on $executable"
elf_machine=$(readelf -h "$executable" |
  sed -n 's/^[[:space:]]*Machine:[[:space:]]*\(.*\)$/\1/p')
[ "$elf_class" = ELF64 ] || abi_fail "the executable is $elf_class, not ELF64"
elf_notes_sha256=$(readelf -n "$executable" | sha256sum | cut -d' ' -f1)

# 6. The link-input set and the program's observable output.
read -r link_object_count link_inputs_sha256 < <(abi_link_inputs_digest "$link_rsp") ||
  abi_fail "cannot read the link inputs from $link_rsp"
program_stdout=$("$executable" "$program_input") ||
  abi_fail "the pinned executable failed on $program_input"
program_stdout=$(printf '%s' "$program_stdout" | tr '\n' ' ')
case "$program_stdout" in
  "input_bytes="*"result=ok"*) ;;
  *) abi_fail "the pinned executable did not parse its own input: $program_stdout" ;;
esac

toolchain_revision=$(bash "$repo/probes/install/toolchain-id.sh") ||
  abi_fail "toolchain-id.sh failed"

# 7. Write the pin, then make the build pass its own verifier before publishing.
{
  printf 'schema=leanllvm-abi-pin-v1\n'
  printf 'kind=proof-bound\n'
  printf '%s\n' 'normalisation=none (Lean C backend emission; no IR text is parsed or rewritten)'
  printf 'module=%s\n' "$module"
  printf 'module_source=%s\n' "$mod_source"
  printf 'module_source_sha256=%s\n' "$(abi_sha "$mod_source")"
  printf 'module_olean=%s\n' "$mod_olean"
  printf 'module_olean_sha256=%s\n' "$(abi_sha "$mod_olean")"
  printf 'module_c=%s\n' "$mod_c"
  printf 'module_c_sha256=%s\n' "$(abi_sha "$mod_c")"
  printf 'module_object=%s\n' "$mod_object"
  printf 'module_object_sha256=%s\n' "$(abi_sha "$mod_object")"
  printf 'module_object_command=%s\n' "$(abi_trace_command "$mod_object.trace")"
  printf 'region_module=%s\n' "$region"
  printf 'region_source=%s\n' "$region_source"
  printf 'region_source_sha256=%s\n' "$(abi_sha "$region_source")"
  printf 'region_olean=%s\n' "$region_olean"
  printf 'region_olean_sha256=%s\n' "$(abi_sha "$region_olean")"
  printf 'region_c=%s\n' "$region_c"
  printf 'region_c_sha256=%s\n' "$(abi_sha "$region_c")"
  printf 'region_object=%s\n' "$region_object"
  printf 'region_object_sha256=%s\n' "$(abi_sha "$region_object")"
  printf 'region_object_command=%s\n' "$(abi_trace_command "$region_object.trace")"
  printf 'theorem=LeanLLVM.JSON.parseBytes_default_sound\n'
  printf 'theorem_complete=LeanLLVM.JSON.parseBytes_default_complete\n'
  printf 'theorem_axioms=propext,Quot.sound\n'
  printf 'theorem_check_sha256=%s\n' "$(abi_sha "$staging/check.txt")"
  printf 'caller_source=%s\n' "$caller_source"
  printf 'caller_source_sha256=%s\n' "$(abi_sha "$caller_source")"
  printf 'caller_c=%s\n' "$caller_c"
  printf 'caller_c_sha256=%s\n' "$(abi_sha "$caller_c")"
  printf 'caller_object=%s\n' "$caller_object"
  printf 'caller_object_sha256=%s\n' "$(abi_sha "$caller_object")"
  printf 'caller_object_command=%s\n' "$(abi_trace_command "$caller_object.trace")"
  printf 'object_compiler=%s\n' "$object_compiler"
  printf 'link_driver=%s\n' "$link_driver"
  printf 'link_command=%s\n' "$link_command"
  printf 'abi_parse_symbol=%s\n' "$abi_parse_symbol"
  printf 'abi_declaration=%s\n' "$abi_declaration"
  printf 'abi_call=%s\n' "$abi_call"
  printf 'target_triple=%s\n' "$target_triple"
  printf 'data_layout=%s\n' "$data_layout"
  printf 'target_features=%s\n' "$target_features"
  printf 'cflags=%s\n' "$cflags"
  printf 'elf_class=%s\n' "$elf_class"
  printf 'elf_machine=%s\n' "$elf_machine"
  printf 'elf_notes_sha256=%s\n' "$elf_notes_sha256"
  printf 'executable=%s\n' "$executable"
  printf 'executable_sha256=%s\n' "$(abi_sha "$executable")"
  printf 'executable_bytes=%s\n' "$(stat -c %s "$executable")"
  printf 'link_rsp=%s\n' "$link_rsp"
  printf 'link_rsp_sha256=%s\n' "$(abi_sha "$link_rsp")"
  printf 'link_inputs_sha256=%s\n' "$link_inputs_sha256"
  printf 'link_object_count=%s\n' "$link_object_count"
  printf 'program_input=%s\n' "$program_input"
  printf 'program_input_sha256=%s\n' "$(abi_sha "$program_input")"
  printf 'program_stdout=%s\n' "$program_stdout"
  printf 'program_stdout_sha256=%s\n' "$(printf '%s\n' "$program_stdout" | sha256sum | cut -d' ' -f1)"
  printf 'toolchain_revision=%s\n' "$toolchain_revision"
} >"$staging/pin.env"

bash "$here/verify.sh" "$staging/pin.env"

# 8. Publish the pin only after it verified.  The objects and executable stay
#    where Lake put them; the manifest names them.
cp "$staging/pin.env" "$build/pin.env.tmp.$$"
mv "$build/pin.env.tmp.$$" "$build/pin.env"

if ! release_lock; then
  exit 1
fi

echo "abi: $build/pin.env"
echo "abi: executable $executable sha256=$(abi_sha "$executable")"
