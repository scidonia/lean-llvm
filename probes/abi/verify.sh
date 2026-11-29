#!/usr/bin/env bash
# Verify a pin produced by `build.sh`, or any argument naming one.
#
#   bash probes/abi/verify.sh [pin.env]
#
# Every check compares a recorded value with a file or a tool output read now,
# never with another field of the pin:
#
#   * each named source, olean, emitted C, object and executable is present and
#     hashes to its recorded digest;
#   * the three pinned objects re-derive from their pinned emitted C under the
#     compile command Lake recorded for them, and the bytes match;
#   * the executable relinks from its recorded response file, and the bytes
#     match -- so the executable is a function of exactly the objects the pin
#     names, plus the toolchain's libraries;
#   * the link-input set (every object, with its digest) is unchanged;
#   * the caller's emitted C still calls the recorded `parseBytes` symbol;
#   * the target triple, data layout, compiler flags, ELF class/machine and
#     ELF notes are the current tools' and the executable's;
#   * the module still states both release theorems under the approved axioms,
#     and its check output is unchanged;
#   * the toolchain revision and the program's output are unchanged.
#
# A failure names the first field or artifact that disagreed.  The pin is not
# executed or sourced: it is parsed as ordered data.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
build=${BUILD_DIR:-"$here/build"}
pin_path=${1:-"$build/pin.env"}
# shellcheck source=probes/abi/lib.sh
. "$here/lib.sh"

bad() { echo "verify: $*" >&2; exit 1; }

[ -f "$pin_path" ] || bad "no pin at $pin_path"
abi_require_cc || exit 1
abi_read_pin "$pin_path" ||
  bad "$pin_path is not a leanllvm-abi-pin-v1 record: wrong field set, order or shape"

check_file() { # path-field sha-field
  local path=${ABI_PIN[$1]:-} sha=${ABI_PIN[$2]:-}
  [ -n "$path" ] || bad "field $1 is empty"
  [ -f "$path" ] || bad "$1 names a missing file: $path"
  [ "$(abi_sha "$path")" = "$sha" ] || bad "$1 does not hash to $2: $path"
}

[ "${ABI_PIN[schema]}" = leanllvm-abi-pin-v1 ] || bad "schema ${ABI_PIN[schema]}"
[ "${ABI_PIN[kind]}" = proof-bound ] || bad "kind ${ABI_PIN[kind]}"

check_file module_source module_source_sha256
check_file module_olean module_olean_sha256
check_file module_c module_c_sha256
check_file module_object module_object_sha256
check_file region_source region_source_sha256
check_file region_olean region_olean_sha256
check_file region_c region_c_sha256
check_file region_object region_object_sha256
check_file caller_source caller_source_sha256
check_file caller_c caller_c_sha256
check_file caller_object caller_object_sha256
check_file executable executable_sha256
check_file link_rsp link_rsp_sha256
check_file program_input program_input_sha256

exe=${ABI_PIN[executable]}
[ "$(stat -c %s "$exe")" = "${ABI_PIN[executable_bytes]}" ] ||
  bad "executable size differs from executable_bytes"

# The target and ABI facts, recomputed.
[ "$(clang -print-target-triple)" = "${ABI_PIN[target_triple]}" ] ||
  bad "clang's target triple differs from target_triple"
layout=$(printf '' | clang -O0 -S -emit-llvm -x c - -o - |
  sed -n 's/^target datalayout = "\(.*\)"$/\1/p')
[ "$layout" = "${ABI_PIN[data_layout]}" ] || bad "data layout differs from data_layout"
[ "$(leanc --print-cflags)" = "${ABI_PIN[cflags]}" ] ||
  bad "leanc's compile flags differ from cflags"
[ "${ABI_PIN[target_features]}" = none ] ||
  bad "target_features is ${ABI_PIN[target_features]}, not none"

class=$(readelf -h "$exe" | sed -n 's/^[[:space:]]*Class:[[:space:]]*\(.*\)$/\1/p')
machine=$(readelf -h "$exe" | sed -n 's/^[[:space:]]*Machine:[[:space:]]*\(.*\)$/\1/p')
[ "$class" = "${ABI_PIN[elf_class]}" ] || bad "ELF class $class differs from elf_class"
[ "$machine" = "${ABI_PIN[elf_machine]}" ] || bad "ELF machine $machine differs from elf_machine"
[ "$(readelf -n "$exe" | sha256sum | cut -d' ' -f1)" = "${ABI_PIN[elf_notes_sha256]}" ] ||
  bad "ELF notes differ from elf_notes_sha256"
case "${ABI_PIN[target_triple]}" in
  x86_64-*) [ "$machine" = "Advanced Micro Devices X86-64" ] ||
    bad "the pinned triple is x86_64 but the executable's machine is $machine" ;;
  aarch64-*) [ "$machine" = "AArch64" ] ||
    bad "the pinned triple is aarch64 but the executable's machine is $machine" ;;
esac

# The compiler provenance Lake recorded for the pinned artifacts.
[ "$(abi_command_driver "${ABI_PIN[module_object]}.trace")" = "${ABI_PIN[object_compiler]}" ] ||
  bad "the module object's compile driver differs from object_compiler"
[ "$(abi_command_driver "${ABI_PIN[region_object]}.trace")" = "${ABI_PIN[object_compiler]}" ] ||
  bad "the region object's compile driver differs from object_compiler"
[ "$(abi_command_driver "${ABI_PIN[caller_object]}.trace")" = "${ABI_PIN[object_compiler]}" ] ||
  bad "the caller object's compile driver differs from object_compiler"
[ "$(abi_command_driver "${ABI_PIN[executable]}.trace")" = "${ABI_PIN[link_driver]}" ] ||
  bad "the executable's link driver differs from link_driver"
[ "$(abi_trace_command "${ABI_PIN[executable]}.trace")" = "${ABI_PIN[link_command]}" ] ||
  bad "the executable's link command differs from link_command"
case "$(basename "${ABI_PIN[object_compiler]}")" in
  leanc) ;;
  *) bad "object_compiler is not leanc" ;;
esac
case "$(basename "${ABI_PIN[link_driver]}")" in
  leanc) ;;
  *) bad "link_driver is not leanc" ;;
esac

# The caller's call site and the symbol it names.
decl=$(abi_decl_line "${ABI_PIN[caller_c]}") || bad "the caller's emitted C has no parseBytes declaration"
[ "$decl" = "${ABI_PIN[abi_declaration]}" ] ||
  bad "the caller's declaration differs from abi_declaration"
call=$(abi_call_line "${ABI_PIN[caller_c]}") || bad "the caller's emitted C has no parseBytes call"
[ "$call" = "${ABI_PIN[abi_call]}" ] || bad "the caller's call site differs from abi_call"
[ "$(abi_call_symbol "${ABI_PIN[caller_c]}")" = "${ABI_PIN[abi_parse_symbol]}" ] ||
  bad "the called symbol differs from abi_parse_symbol"
nm --defined-only "${ABI_PIN[region_object]}" |
  grep -q "[[:space:]][tT] ${ABI_PIN[abi_parse_symbol]}\$" ||
  bad "the region object does not define abi_parse_symbol"

# The link-input set and the link itself.
read -r count digest < <(abi_link_inputs_digest "${ABI_PIN[link_rsp]}") ||
  bad "cannot read the link inputs from ${ABI_PIN[link_rsp]}"
[ "$count" = "${ABI_PIN[link_object_count]}" ] ||
  bad "the link-input object count is $count, not link_object_count"
[ "$digest" = "${ABI_PIN[link_inputs_sha256]}" ] ||
  bad "the link-input digests differ from link_inputs_sha256"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

abi_relink "${ABI_PIN[link_rsp]}" "$work/exe" || bad "the relink failed"
[ "$(abi_sha "$work/exe")" = "${ABI_PIN[executable_sha256]}" ] ||
  bad "the relinked executable differs from the pinned executable"

# Each object re-derives from its pinned emitted C.
rederive() { # label trace c-path object-key sha-key
  local label=$1 trace=$2 c=$3 object=${ABI_PIN[$4]} sha=${ABI_PIN[$5]}
  [ -f "$trace" ] || bad "no compile trace for $label: $trace"
  abi_rederive_object "$trace" "$c" "$object" "$work/$label.o" ||
    bad "the $label object does not re-derive from its emitted C"
  [ "$(abi_sha "$work/$label.o")" = "$sha" ] ||
    bad "the $label object re-derived from its C has a different digest"
}
rederive module "${ABI_PIN[module_object]}.trace" "${ABI_PIN[module_c]}" \
  module_object module_object_sha256
rederive region "${ABI_PIN[region_object]}.trace" "${ABI_PIN[region_c]}" \
  region_object region_object_sha256
rederive caller "${ABI_PIN[caller_object]}.trace" "${ABI_PIN[caller_c]}" \
  caller_object caller_object_sha256

# The proof side, and the tools.
(cd "$repo" && lake env lean probes/abi/PinCheck.lean) >"$work/check.txt" 2>&1 ||
  bad "the theorem check failed"
[ "$(abi_sha "$work/check.txt")" = "${ABI_PIN[theorem_check_sha256]}" ] ||
  bad "the theorem check output differs from theorem_check_sha256"
grep -q "depends on axioms: \[propext, Quot.sound\]" "$work/check.txt" ||
  bad "the theorem's axiom footprint is not [propext, Quot.sound]"
if grep -q 'sorryAx' "$work/check.txt"; then
  bad "the axiom footprint names sorryAx"
fi
[ "$(bash "$repo/probes/install/toolchain-id.sh")" = "${ABI_PIN[toolchain_revision]}" ] ||
  bad "the toolchain revision differs from toolchain_revision"

# The program's observable output.
out=$("$exe" "${ABI_PIN[program_input]}") || bad "the pinned executable failed"
out=$(printf '%s' "$out" | tr '\n' ' ')
[ "$out" = "${ABI_PIN[program_stdout]}" ] ||
  bad "the program's output differs from program_stdout"
[ "$(printf '%s\n' "$out" | sha256sum | cut -d' ' -f1)" = "${ABI_PIN[program_stdout_sha256]}" ] ||
  bad "the program's output digest differs from program_stdout_sha256"

echo "verify: pin ok: $(basename "${ABI_PIN[executable]}") sha256=${ABI_PIN[executable_sha256]}"
