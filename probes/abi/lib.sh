#!/usr/bin/env bash
# Shared helpers for the released JSON entry's pin.  Sourced by `build.sh` and
# `verify.sh`, so the build and the checker compute every field the same way.

abi_fail() {
  printf 'abi: %s\n' "$*" >&2
  exit 1
}

abi_sha() { sha256sum "$1" | cut -d' ' -f1; }

# Refuse a C compiler that cannot link a Lean executable, and say why.
#
# Lake links a Lean executable with `$CC`, and the link line it writes scans
# `libLeanExport.a` after its only `-lLean` group (the archive is last).  The
# recorded failure on this image is a gcc link of an executable whose closure
# pulls a `libLeanExport.a` member: that member's references to the Lean runtime
# (`lean_initialize`, `runtime_initialize_Lean`, the `l_Lean_*` symbols) stay
# undefined.  The image exports `CC=gcc`; the toolchain's own driver is `leanc`,
# the dev shell's `shellHook` exports it (flake.nix), and this guard covers a
# caller that has overridden it.
abi_require_cc() {
  case "${CC:-}" in
    "") export CC=leanc ;;
    leanc | */leanc) ;;
    *)
      printf '%s\n' \
        "abi: CC=$CC cannot link this project's Lean executables; export CC=leanc." \
        "abi: Lake places -lLeanExport after its only -lLean group.  A gcc link of" \
        "abi: an executable whose closure pulls a libLeanExport.a member leaves" \
        "abi: that member's Lean runtime references undefined; leanc is the" \
        "abi: toolchain's own driver.  See the Toolchain section of AGENTS.md." >&2
      return 1
      ;;
  esac
}

# The command Lake used to compile one emitted C file, read back from Lake's own
# trace for that object.  The trace records the literal argv, so replaying it
# recompiles the pinned C under the flags the pinned object was built with.
abi_trace_command() { # trace-file
  sed -n 's/.*"\.> \(.*\)".*/\1/p' "$1" | head -1
}

# The compiler a recorded command names: its first word.  Lake records the
# literal `$CC` it ran, so this is the driver the artifact was built with, and
# the pin records it rather than assuming it.
abi_command_driver() { # trace-file
  local cmd
  cmd=$(abi_trace_command "$1")
  [ -n "$cmd" ] || return 1
  printf '%s\n' "${cmd%% *}"
}

# Recompile one emitted C file with the command Lake recorded, writing the
# object to a caller-chosen path.  The recorded command names its own `-o`
# argument; only that object path is replaced.
abi_rederive_object() { # trace c-path object-path out
  local cmd
  cmd=$(abi_trace_command "$1")
  [ -n "$cmd" ] || return 1
  case "$cmd" in
    *"$2"*) ;;
    *) return 1 ;;
  esac
  case "$cmd" in
    *" -o $3 "*) ;;
    *) return 1 ;;
  esac
  cmd=${cmd/ -o "$3" / -o "$4" }
  # The trace is a local artifact produced by this build; the command is the
  # compiler invocation it recorded, replayed verbatim.
  bash -c "$cmd" >/dev/null 2>&1 || return 1
  [ -f "$4" ]
}

# The executable's link inputs, as Lake recorded them in its response file: one
# line per quoted object.  Printed canonically as `<sha256>  <path>` so the set
# can be digested and compared, and so a substituted object shows up as a
# different digest rather than as a different order.
abi_link_inputs() { # rsp-file
  local rsp=$1 line path
  while IFS= read -r line; do
    case "$line" in
      \"*.c.o.export\")
        path=${line#\"}
        path=${path%\"}
        printf '%s  %s\n' "$(abi_sha "$path")" "$path"
        ;;
    esac
  done < "$rsp"
}

# `<count> <sha256>` of the link-input set.
abi_link_inputs_digest() { # rsp-file
  local lines
  lines=$(abi_link_inputs "$1") || return 1
  [ -n "$lines" ] || return 1
  printf '%s %s\n' "$(printf '%s\n' "$lines" | wc -l)" \
    "$(printf '%s\n' "$lines" | sha256sum | cut -d' ' -f1)"
}

# Relink the executable from the recorded response file.  Deterministic for a
# fixed input set: `verify.sh` compares the result with the pinned bytes.
abi_relink() { # rsp-file out
  "${CC:-leanc}" -o "$2" @"$1"
}

# The emitted C's call to the public entry, and the declaration it binds to.
# Lean mangles the function to `l`/`lp_` followed by the module path and the
# name, so the identifier is the symbol the call reaches -- the pin names the
# ABI target rather than a reimplementation the caller could have written.  The
# declaration line is the signature (two boxed arguments, boxed result).
abi_decl_line() { # c-file
  grep -m1 -E 'lean_object\* l[A-Za-z0-9_]*parseBytes[A-Za-z0-9_]*\(' "$1" |
    sed -E 's/^[[:space:]]+//; s/[[:space:]]+/ /g'
}

abi_call_line() { # c-file
  grep -m1 -E '= l[A-Za-z0-9_]*parseBytes[A-Za-z0-9_]*\(' "$1" |
    sed -E 's/^[[:space:]]+//; s/[[:space:]]+/ /g'
}

abi_call_symbol() { # c-file
  abi_call_line "$1" |
    sed -E 's/.*(l[A-Za-z0-9_]*parseBytes[A-Za-z0-9_]*)\(.*/\1/'
}

# The pin's fields, in order and once each.  Reading the manifest as data means
# a missing, repeated, reordered or unknown line is refused before any value is
# used, and an `=` inside a recorded stdout line stays part of the value.
abi_pin_keys=(
  schema
  kind
  normalisation
  module
  module_source
  module_source_sha256
  module_olean
  module_olean_sha256
  module_c
  module_c_sha256
  module_object
  module_object_sha256
  module_object_command
  region_module
  region_source
  region_source_sha256
  region_olean
  region_olean_sha256
  region_c
  region_c_sha256
  region_object
  region_object_sha256
  region_object_command
  theorem
  theorem_complete
  theorem_axioms
  theorem_check_sha256
  caller_source
  caller_source_sha256
  caller_c
  caller_c_sha256
  caller_object
  caller_object_sha256
  caller_object_command
  object_compiler
  link_driver
  link_command
  abi_parse_symbol
  abi_declaration
  abi_call
  target_triple
  data_layout
  target_features
  cflags
  elf_class
  elf_machine
  elf_notes_sha256
  executable
  executable_sha256
  executable_bytes
  link_rsp
  link_rsp_sha256
  link_inputs_sha256
  link_object_count
  program_input
  program_input_sha256
  program_stdout
  program_stdout_sha256
  toolchain_revision
)

declare -gA ABI_PIN=()

abi_read_pin() { # file
  local line key value i=0
  ABI_PIN=()
  [ -f "$1" ] || return 1
  if LC_ALL=C grep -q $'\r' -- "$1" 2>/dev/null; then
    return 1
  fi
  while IFS= read -r line; do
    case "$line" in
      *=*) ;;
      *) return 1 ;;
    esac
    key=${line%%=*}
    value=${line#*=}
    [ -n "$value" ] || return 1
    [ "$i" -lt "${#abi_pin_keys[@]}" ] || return 1
    [ "$key" = "${abi_pin_keys[i]}" ] || return 1
    ABI_PIN[$key]=$value
    i=$((i + 1))
  done < "$1"
  [ "$i" -eq "${#abi_pin_keys[@]}" ]
}
