#!/usr/bin/env bash
# native-tape-ir-wrap.sh -- the compiler `native-tape.sh` calls when
# `probes/bench/native-tape-ir.sh` runs it.  The driver sets these in the
# environment and the recipe itself is unchanged:
#
#   NATIVE_TAPE_IR_MODE       capture | build
#   NATIVE_TAPE_IR_REAL_CC    the compiler under the wrapper (clang)
#   NATIVE_TAPE_IR_LOG        decisions log, one record per line
#   NATIVE_TAPE_IR_IRDIR      capture: directory the `.ll` files are written to
#   NATIVE_TAPE_IR_COMPILE_LOG capture: per-object compile records
#   NATIVE_TAPE_IR_MANIFEST   build: the capture manifest
#
# `native-tape.sh` invokes `$CC` for each translation unit and once for its
# version probe.  A version probe is forwarded unchanged.  A
# `-c <source>.c -o <object>` compile is a decision:
#
#   capture  run the real compiler unchanged (the ordinary object build), then
#            emit optimized IR for the same source with the same flags and
#            macros (`-S -emit-llvm`), and append a compile record;
#   build    never hand the C source to the real compiler.  Look the object up
#            in the capture manifest, check the source hash, the pinned IR hash
#            and the recorded argv, then compile the pinned `.ll` with that
#            argv and the current output path.
#
# The build branch logs every real invocation it makes, so the driver can show
# that no C compile reached the compiler: the only compile class it logs is
# `IR`, and the count of those records is checked against the manifest.
set -uo pipefail
export LC_ALL=C

die() { printf 'SETUP: native-tape-ir-wrap: %s\n' "$*" >&2; exit 2; }

mode=${NATIVE_TAPE_IR_MODE:-}
real=${NATIVE_TAPE_IR_REAL_CC:-}
log=${NATIVE_TAPE_IR_LOG:-}
[ -n "$mode" ] || die "NATIVE_TAPE_IR_MODE is unset"
[ -n "$real" ] || die "NATIVE_TAPE_IR_REAL_CC is unset"
[ -n "$log" ] || die "NATIVE_TAPE_IR_LOG is unset"
[ "$real" = "$0" ] && die "the real compiler is the wrapper itself"

# One deterministic serialization, used for the recorded argv and for the
# build-time comparison.  `%q` escapes tabs and newlines, so one argv is one
# TSV field.
quote_argv() {
  local out="" a
  for a in "$@"; do out+=$(printf '%q ' "$a"); done
  printf '%s' "${out% }"
}

# Split the invocation: is this `-c <source>.c -o <object>`?
has_c=0
src=""
obj=""
i=0
args=("$@")
while [ "$i" -lt "${#args[@]}" ]; do
  a=${args[$i]}
  case "$a" in
    -c) has_c=1 ;;
    -o)
      i=$((i + 1))
      [ "$i" -lt "${#args[@]}" ] || die "-o without a value"
      obj=${args[$i]}
      ;;
    -o*) obj=${a#-o} ;;
    -*) ;;
    *) case "$a" in *.c) [ -n "$src" ] || src=$a ;; esac ;;
  esac
  i=$((i + 1))
done

# Not a compile (the recipe's `--version` probe): forward it.
if [ "$has_c" != 1 ]; then
  printf 'REAL\tpass\t%s\n' "$(quote_argv "$@")" >>"$log"
  exec "$real" "$@"
fi

# Every compile in this lane names a `.c` source.  An input we cannot pin is a
# failure rather than a silent pass-through, so the zero-C assertion is total.
[ -n "$src" ] || die "compile invocation names no .c source: $(quote_argv "$@")"
[ -n "$obj" ] || die "compile of $src has no -o"

if [ "$mode" = capture ]; then
  irdir=${NATIVE_TAPE_IR_IRDIR:-}
  clog=${NATIVE_TAPE_IR_COMPILE_LOG:-}
  [ -n "$irdir" ] || die "capture: NATIVE_TAPE_IR_IRDIR is unset"
  [ -n "$clog" ] || die "capture: NATIVE_TAPE_IR_COMPILE_LOG is unset"

  # The scored object build, untouched.
  "$real" "$@"
  rc=$?
  printf 'REAL\tobject\t%s\n' "$(quote_argv "$@")" >>"$log"
  [ "$rc" -eq 0 ] || exit "$rc"

  # The same source, same flags and macros, emitted as optimized IR: drop `-c`
  # and the object output, add `-S -emit-llvm` and the IR output.
  objbase=$(basename "$obj")
  ir=$irdir/${objbase%.o}.ll
  irargs=()
  skip=0
  for a in "$@"; do
    if [ "$skip" = 1 ]; then skip=0; continue; fi
    case "$a" in
      -c) continue ;;
      -o) skip=1; continue ;;
    esac
    irargs+=("$a")
  done
  irargs+=(-S -emit-llvm -o "$ir")
  "$real" "${irargs[@]}"
  rc=$?
  printf 'REAL\tir\t%s\n' "$(quote_argv "${irargs[@]}")" >>"$log"
  [ "$rc" -eq 0 ] || die "IR emission failed for $src"

  srcsha=$(sha256sum "$src" | cut -d' ' -f1)
  irsha=$(sha256sum "$ir" | cut -d' ' -f1)
  objsha=$(sha256sum "$obj" | cut -d' ' -f1)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$objbase" "$src" "$srcsha" "$obj" "$objsha" "$ir" "$irsha" \
    "$(quote_argv "$@")" >>"$clog"
  exit 0
fi

if [ "$mode" = build ]; then
  manifest=${NATIVE_TAPE_IR_MANIFEST:-}
  [ -n "$manifest" ] || die "build: NATIVE_TAPE_IR_MANIFEST is unset"
  objbase=$(basename "$obj")

  row=$(awk -F'\t' -v k="$objbase" '!/^#/ && $1 == k { print; exit }' "$manifest")
  [ -n "$row" ] || die "build: no manifest record for $objbase; refusing to compile C"
  IFS=$'\t' read -r r_obj r_src r_srcsha r_argv r_ir r_irsha r_objsha _ _ _ <<<"$row"

  [ "$src" = "$r_src" ] || die "build: $objbase source is $src, manifest names $r_src"
  srcsha=$(sha256sum "$src" | cut -d' ' -f1)
  [ "$srcsha" = "$r_srcsha" ] || die "build: source hash changed for $src"
  [ -f "$r_ir" ] || die "build: pinned IR absent: $r_ir"
  irsha=$(sha256sum "$r_ir" | cut -d' ' -f1)
  [ "$irsha" = "$r_irsha" ] || die "build: pinned IR hash changed: $r_ir"

  now_argv=$(quote_argv "$@")
  if [ "$now_argv" != "$r_argv" ]; then
    die "build: compiler argv drifted for $objbase
  recorded: $r_argv
  now:      $now_argv"
  fi

  # The pinned module with the recorded flags, through the object path the
  # recipe asked for.  `-c` is kept; the source is the only substituted token.
  newargs=()
  for a in "$@"; do
    if [ "$a" = "$src" ]; then newargs+=("$r_ir"); else newargs+=("$a"); fi
  done
  printf 'REAL\tir\t%s\n' "$(quote_argv "${newargs[@]}")" >>"$log"
  "$real" "${newargs[@]}"
  rc=$?
  [ "$rc" -eq 0 ] || die "IR compile failed: $r_ir -> $obj"

  objsha=$(sha256sum "$obj" | cut -d' ' -f1)
  printf 'IR\t%s\t%s\t%s\t%s\t%s\n' \
    "$objbase" "$r_ir" "$r_irsha" "$obj" "$objsha" >>"$log"
  exit 0
fi

die "unknown mode: $mode"
