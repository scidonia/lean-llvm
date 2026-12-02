#!/usr/bin/env bash
# Install the stage-1 classification mask unit as the direct IR the backend
# consumes, and link it into the validated entry.
#
#   nix develop -c bash probes/install/direct-ir/build.sh --check-selection
#   nix develop -c bash probes/install/direct-ir/build.sh --elaborate-only
#   nix develop -c bash probes/install/direct-ir/build.sh --both
#   nix develop -c bash probes/install/direct-ir/build.sh --object-only \
#       [--ir-module <module.ll>] [--object-out <object.o>]
#
# `s1_masks.direct.ll` is the proof fixture completed with the scaffolding its
# comment records and `align 1` restored on the two `<4 x i64>` loads.  One
# path is both `include_str`-ed by `JsonS1MasksDirectIR.lean` and compiled by
# clang; `selection.env` pins its sha256, digest and length, and this script
# refuses a mismatch before anything is built.
#
# --check-selection   verify selection.env against the committed bytes and the
#                     toolchain, and check the scaffolding lines occur once.
# --elaborate-only    the above, then force re-elaboration of
#                     LeanLLVM.JSON.Refinement.JsonS1MasksIR, elaborate
#                     JsonS1MasksDirectIR.lean (every #guard runs), and re-check
#                     the module's bytes and digest.
# --both              the above, then build the C archive with
#                     `probes/bench/native-tape.sh --lib-only`, compile the
#                     module, derive the IR archive from the C archive by
#                     replacing its `s1_block.o` member, link each arm twice
#                     into a fixed .lake state, assert provenance, run the
#                     changed-instruction control and the unaligned-call
#                     control, and write manifest.env and record.txt.
# --object-only       compile the selected module (or --ir-module) to
#                     $OUT/object-only/<basename>.o and stop.
#
# --ir-module <path> overrides the module compiled for the IR object and the IR
# archive; the Lean side always reads the committed module.  --ir-object <path>
# overrides the archive member inserted in place of s1_masks.direct.o.
#
# Output goes to ${OUT:-${TMPDIR:-/var/tmp}/p10-direct-ir}; OUT inside the
# repository is refused unless it is under one of these two directories.
# Nothing under OUT is committed; record.txt is this script's durable record.
set -uo pipefail
export LC_ALL=C
ulimit -c 0 2>/dev/null || true

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=${OUT:-/tmp/p10-direct-ir}

say() { printf 'build: %s\n' "$*"; }
die() { printf 'build: %s\n' "$*" >&2; exit 2; }
fail() { printf 'build: FAIL: %s\n' "$*" >&2; exit 1; }

do_check=0
do_elaborate=0
do_link=0
do_object=0
ir_module_opt=
ir_object_opt=
object_out_opt=
usage() {
  sed -n '2,45p' "$0" >&2
  exit 2
}
while [ $# -gt 0 ]; do
  case "$1" in
    --check-selection) do_check=1 ;;
    --elaborate-only) do_check=1; do_elaborate=1 ;;
    --both) do_check=1; do_elaborate=1; do_link=1 ;;
    --object-only) do_check=1; do_object=1 ;;
    --ir-module) [ $# -ge 2 ] || usage; ir_module_opt=$2; shift ;;
    --ir-object) [ $# -ge 2 ] || usage; ir_object_opt=$2; shift ;;
    --object-out) [ $# -ge 2 ] || usage; object_out_opt=$2; shift ;;
    -h|--help) usage ;;
    *) die "unknown argument: $1" ;;
  esac
  shift
done
[ "$do_check" = 1 ] || usage

# --- selection record ------------------------------------------------------

sel_file=$here/selection.env
[ -f "$sel_file" ] || die "absent: $sel_file"
sel() { sed -n "s/^$1=//p" "$sel_file" | head -1; }
schema=$(sel schema)
[ "$schema" = leanllvm-direct-ir-v1 ] || die "selection.env: schema is '$schema'"

fixture_rel=$(sel fixture)
module_rel=$(sel module)
abi_rel=$(sel abi_header)
csrc_rel=$(sel c_source)
symbol=$(sel symbol)
[ -n "$fixture_rel" ] && [ -n "$module_rel" ] && [ -n "$abi_rel" ] && \
  [ -n "$csrc_rel" ] && [ -n "$symbol" ] || die "selection.env: an empty field"

fixture_abs=$repo/$fixture_rel
module_abs=$repo/$module_rel
abi_abs=$repo/$abi_rel
csrc_abs=$repo/$csrc_rel

# OUT must not scatter run state into the repository outside the owned paths.
out_real=$(realpath -m "$out") || die "cannot resolve OUT: $out"
case "$out_real" in
  "$repo"/*)
    case "$out_real" in
      "$repo/probes/install/direct-ir"/*|"$repo/probes/bench/direct-ir"/*) ;;
      *) die "OUT inside the repository must be under these directories: $out" ;;
    esac ;;
esac
out=$out_real

[ -f "$fixture_abs" ] || die "absent fixture: $fixture_rel"
[ -f "$module_abs" ] || die "absent module: $module_rel"
[ -f "$abi_abs" ] || die "absent ABI header: $abi_rel"
[ -f "$csrc_abs" ] || die "absent source: $csrc_rel"

ir_compile=(clang -O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 \
            -falign-functions=64 -Wno-unused-command-line-argument -c)
[ "${ir_compile[*]}" = "$(sel ir_compile)" ] || \
  fail "selection.env: ir_compile does not match the recorded line: ${ir_compile[*]}"

have_tool() { command -v "$1" >/dev/null 2>&1 || fail "no $1 on PATH; run under nix develop"; }
for t in clang leanc lean lake nm ar ranlib objdump objcopy taskset sha256sum cmp; do have_tool "$t"; done

sha() { sha256sum "$1" | cut -d' ' -f1; }
size() { stat -c %s "$1"; }

check_versions() {
  local lv cv gv
  lv=$(lean --version 2>/dev/null | sed -n 's/.*version \([0-9][0-9.]*\).*/\1/p' | head -1)
  cv=$(clang --version 2>/dev/null | sed -n 's/^clang version \([0-9][0-9.]*\).*/\1/p' | head -1)
  gv=$(leanc --version 2>/dev/null | grep -oE '[0-9]+\.[0-9]+\.[0-9]+' | head -1)
  [ "$lv" = "$(sel lean_version)" ] || fail "Lean version $lv, selection records $(sel lean_version)"
  [ "$cv" = "$(sel clang_version)" ] || fail "clang version $cv, selection records $(sel clang_version)"
  [ "$gv" = "$(sel leanc_version)" ] || fail "leanc compiler version $gv, selection records $(sel leanc_version)"
  lean_version=$lv; clang_version=$cv; leanc_version=$gv
}

digest_line() {
  local line rc
  line=$( cd "$repo" && lake env lean --run "$here/digest.lean" 2>&1 )
  rc=$?
  if [ "$rc" != 0 ]; then
    printf '%s\n' "$line" >&2
    return 1
  fi
  printf '%s\n' "$line" | tail -1
}

check_digest() { # label
  local label=$1 line dh dc db
  line=$(digest_line) || fail "$label: digest.lean did not run"
  read -r dh dc db _ <<<"$line" || true
  [ -n "$dh" ] && [ -n "$dc" ] && [ -n "$db" ] || fail "$label: unexpected digest output: $line"
  [ "$dh" = "$(sel module_digest_lean)" ] || fail "$label: digest $dh, selection records $(sel module_digest_lean)"
  [ "$dc" = "$(sel module_length_chars)" ] || fail "$label: character count $dc, selection records $(sel module_length_chars)"
  [ "$db" = "$(sel module_length_bytes)" ] || fail "$label: byte length $db, selection records $(sel module_length_bytes)"
  digest_hash=$dh; digest_chars=$dc; digest_bytes=$db
}

once_line() { # file line description
  local n
  n=$(grep -Fxc -- "$2" "$1")
  [ "$n" = 1 ] || fail "$3: line occurs $n times (want 1): $2"
}
once_line_start() { # file prefix description
  local n
  n=$(awk -v p="$2" 'index($0, p) == 1 { n++ } END { print n + 0 }' "$1")
  [ "$n" = 1 ] || fail "$3: prefix occurs on $n lines (want 1): $2"
}

check_scaffolding() {
  once_line "$module_abs" 'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"' "target datalayout"
  once_line "$module_abs" 'target triple = "x86_64-unknown-linux-gnu"' "target triple"
  once_line "$module_abs" 'define void @leanllvm_json_s1_masks(ptr %p, ptr %c, ptr %o) local_unnamed_addr #0 align 64 {' "define header"
  once_line "$module_abs" '  %0 = load <4 x i64>, ptr %p, align 1' "low load align 1"
  once_line "$module_abs" '  %1 = load <4 x i64>, ptr %add.ptr, align 1' "high load align 1"
  once_line "$module_abs" 'declare <32 x i8> @llvm.x86.avx2.pshuf.b(<32 x i8>, <32 x i8>) #1' "pshuf.b declare"
  once_line "$module_abs" 'declare <2 x i64> @llvm.x86.pclmulqdq(<2 x i64>, <2 x i64>, i8 immarg) #1' "pclmulqdq declare"
  once_line_start "$module_abs" 'attributes #0 = { ' "attributes #0"
  once_line_start "$module_abs" 'attributes #1 = { ' "attributes #1"
  # The fixture's comment header, byte for byte, before the added target lines.
  sed -n '1,/^define /{/^define /d;p}' "$fixture_abs" > "$out/fixture-header.txt"
  sed -n '1,/^target datalayout = /{/^target datalayout = /d;p}' "$module_abs" > "$out/module-header.txt"
  cmp -s "$out/fixture-header.txt" "$out/module-header.txt" || \
    fail "the module's comment header differs from the fixture's"
  rm -f "$out/fixture-header.txt" "$out/module-header.txt"
}

mkdir -p "$out"
check_versions
[ "$(sha "$fixture_abs")" = "$(sel fixture_sha256)" ] || \
  fail "fixture sha256 $(sha "$fixture_abs"), selection records $(sel fixture_sha256)"
[ "$(sha "$module_abs")" = "$(sel module_sha256)" ] || \
  fail "module sha256 $(sha "$module_abs"), selection records $(sel module_sha256)"
check_scaffolding
check_digest "selection"
say "selection: fixture=$(sel fixture_sha256 | cut -c1-16) module=$(sha "$module_abs" | cut -c1-16) digest=$digest_hash bytes=$digest_bytes chars=$digest_chars"
[ "$do_elaborate" = 1 ] || [ "$do_object" = 1 ] || { say "selection OK"; exit 0; }

selected_module=$module_abs
if [ -n "$ir_module_opt" ]; then
  selected_module=$(realpath -m "$ir_module_opt")
  [ -f "$selected_module" ] || die "absent --ir-module: $ir_module_opt"
fi

compile_object() { # module out log
  local mod=$1 obj=$2 log=$3
  mkdir -p "$(dirname "$obj")"
  ( cd "$repo" && "${ir_compile[@]}" "$mod" -o "$obj" ) >"$log" 2>&1 || {
    tail -20 "$log" >&2
    fail "clang did not compile $mod"
  }
}

if [ "$do_object" = 1 ]; then
  [ "$do_link" = 0 ] || die "--object-only and --both are exclusive"
  if [ -n "$object_out_opt" ]; then
    object_out=$(realpath -m "$object_out_opt")
  else
    object_out=$out/object-only/$(basename "$selected_module")
  fi
  compile_object "$selected_module" "$object_out" "$out/object-only-clang.log"
  [ "$(nm --defined-only -P "$object_out" | awk -v s="$symbol" '$1==s && $2=="T"' | wc -l)" = 1 ] ||
    fail "object does not define $symbol"
  say "object: $object_out sha256=$(sha "$object_out") size=$(size "$object_out")"
  exit 0
fi

# --- lock and .lake state -------------------------------------------------

lock_dir=$repo/.lake/install-certificate.lock
lock_held=0
archive=$repo/.lake/build/native-tape/libnative_tape.a
exe=$repo/.lake/build/bin/leanllvm-native-tape-check
backup=$out/backup
archive_backed=0
exe_backed=0
state_saved=0

acquire_lock() {
  mkdir -p "$repo/.lake"
  if ! mkdir "$lock_dir" 2>/dev/null; then
    say "another source elaboration holds $lock_dir" >&2
    say "if no such run exists, verify that and remove that directory" >&2
    return 1
  fi
  lock_held=1
}
release_lock() {
  [ "$lock_held" = 1 ] || return 0
  lock_held=0
  rmdir "$lock_dir" 2>/dev/null || {
    say "could not remove $lock_dir; verify that no run owns it" >&2
    return 1
  }
}
backup_state() {
  state_saved=1
  rm -rf "$backup"
  mkdir -p "$backup"
  if [ -f "$archive" ]; then cp "$archive" "$backup/libnative_tape.a"; archive_backed=1; fi
  if [ -f "$exe" ]; then cp "$exe" "$backup/leanllvm-native-tape-check"; exe_backed=1; fi
}
restore_state() {
  [ "$state_saved" = 1 ] || return 0
  if [ "$archive_backed" = 1 ]; then cp "$backup/libnative_tape.a" "$archive"
  else rm -f "$archive"; fi
  if [ "$exe_backed" = 1 ]; then cp "$backup/leanllvm-native-tape-check" "$exe"
  else rm -f "$exe"; fi
}
cleanup() {
  local status=$?
  restore_state
  release_lock || status=1
  exit "$status"
}
trap cleanup EXIT

acquire_lock || exit 1
backup_state

# --- proof module re-elaboration and the direct-IR module ------------------

force_proof() {
  local log=$out/logs/proof-module.log
  mkdir -p "$out/logs"
  ( cd "$repo" &&
    rm -f .lake/build/lib/lean/LeanLLVM/JSON/Refinement/JsonS1MasksIR.olean &&
    lake build LeanLLVM.JSON.Refinement.JsonS1MasksIR ) >"$log" 2>&1
  local rc=$?
  if [ "$rc" != 0 ]; then
    tail -40 "$log" >&2
    fail "lake build LeanLLVM.JSON.Refinement.JsonS1MasksIR failed ($rc)"
  fi
  say "proof module: olean removed and rebuilt (exit 0)"
}

elaborate_direct() {
  local log=$out/logs/direct-ir-elaboration.log
  mkdir -p "$out/logs"
  ( cd "$repo" && lake env lean -c "$out/JsonS1MasksDirectIR.c" "$here/JsonS1MasksDirectIR.lean" ) >"$log" 2>&1
  local rc=$?
  if [ "$rc" != 0 ]; then
    tail -40 "$log" >&2
    fail "elaboration of JsonS1MasksDirectIR.lean failed ($rc)"
  fi
  [ -s "$out/JsonS1MasksDirectIR.c" ] || fail "elaboration produced no C file"
  say "direct-IR module: elaborated, every #guard passed (exit 0)"
}

if [ "$do_elaborate" = 1 ] || [ "$do_link" = 1 ]; then
  module_sha0=$(sha "$module_abs")
  force_proof
  check_digest "after proof-module rebuild"
  elaborate_direct
  module_sha1=$(sha "$module_abs")
  [ "$module_sha1" = "$module_sha0" ] || fail "the module changed during elaboration"
  check_digest "after direct-IR elaboration"
fi

# --- elaborate-only ends here ---------------------------------------------

if [ "$do_link" = 0 ]; then
  say "selection and elaboration OK"
  exit 0
fi

# --- the two archives -----------------------------------------------------

rm -rf "$out/c" "$out/ir" "$out/rebuild" "$out/control" "$out/cut" "$out/logs"
mkdir -p "$out/c" "$out/ir" "$out/rebuild" "$out/control" "$out/cut" "$out/logs"

say "C arm: env CC=clang bash probes/bench/native-tape.sh --lib-only"
( cd "$repo" && env CC=clang bash probes/bench/native-tape.sh --lib-only ) >"$out/logs/c-archive.log" 2>&1 || {
  tail -30 "$out/logs/c-archive.log" >&2
  fail "the C archive build failed"
}
[ -f "$archive" ] || fail "the C archive build produced no $archive"
cp "$archive" "$out/c/libnative_tape.a"
cp "$repo/.lake/build/native-tape/s1_block.o" "$out/c/s1_block.o"
c_ar_sha=$(sha "$out/c/libnative_tape.a"); c_ar_size=$(size "$out/c/libnative_tape.a")
c_obj_sha=$(sha "$out/c/s1_block.o"); c_obj_size=$(size "$out/c/s1_block.o")
[ "$c_obj_sha" = "$(sel c_object_sha256)" ] || \
  fail "C object sha256 $c_obj_sha, selection records $(sel c_object_sha256)"
[ "$c_obj_size" = "$(sel c_object_size)" ] || \
  fail "C object size $c_obj_size, selection records $(sel c_object_size)"
ar t "$out/c/libnative_tape.a" | grep -qx 's1_block.o' || fail "C archive lacks s1_block.o"
ar t "$out/c/libnative_tape.a" | grep -qx 's1_masks.direct.o' && fail "C archive carries s1_masks.direct.o"
say "C archive: sha256=${c_ar_sha:0:16} size=$c_ar_size object=${c_obj_sha:0:16} size=$c_obj_size"

compile_object "$selected_module" "$out/ir/s1_masks.direct.o" "$out/logs/ir-object.log"
compile_object "$selected_module" "$out/rebuild/s1_masks.direct.o" "$out/logs/ir-object-rebuild.log"
cmp -s "$out/ir/s1_masks.direct.o" "$out/rebuild/s1_masks.direct.o" || fail "the IR object is not reproducible"
ir_obj_sha=$(sha "$out/ir/s1_masks.direct.o"); ir_obj_size=$(size "$out/ir/s1_masks.direct.o")
ir_rebuild_sha=$(sha "$out/rebuild/s1_masks.direct.o")
[ "$(nm --defined-only -P "$out/ir/s1_masks.direct.o" | awk -v s="$symbol" '$1==s && $2=="T"' | wc -l)" = 1 ] ||
  fail "the IR object does not define $symbol"
say "IR object: sha256=${ir_obj_sha:0:16} size=$ir_obj_size reproducible=1"

cp "$out/c/libnative_tape.a" "$out/ir/libnative_tape.a"
ar d "$out/ir/libnative_tape.a" s1_block.o || fail "the IR archive lacks s1_block.o to drop"
if [ -n "$ir_object_opt" ]; then
  member=$(realpath -m "$ir_object_opt")
  [ -f "$member" ] || die "absent --ir-object: $ir_object_opt"
  ar r "$out/ir/libnative_tape.a" "$member" || fail "cannot insert the IR archive member"
else
  member=$out/ir/s1_masks.direct.o
  ar r "$out/ir/libnative_tape.a" "$member" || fail "cannot insert the IR archive member"
fi
ranlib "$out/ir/libnative_tape.a" || fail "ranlib failed on the IR archive"
ir_ar_sha=$(sha "$out/ir/libnative_tape.a"); ir_ar_size=$(size "$out/ir/libnative_tape.a")

# --- provenance helpers ---------------------------------------------------

sym_fields() { nm -nS --defined-only -P "$1" 2>/dev/null | awk -v s="$symbol" '$1==s{print $3, $4; exit}'; }
body_sha() { # file
  local v s
  read -r v s < <(sym_fields "$1")
  [ -n "$v" ] && [ -n "$s" ] || return 1
  objdump -d --start-address=$((16#$v)) --stop-address=$((16#$v + 16#$s)) "$1" |
    sed -n 's/^ *[0-9a-f]*:\t\([0-9a-f][0-9a-f ]*\).*/\1/p' | tr -d ' \n' | sha256sum | cut -d' ' -f1
}
section_sha() { objcopy -O binary --only-section="$2" "$1" /dev/stdout 2>/dev/null | sha256sum | cut -d' ' -f1; }
archive_symbol_defs() { # archive
  nm -A --defined-only "$1" 2>/dev/null | awk -v s="$symbol" '$NF==s && $2=="T"' | wc -l
}

link_arm() { # arm
  local arm=$1 n log
  cp "$out/$arm/libnative_tape.a" "$archive" || fail "cannot stage the $arm archive"
  for n in 1 2; do
    log=$out/logs/link-$arm-$n.log
    rm -f "$exe"
    ( cd "$repo" && lake build leanllvm-native-tape-check ) >"$log" 2>&1 || {
      tail -30 "$log" >&2
      fail "lake build leanllvm-native-tape-check failed for $arm (link $n)"
    }
    [ -x "$exe" ] || fail "lake produced no executable for $arm (link $n)"
    cp "$exe" "$out/$arm/exe.$n"
  done
  cmp -s "$out/$arm/exe.1" "$out/$arm/exe.2" || \
    fail "the $arm executable is not reproducible across two links"
}

link_arm c
link_arm ir
say "exes: C=$(sha "$out/c/exe.1" | cut -c1-16) IR=$(sha "$out/ir/exe.1" | cut -c1-16)"

# --- provenance assertions ------------------------------------------------

[ "$(nm --defined-only -P "$out/ir/s1_masks.direct.o" | awk -v s="$symbol" '$1==s && $2=="T"' | wc -l)" = 1 ] || \
  fail "provenance: the IR object does not define $symbol"
ar t "$out/ir/libnative_tape.a" | grep -qx 's1_masks.direct.o' || \
  fail "provenance: the IR archive does not carry s1_masks.direct.o"
ar t "$out/ir/libnative_tape.a" | grep -qx 's1_block.o' && \
  fail "provenance: the IR archive still carries s1_block.o"
[ "$(ar p "$out/ir/libnative_tape.a" s1_masks.direct.o | sha256sum | cut -d' ' -f1)" = "$ir_obj_sha" ] || \
  fail "provenance: the IR archive member is not the compiled object"
[ "$(ar p "$out/c/libnative_tape.a" s1_block.o | sha256sum | cut -d' ' -f1)" = "$c_obj_sha" ] || \
  fail "provenance: the C archive member is not the C object"
[ "$(nm --defined-only -P "$out/ir/exe.1" | awk -v s="$symbol" '$1==s && $2=="T"' | wc -l)" = 1 ] || \
  fail "provenance: the IR executable does not define $symbol"
[ "$(archive_symbol_defs "$out/ir/libnative_tape.a")" = 1 ] || \
  fail "provenance: the IR archive does not hold exactly one $symbol definition"

read -r c_addr_hex c_size_hex < <(sym_fields "$out/c/exe.1")
read -r ir_addr_hex ir_size_hex < <(sym_fields "$out/ir/exe.1")
[ -n "$ir_addr_hex" ] || fail "provenance: no $symbol in the IR executable"
[ -n "$c_addr_hex" ] || fail "provenance: no $symbol in the C executable"
c_exe_sha=$(sha "$out/c/exe.1"); ir_exe_sha=$(sha "$out/ir/exe.1")
symbol_addresses_equal=0
[ "$c_addr_hex" = "$ir_addr_hex" ] && symbol_addresses_equal=1
exe_arms_identical=0
[ "$c_exe_sha" = "$ir_exe_sha" ] && exe_arms_identical=1

obj_c_body=$(body_sha "$out/c/s1_block.o")
obj_ir_body=$(body_sha "$out/ir/s1_masks.direct.o")
exe_c_body=$(body_sha "$out/c/exe.1")
exe_ir_body=$(body_sha "$out/ir/exe.1")
[ "$obj_c_body" = "$obj_ir_body" ] || fail "provenance: the C and IR object bodies differ"
[ "$exe_c_body" = "$exe_ir_body" ] || fail "provenance: the C and IR executable bodies differ"
# The linker resolves .rela.text, so an object's bytes and the executable's
# bytes for the same symbol differ by construction; only the recorded values
# are compared here.
body_object_equals_exe=0
[ "$obj_ir_body" = "$exe_ir_body" ] && body_object_equals_exe=1
say "symbol bytes: object C=IR=${obj_ir_body:0:16} exe C=IR=${exe_ir_body:0:16}"
text_c_object=$(section_sha "$out/c/s1_block.o" .text)
text_ir_object=$(section_sha "$out/ir/s1_masks.direct.o" .text)
text_c_exe=$(section_sha "$out/c/exe.1" .text)
text_ir_exe=$(section_sha "$out/ir/exe.1" .text)
rodata_c_object=$(section_sha "$out/c/s1_block.o" .rodata.cst32)
rodata_ir_object=$(section_sha "$out/ir/s1_masks.direct.o" .rodata.cst32)
[ "$text_c_object" = "$text_ir_object" ] || fail "provenance: the two objects' .text sections differ"
[ "$text_c_exe" = "$text_ir_exe" ] || fail "provenance: the two executables' .text sections differ"

# --- suite and the changed-instruction control ----------------------------

mkdir -p "$out/gate" "$out/control"
"$out/c/exe.1" --suite >"$out/gate/c-suite.txt" 2>&1; c_suite_rc=$?
"$out/ir/exe.1" --suite >"$out/gate/ir-suite.txt" 2>&1; ir_suite_rc=$?
[ "$c_suite_rc" = 0 ] || fail "the C arm's --suite exited $c_suite_rc"
[ "$ir_suite_rc" = 0 ] || fail "the IR arm's --suite exited $ir_suite_rc"
cmp -s "$out/gate/c-suite.txt" "$out/gate/ir-suite.txt" || \
  fail "the two arms' --suite rows differ"
c_suite_totals=$(grep '^total=' "$out/gate/c-suite.txt" | tail -1)
canonical_ok=1
if [ -z "$ir_module_opt" ] && [ -z "$ir_object_opt" ]; then
  [ "$c_suite_totals" = "total=4 agree=4 diagnostic=0 behaviour=0" ] || \
    fail "the committed module's --suite totals are '$c_suite_totals'"
  say "suite: $c_suite_totals on both arms, rows byte-identical"
else
  canonical_ok=0
  say "suite: $c_suite_totals on the overridden module (recorded, not required to agree)"
fi

sed 's/splat (i8 34)/splat (i8 35)/' "$module_abs" >"$out/control/s1_masks.direct.ll"
[ "$(grep -c 'splat (i8 35)' "$out/control/s1_masks.direct.ll")" = 1 ] || \
  fail "control: the quote comparison was not rewritten exactly once"
compile_object "$out/control/s1_masks.direct.ll" "$out/control/s1_masks.direct.o" "$out/logs/control-object.log"
[ "$(sha "$out/control/s1_masks.direct.o")" != "$ir_obj_sha" ] || fail "control: the rewritten module compiled to the same object"
cp "$out/c/libnative_tape.a" "$out/control/libnative_tape.a"
ar d "$out/control/libnative_tape.a" s1_block.o
ar r "$out/control/libnative_tape.a" "$out/control/s1_masks.direct.o"
ranlib "$out/control/libnative_tape.a"
cp "$out/control/libnative_tape.a" "$archive"
rm -f "$exe"
( cd "$repo" && lake build leanllvm-native-tape-check ) >"$out/logs/link-control.log" 2>&1 || \
  fail "control: the executable did not link"
control_body=$(body_sha "$exe")
quote_control_body_equal=0
[ "$control_body" = "$exe_ir_body" ] && quote_control_body_equal=1
"$exe" --suite >"$out/gate/control-suite.txt" 2>&1; control_rc=$?
control_totals=$(grep '^total=' "$out/gate/control-suite.txt" | tail -1)
[ "$control_rc" != 0 ] || fail "control: a changed quote comparison left --suite green"
grep -q 'total=4 agree=2 diagnostic=0 behaviour=2' "$out/gate/control-suite.txt" || \
  fail "control: unexpected divergence totals '$control_totals'"
say "control: changed quote comparison -> $control_totals (exit $control_rc)"
say "control: the quote change lands in .rodata, so the symbol's .text bytes are unchanged ($quote_control_body_equal)"
text_quote_control_object=$(section_sha "$out/control/s1_masks.direct.o" .text)
rodata_quote_control_object=$(section_sha "$out/control/s1_masks.direct.o" .rodata.cst32)
[ "$rodata_quote_control_object" != "$rodata_ir_object" ] || fail "control: the quote change left .rodata unchanged"

# A second control whose change lands in .text: the escaped-quote parity
# constant is materialised as a 64-bit immediate in the symbol's body.
mkdir -p "$out/control-text"
sed 's/xor i64 %and.i.i, 6148914691236517205/xor i64 %and.i.i, 6148914691236517204/' \
  "$module_abs" >"$out/control-text/s1_masks.direct.ll"
[ "$(grep -c 'xor i64 %and.i.i, 6148914691236517204' "$out/control-text/s1_masks.direct.ll")" = 1 ] || \
  fail "text control: the parity constant was not rewritten exactly once"
compile_object "$out/control-text/s1_masks.direct.ll" "$out/control-text/s1_masks.direct.o" "$out/logs/control-text-object.log"
[ "$(sha "$out/control-text/s1_masks.direct.o")" != "$ir_obj_sha" ] || fail "text control: the rewritten module compiled to the same object"
cp "$out/c/libnative_tape.a" "$out/control-text/libnative_tape.a"
ar d "$out/control-text/libnative_tape.a" s1_block.o
ar r "$out/control-text/libnative_tape.a" "$out/control-text/s1_masks.direct.o"
ranlib "$out/control-text/libnative_tape.a"
cp "$out/control-text/libnative_tape.a" "$archive"
rm -f "$exe"
( cd "$repo" && lake build leanllvm-native-tape-check ) >"$out/logs/link-control-text.log" 2>&1 || \
  fail "text control: the executable did not link"
text_body=$(body_sha "$exe")
[ "$text_body" != "$exe_ir_body" ] || fail "text control: a .text change left the executable body unchanged"
"$exe" --suite >"$out/gate/control-text-suite.txt" 2>&1; text_control_rc=$?
text_control_totals=$(grep '^total=' "$out/gate/control-text-suite.txt" | tail -1)
[ "$text_control_rc" != 0 ] || fail "text control: a changed parity constant left --suite green"
text_behaviour=$(printf '%s\n' "$text_control_totals" | sed -n 's/.*behaviour=\([0-9][0-9]*\).*/\1/p')
[ -n "$text_behaviour" ] && [ "$text_behaviour" -ge 1 ] || \
  fail "text control: unexpected divergence totals '$text_control_totals'"
say "control: changed text constant -> body ${text_body:0:16} (IR ${exe_ir_body:0:16}); $text_control_totals (exit $text_control_rc)"
text_text_control_object=$(section_sha "$out/control-text/s1_masks.direct.o" .text)
text_text_control_exe=$(section_sha "$exe" .text)
[ "$text_text_control_object" != "$text_ir_object" ] || fail "text control: the object's .text section is unchanged"
[ "$text_text_control_exe" != "$text_ir_exe" ] || fail "text control: the executable's .text section is unchanged"

# --- the unaligned call ---------------------------------------------------

sed 's/load <4 x i64>, ptr %p, align 1/load <4 x i64>, ptr %p/; s/load <4 x i64>, ptr %add.ptr, align 1/load <4 x i64>, ptr %add.ptr/' \
  "$module_abs" >"$out/cut/s1_masks.no-align.ll"
[ "$(grep -c ', align 1' "$out/cut/s1_masks.no-align.ll")" = 0 ] || \
  fail "cut: an align 1 token survived"
compile_object "$out/cut/s1_masks.no-align.ll" "$out/cut/s1_masks.no-align.o" "$out/logs/cut-object.log"
: >"$out/cut/empty.json"
clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 "$repo/probes/json/s1_masks_driver.c" \
  "$out/cut/s1_masks.no-align.o" -o "$out/cut/driver-no-align" || fail "cut: the driver did not link"
clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 "$repo/probes/json/s1_masks_driver.c" \
  "$out/ir/s1_masks.direct.o" -o "$out/cut/driver-restored" || fail "restored: the driver did not link"
set +e
"$out/cut/driver-no-align" --corpus "$out/cut/empty.json" >"$out/cut/no-align.out" 2>"$out/cut/no-align.err"
cut_rc=$?
"$out/cut/driver-restored" --corpus "$out/cut/empty.json" >"$out/cut/restored.out" 2>"$out/cut/restored.err"
restored_rc=$?
[ "$cut_rc" -ne 0 ] || fail "the unaligned call did not fault (exit 0)"
restored_rows=$(wc -l <"$out/cut/restored.out")
[ "$restored_rc" = 0 ] || { cat "$out/cut/restored.err" >&2; fail "the restored module's driver exited $restored_rc"; }
[ "$restored_rows" = 8 ] || fail "the restored module's driver printed $restored_rows rows, want 8"
cut_signal=-
if [ "$cut_rc" -ge 128 ]; then
  case $((cut_rc - 128)) in
    11) cut_signal=SIGSEGV ;;
    7) cut_signal=SIGBUS ;;
    *) cut_signal="signal $((cut_rc - 128))" ;;
  esac
fi
say "alignment: cut driver exit $cut_rc ($cut_signal); restored driver exit 0, $restored_rows rows"

# --- the full-emission control -------------------------------------------

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I "$repo/kernel/json")
clang "${kflags[@]}" -S -emit-llvm -fno-discard-value-names "$csrc_abs" -o "$out/control/s1_block.ll" || \
  fail "control: the full emission did not run"
clang "${kflags[@]}" -Wno-unused-command-line-argument -c "$out/control/s1_block.ll" -o "$out/control/s1_block.roundtrip.o" || \
  fail "control: the emitted IR did not compile back"
roundtrip_sha=$(sha "$out/control/s1_block.roundtrip.o")
[ "$roundtrip_sha" = "$c_obj_sha" ] || \
  fail "control: the full emission fed back is $roundtrip_sha, the C object is $c_obj_sha"
say "control: full emission -> C object byte-identical (${c_obj_sha:0:16})"

# --- manifest and record --------------------------------------------------

module_sha2=$(sha "$module_abs")
[ "$module_sha2" = "$(sel module_sha256)" ] || fail "the module changed during linking"

exe_c_1=$(sha "$out/c/exe.1"); exe_c_2=$(sha "$out/c/exe.2")
exe_ir_1=$(sha "$out/ir/exe.1"); exe_ir_2=$(sha "$out/ir/exe.2")
git_head=$(git -C "$repo" rev-parse HEAD)
git_diff_sha=$(git -C "$repo" diff | sha256sum | cut -d' ' -f1)
untracked=$(git -C "$repo" status --porcelain | grep '^??' | sed 's/^?? //' | tr '\n' ',' || true)

{
  printf 'schema=leanllvm-direct-ir-manifest-v1\n'
  printf 'git_head=%s\n' "$git_head"
  printf 'base_revision=%s\n' "$(sel base_revision)"
  printf 'git_diff_sha256=%s\n' "$git_diff_sha"
  printf 'untracked=%s\n' "$untracked"
  printf 'out_dir=%s\n' "$out"
  printf 'fixture=%s\n' "$fixture_rel"
  printf 'fixture_sha256=%s\n' "$(sha "$fixture_abs")"
  printf 'module=%s\n' "$module_rel"
  printf 'module_sha256=%s\n' "$module_sha2"
  printf 'module_digest_lean=%s\n' "$digest_hash"
  printf 'module_length_bytes=%s\n' "$digest_bytes"
  printf 'module_length_chars=%s\n' "$digest_chars"
  printf 'selection=%s\n' "$sel_file"
  printf 'selection_sha256=%s\n' "$(sha "$sel_file")"
  printf 'symbol=%s\n' "$symbol"
  printf 'lean_version=%s\n' "$lean_version"
  printf 'clang_version=%s\n' "$clang_version"
  printf 'leanc_version=%s\n' "$leanc_version"
  printf 'c_compile=%s\n' "$(sel c_compile)"
  printf 'ir_compile=%s\n' "${ir_compile[*]}"
  printf 'ir_module=%s\n' "$selected_module"
  printf 'ir_module_sha256=%s\n' "$(sha "$selected_module")"
  printf 'ir_module_is_committed=%s\n' "$([ "$selected_module" = "$module_abs" ] && echo 1 || echo 0)"
  printf 'ir_object_member=%s\n' "$(basename "$member")"
  printf 'c_object_sha256=%s\n' "$c_obj_sha"
  printf 'c_object_size=%s\n' "$c_obj_size"
  printf 'ir_object_sha256=%s\n' "$ir_obj_sha"
  printf 'ir_object_size=%s\n' "$ir_obj_size"
  printf 'ir_object_rebuild_sha256=%s\n' "$ir_rebuild_sha"
  printf 'c_archive_sha256=%s\n' "$c_ar_sha"
  printf 'c_archive_size=%s\n' "$c_ar_size"
  printf 'ir_archive_sha256=%s\n' "$ir_ar_sha"
  printf 'ir_archive_size=%s\n' "$ir_ar_size"
  printf 'exe_c_1_sha256=%s\n' "$exe_c_1"
  printf 'exe_c_2_sha256=%s\n' "$exe_c_2"
  printf 'exe_ir_1_sha256=%s\n' "$exe_ir_1"
  printf 'symbol_addresses_equal=%s\n' "$symbol_addresses_equal"
  printf 'exe_arms_identical=%s\n' "$exe_arms_identical"
  printf 'exe_ir_2_sha256=%s\n' "$exe_ir_2"
  printf 'symbol_c_address=%s\n' "$((16#$c_addr_hex))"
  printf 'symbol_c_size=%s\n' "$((16#$c_size_hex))"
  printf 'symbol_ir_address=%s\n' "$((16#$ir_addr_hex))"
  printf 'symbol_ir_size=%s\n' "$((16#$ir_size_hex))"
  printf 'body_c_object_sha256=%s\n' "$obj_c_body"
  printf 'body_ir_object_sha256=%s\n' "$obj_ir_body"
  printf 'body_c_exe_sha256=%s\n' "$exe_c_body"
  printf 'body_ir_exe_sha256=%s\n' "$exe_ir_body"
  printf 'body_object_equals_exe=%s\n' "$body_object_equals_exe"
  printf 'body_control_exe_sha256=%s\n' "$control_body"
  printf 'quote_control_body_equals_ir=%s\n' "$quote_control_body_equal"
  printf 'text_control_body_sha256=%s\n' "$text_body"
  printf 'text_control_body_differs_from_ir=1\n'
  printf 'section_text_c_object=%s\n' "$text_c_object"
  printf 'section_text_ir_object=%s\n' "$text_ir_object"
  printf 'section_text_c_exe=%s\n' "$text_c_exe"
  printf 'section_text_ir_exe=%s\n' "$text_ir_exe"
  printf 'section_rodata_cst32_c_object=%s\n' "$rodata_c_object"
  printf 'section_rodata_cst32_ir_object=%s\n' "$rodata_ir_object"
  printf 'section_text_quote_control_object=%s\n' "$text_quote_control_object"
  printf 'section_rodata_cst32_quote_control_object=%s\n' "$rodata_quote_control_object"
  printf 'section_text_text_control_object=%s\n' "$text_text_control_object"
  printf 'section_text_text_control_exe=%s\n' "$text_text_control_exe"
  printf 'text_control_suite=%s\n' "$text_control_totals"
  printf 'text_control_suite_exit=%s\n' "$text_control_rc"
  printf 'suite_c=%s\n' "$c_suite_totals"
  printf 'suite_ir=%s\n' "$(grep '^total=' "$out/gate/ir-suite.txt" | tail -1)"
  printf 'control_suite=%s\n' "$control_totals"
  printf 'control_suite_exit=%s\n' "$control_rc"
  printf 'cut_driver_exit=%s\n' "$cut_rc"
  printf 'cut_driver_signal=%s\n' "$cut_signal"
  printf 'restored_driver_exit=%s\n' "$restored_rc"
  printf 'restored_driver_rows=%s\n' "$restored_rows"
  printf 'emission_roundtrip_sha256=%s\n' "$roundtrip_sha"
  printf 'emission_roundtrip_equals_c_object=1\n'
  printf 'commands=selection;%s;%s;lake build LeanLLVM.JSON.Refinement.JsonS1MasksIR;lake env lean -c JsonS1MasksDirectIR.lean;%s;%s;lake build leanllvm-native-tape-check\n' \
    "$(sel c_compile)" "${ir_compile[*]}" "$(sel ir_compile)" "${ir_compile[*]}"
} >"$out/manifest.env"

if [ "$canonical_ok" = 1 ]; then
  cat >"$here/record.txt" <<RECORD
schema=leanllvm-direct-ir-record-v1
base_revision=$(sel base_revision)
revision_scope=probe paths untracked at this revision; the record is reproducible from the working tree, not from committed history alone
fixture=$fixture_rel
fixture_sha256=$(sha "$fixture_abs")
module=$module_rel
module_sha256=$module_sha2
module_digest_lean=$digest_hash
module_length_bytes=$digest_bytes
module_length_chars=$digest_chars
symbol=$symbol
function_header=define void @leanllvm_json_s1_masks(ptr %p, ptr %c, ptr %o) local_unnamed_addr #0 align 64 {
low_load=load <4 x i64>, ptr %p, align 1
high_load=load <4 x i64>, ptr %add.ptr, align 1
lean_version=$lean_version
clang_version=$clang_version
leanc_version=$leanc_version
c_compile=$(sel c_compile)
ir_compile=${ir_compile[*]}
link=rm -f .lake/build/bin/leanllvm-native-tape-check && lake build leanllvm-native-tape-check
proof_module=LeanLLVM.JSON.Refinement.JsonS1MasksIR
proof_module_olean_removed=1
proof_module_build_exit=0
proof_module_reelaborated=1
direct_ir_elaboration_exit=0
module_sha256_before_elaboration=$module_sha0
module_sha256_after_elaboration=$module_sha1
module_sha256_after_link=$module_sha2
digest_matches_selection=1
c_object_sha256=$c_obj_sha
c_object_size=$c_obj_size
ir_object_sha256=$ir_obj_sha
ir_object_size=$ir_obj_size
ir_object_rebuild_sha256=$ir_rebuild_sha
ir_object_reproducible=1
c_archive_sha256=$c_ar_sha
c_archive_size=$c_ar_size
ir_archive_sha256=$ir_ar_sha
ir_archive_size=$ir_ar_size
ir_archive_member=$(basename "$member")
exe_c_1_sha256=$exe_c_1
exe_c_2_sha256=$exe_c_2
exe_c_relinked_identically_within_run=1
exe_ir_1_sha256=$exe_ir_1
exe_ir_2_sha256=$exe_ir_2
exe_ir_relinked_identically_within_run=1
symbol_addresses_equal=$symbol_addresses_equal
exe_arms_identical=$exe_arms_identical
symbol_c_address=$((16#$c_addr_hex))
symbol_c_size=$((16#$c_size_hex))
symbol_ir_address=$((16#$ir_addr_hex))
symbol_ir_size=$((16#$ir_size_hex))
body_c_exe_sha256=$exe_c_body
body_ir_exe_sha256=$exe_ir_body
body_c_object_sha256=$obj_c_body
body_ir_object_sha256=$obj_ir_body
body_object_c_equals_ir=1
body_exe_c_equals_ir=1
body_object_equals_exe=$body_object_equals_exe
body_quote_control_exe_sha256=$control_body
quote_control_body_equals_ir=$quote_control_body_equal
body_text_control_exe_sha256=$text_body
text_control_body_differs_from_ir=1
text_control_suite=$text_control_totals
text_control_suite_exit=$text_control_rc
section_text_c_object=$text_c_object
section_text_ir_object=$text_ir_object
section_text_c_exe=$text_c_exe
section_text_ir_exe=$text_ir_exe
section_rodata_cst32_c_object=$rodata_c_object
section_rodata_cst32_ir_object=$rodata_ir_object
section_text_quote_control_object=$text_quote_control_object
section_rodata_cst32_quote_control_object=$rodata_quote_control_object
section_text_text_control_object=$text_text_control_object
section_text_text_control_exe=$text_text_control_exe
suite_c=$c_suite_totals
suite_ir=$(grep '^total=' "$out/gate/ir-suite.txt" | tail -1)
control_suite=$control_totals
control_suite_exit=$control_rc
alignment_cut_exit=$cut_rc
alignment_cut_signal=$cut_signal
alignment_restored_exit=$restored_rc
alignment_restored_rows=$restored_rows
emission_roundtrip_sha256=$roundtrip_sha
emission_roundtrip_equals_c_object=1
control_full_emission=the full clang -S -emit-llvm emission of kernel/json/s1_block.c, fed back through clang -c, is byte-identical to the C object; the object difference is the fixture normalisation and the restored alignment, not the pipeline; the compiled body, .text and .rodata are byte-identical to the C object
note=The earlier value 2d3c58f6 was the object of the scratch file mod-align.ll under that basename; clang records the input basename as STT_FILE, so the committed module under the name s1_masks.direct.ll produces $ir_obj_sha. The two objects' symbol bodies, .text and .rodata are the same bytes; the objects differ only in metadata (the input basename) and the recorded alignment.
note_linked_executable_bytes=linked executable hashes are not stable across runs; fresh builds reproduce the objects, archives and within-run relinks, not the executable bytes recorded here. Assert object reproducibility and within-run relink identity only.
note_module=This module is the proof fixture plus the recorded scaffolding, not a stored copy of clang's emission.
RECORD
  say "record: probes/install/direct-ir/record.txt"
fi

say "manifest: $out/manifest.env"
say "both arms built and asserted; provenance green"
exit 0
