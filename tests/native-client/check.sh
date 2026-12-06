#!/usr/bin/env bash
# NC1 -- the external client and the tracked native archive.
#
#   nix develop -c bash tests/native-client/check.sh
#
# The client under `tests/native-client/` builds through the path dependency
# `LeanLLVM` at `../..` and links the pinned IR archive from its stable link
# path.  This scenario drives the documented route
# (`probes/bench/native-tape-ir.sh client`) from a clean client `.lake`, then
# through an archive change, an unchanged rerun, and a restore of the pinned
# archive.  It also runs the executable itself on the success and refusal
# documents and checks that the link map and the archive member bind the public
# call to the defining member.
#
# Exit status: 0 when every promise holds; 1 when an assertion fails (a
# `FAIL:` line names it); 2 when a prerequisite artefact is absent (`SETUP:`);
# 3 when the capture's C-built archive is not a symbol-compatible variant of
# the pinned archive (`SETUP:`, archive variant identity) -- a setup defect,
# not a result of the relink under test.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
client=$here
repo=$(cd "$here/../.." && pwd)
route=$repo/probes/bench/native-tape-ir.sh
success=$client/inputs/success.json
refusal=$client/inputs/refusal.json
linkdir=$client/.lake/link
link_arch=$linkdir/libnative_tape.a
link_map=$linkdir/link.map
exe=$client/.lake/build/bin/native_client

pinned_archive_sha=17988660b1215bd86d4aa6c58d812f5da429e43bb7617e7bc7a4c0029c8f2562
member_count=13

nm=${LLVM_NM:-llvm-nm}
ar_tool=${AR:-ar}

success_lines=$'status=ok count=5 extent=56 tokens=5\nkinds=2,10,5,9,3'
refusal_line='status=error kind=invalid reason=expectedCloseBrace offset=6'

tmp_member=""
trap 'if [ -n "${tmp_member:-}" ]; then rm -f "$tmp_member"; fi' EXIT

fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
setup() { printf 'SETUP: %s\n' "$*" >&2; exit 2; }
variant_setup() { printf 'SETUP: archive variant identity: %s\n' "$*" >&2; exit 3; }

sha() { sha256sum "$1" | cut -d' ' -f1; }
is_hash() { printf '%s\n' "$1" | grep -Eq '^[0-9a-f]{64}$'; }
report() { printf '%s\n' "$route_out" | sed -n "s/^$1=//p" | tail -1; }

route_out=""
route_rc=0
run_route() {
  route_out=$(cd "$repo" && bash "$route" client "$client" "$@")
  route_rc=$?
}

# The route exited 0 and its recorded identities are sha256 digests.
assert_route() {
  local stage=$1 k v
  if [ "$route_rc" -eq 2 ]; then
    setup "$stage: the route reported a setup failure"
  fi
  [ "$route_rc" -eq 0 ] || fail "$stage: the route exited $route_rc"
  for k in revision manifest archive exe link_map; do
    v=$(report "$k")
    [ -n "$v" ] || fail "$stage: the report has no $k"
  done
  [ "$(report revision)" = "$expected_revision" ] ||
    fail "$stage: the revision $(report revision) does not equal the expected $expected_revision"
  for k in manifest_sha256 archive_sha256 link_archive_sha256 exe_sha256; do
    v=$(report "$k")
    [ -n "$v" ] || fail "$stage: the report has no $k"
    is_hash "$v" || fail "$stage: the report's $k is not a 64-hex digest: $v"
  done
}

# The included-member block of a GNU ld map: the two-line row naming the
# archive member and the object it was bound to, joined on one line.
map_row() {
  awk '/^[^[:space:]].*libnative_tape\.a\(tape_abi\.o\)$/ {
         line = $0; getline; print line " <- " $0; exit
       }' "$link_map"
}

assert_map_binding() {
  local stage=$1 row
  [ -f "$link_map" ] || setup "$stage: absent link map: $link_map"
  row=$(map_row)
  [ -n "$row" ] ||
    fail "$stage: the link map has no included-member row for libnative_tape.a(tape_abi.o)"
  case "$row" in
    *ParseNative.c.o.export*) ;;
    *) fail "$stage: the map row does not name ParseNative.c.o.export: $row" ;;
  esac
  case "$row" in
    *"(leanllvm_json_tape_native)"*) ;;
    *) fail "$stage: the map row does not name (leanllvm_json_tape_native): $row" ;;
  esac
}

# The archive member's own symbol table: `tape_abi.o` defines the entry as
# global text.  (The executable's copy is localised by GNU ld, so it is
# checked with any defined binding.)
assert_member_definition() {
  local stage=$1 archive=$2
  [ -f "$archive" ] || setup "$stage: absent link archive: $archive"
  tmp_member=$(mktemp "${TMPDIR:-/tmp}/leanllvm-tape-abi.XXXXXX") ||
    setup "$stage: cannot create a temporary file"
  "$ar_tool" p "$archive" tape_abi.o >"$tmp_member" 2>/dev/null ||
    setup "$stage: cannot extract tape_abi.o from $archive"
  if ! "$nm" "$tmp_member" |
       awk '$NF == "leanllvm_json_tape_native" && $(NF-1) == "T" { found = 1 } END { exit !found }'
  then
    rm -f "$tmp_member"; tmp_member=""
    fail "$stage: tape_abi.o in $archive does not define leanllvm_json_tape_native as global text (T)"
  fi
  rm -f "$tmp_member"; tmp_member=""
}

assert_exe_definition() {
  local stage=$1
  [ -x "$exe" ] || setup "$stage: absent executable: $exe"
  "$nm" "$exe" |
    awk '$NF == "leanllvm_json_tape_native" && $(NF-1) ~ /^[Tt]$/ { found = 1 } END { exit !found }' ||
    fail "$stage: $exe does not define leanllvm_json_tape_native (T or t)"
}

# Both documents through the linked executable, with the reference behaviour.
assert_runs() {
  local stage=$1 out rc
  out=$("$exe" "$success"); rc=$?
  [ "$rc" -eq 0 ] || fail "$stage: the executable rejected the success fixture (exit $rc): $out"
  [ "$out" = "$success_lines" ] || fail "$stage: the success fixture output differs: $out"
  out=$("$exe" "$refusal"); rc=$?
  [ "$rc" -eq 0 ] || fail "$stage: the executable did not refuse the refusal fixture (exit $rc): $out"
  [ "$out" = "$refusal_line" ] || fail "$stage: the refusal fixture output differs: $out"
}

members() { "$ar_tool" t "$1" | sed 's#^.*/##' | sort; }

# Every global-defined and undefined symbol, as `<class>\t<type>\t<name>`.
symbol_sets() {
  "$nm" -A "$1" | awk '
    { t = $(NF-1); n = $NF }
    t == "U" { print "undefined\t" n; next }
    t ~ /^[A-Z][A-Za-z]?$/ { print "global-defined\t" t "\t" n }' | sort
}

member_hashes() {
  "$ar_tool" t "$1" | sed 's#^.*/##' | sort | while IFS= read -r m; do
    printf '%s %s\n' "$m" "$("$ar_tool" p "$1" "$m" | sha256sum | cut -d' ' -f1)"
  done
}

# The capture's C-built archive is the variant: same member names and symbol
# sets as the pinned IR archive, a different sha256, at least one differing
# member, and the entry still defined as global text in `tape_abi.o`.
assert_variant_identity() {
  local pinned=$1 variant=$2 n changed
  [ -f "$pinned" ] || setup "absent pinned archive: $pinned"
  [ -f "$variant" ] || variant_setup "absent C-built archive: $variant"
  [ "$(sha "$pinned")" = "$pinned_archive_sha" ] ||
    variant_setup "the pinned archive's sha256 is $(sha "$pinned"), not $pinned_archive_sha"
  [ "$(sha "$variant")" != "$(sha "$pinned")" ] ||
    variant_setup "the capture's C-built archive has the pinned archive's sha256, so the variant is inert"
  n=$(members "$pinned" | wc -l)
  [ "$n" -eq "$member_count" ] ||
    variant_setup "the pinned archive has $n members, expected $member_count"
  cmp -s <(members "$pinned") <(members "$variant") ||
    variant_setup "the member names differ from the pinned archive's"
  cmp -s <(symbol_sets "$pinned") <(symbol_sets "$variant") ||
    variant_setup "the global-defined/undefined symbol sets differ from the pinned archive's"
  changed=$(join -j 1 <(member_hashes "$pinned") <(member_hashes "$variant") |
    awk '$2 != $3' | wc -l)
  [ "$changed" -ge 1 ] ||
    variant_setup "no archive member's bytes differ from the pinned archive's"
  tmp_member=$(mktemp "${TMPDIR:-/tmp}/leanllvm-tape-abi.XXXXXX") ||
    variant_setup "cannot create a temporary file"
  "$ar_tool" p "$variant" tape_abi.o >"$tmp_member" 2>/dev/null ||
    variant_setup "cannot extract tape_abi.o from the C-built archive"
  if ! "$nm" "$tmp_member" |
       awk '$NF == "leanllvm_json_tape_native" && $(NF-1) == "T" { found = 1 } END { exit !found }'
  then
    rm -f "$tmp_member"; tmp_member=""
    variant_setup "tape_abi.o in the C-built archive does not define leanllvm_json_tape_native as global text (T)"
  fi
  rm -f "$tmp_member"; tmp_member=""
}

assert_pinned_archive_untouched() {
  local stage=$1 pinned=$2
  [ "$(sha "$pinned")" = "$pinned_archive_sha" ] ||
    fail "$stage: the pinned archive changed to $(sha "$pinned"); the route must copy it, not modify it"
}

stat_of() { stat -c '%i %y %s' "$1"; }

# The capture is fixed by the pinned archive: the one under the build tree whose
# IR archive carries that sha256, or an explicitly named capture, verified.
select_capture() {
  local d candidate=""
  if [ -n "${NATIVE_TAPE_IR_CAPTURE:-}" ]; then
    [ -d "$NATIVE_TAPE_IR_CAPTURE" ] ||
      setup "absent capture directory: $NATIVE_TAPE_IR_CAPTURE"
    [ -f "$NATIVE_TAPE_IR_CAPTURE/ir-build/libnative_tape.a" ] ||
      setup "the capture has no IR archive: $NATIVE_TAPE_IR_CAPTURE"
    [ "$(sha "$NATIVE_TAPE_IR_CAPTURE/ir-build/libnative_tape.a")" = "$pinned_archive_sha" ] ||
      setup "the capture's IR archive is not the pinned $pinned_archive_sha"
    capture=$(cd "$NATIVE_TAPE_IR_CAPTURE" && pwd)
    return
  fi
  for d in "$repo"/.lake/build/native-tape-ir/*/; do
    [ -f "$d/ir-build/libnative_tape.a" ] || continue
    [ "$(sha "$d/ir-build/libnative_tape.a")" = "$pinned_archive_sha" ] || continue
    candidate=${d%/}
  done
  [ -n "$candidate" ] ||
    setup "no capture under $repo/.lake/build/native-tape-ir carries the pinned IR archive $pinned_archive_sha"
  capture=$candidate
}

# The expected revision is the checkout's HEAD, or NATIVE_TAPE_IR_REVISION for a
# tree that is not a git checkout.
resolve_revision() {
  expected_revision=${NATIVE_TAPE_IR_REVISION:-}
  if [ -z "$expected_revision" ]; then
    expected_revision=$(git -C "$repo" rev-parse HEAD 2>/dev/null) ||
      setup "cannot resolve the repository revision; set NATIVE_TAPE_IR_REVISION"
  fi
  [ -n "$expected_revision" ] ||
    setup "cannot resolve the repository revision; set NATIVE_TAPE_IR_REVISION"
}

select_capture
resolve_revision

# ---- stage 1: a clean client build against the pinned archive ---------------
printf 'stage 1: clean client build\n'
[ -f "$success" ] || setup "absent success fixture: $success"
[ -f "$refusal" ] || setup "absent refusal fixture: $refusal"
rm -rf "$client/.lake"
run_route --capture "$capture"
assert_route "stage 1"
revision=$(report revision)
[ "$(report archive_sha256)" = "$pinned_archive_sha" ] ||
  fail "stage 1: archive_sha256 is $(report archive_sha256), expected the pinned $pinned_archive_sha"
[ "$(report decision)" = "relinked" ] ||
  fail "stage 1: a clean client build reported decision=$(report decision)"
manifest=$(report manifest)
[ -f "$manifest" ] || setup "stage 1: absent manifest: $manifest"
manifest_sha=$(report manifest_sha256)
baseline_exe_sha=$(report exe_sha256)
baseline_link_sha=$(report link_archive_sha256)
[ "$baseline_link_sha" = "$pinned_archive_sha" ] ||
  fail "stage 1: the linked archive's sha256 is $baseline_link_sha, expected the pinned $pinned_archive_sha"

# ---- stage 2: the link map and the defining archive member ------------------
printf 'stage 2: link map and the defining archive member\n'
assert_map_binding "stage 2"
assert_member_definition "stage 2" "$link_arch"
assert_exe_definition "stage 2"
baseline_map_row=$(map_row)

# ---- stage 3: both documents through the executable ------------------------
printf 'stage 3: the executable on both fixtures\n'
assert_runs "stage 3"

# ---- stage 4: an archive change relinks ------------------------------------
printf 'stage 4: archive change relinks\n'
pinned_archive=$capture/ir-build/libnative_tape.a
variant=$capture/archive/libnative_tape.c-built.a
assert_variant_identity "$pinned_archive" "$variant"
variant_sha=$(sha "$variant")
pre_exe_stat=$(stat_of "$exe")
pre_map_stat=$(stat_of "$link_map")
run_route --capture "$capture" --archive "$variant"
assert_route "stage 4"
[ "$(report archive_sha256)" = "$variant_sha" ] ||
  fail "stage 4: archive_sha256 is $(report archive_sha256), expected the C-built archive's $variant_sha"
[ "$(report decision)" = "relinked" ] ||
  fail "stage 4: the archive change reported decision=$(report decision)"
relink_exe_sha=$(report exe_sha256)
[ "$relink_exe_sha" != "$baseline_exe_sha" ] ||
  fail "stage 4: the executable did not change after the archive change (sha256 $baseline_exe_sha)"
[ "$(stat_of "$exe")" != "$pre_exe_stat" ] ||
  fail "stage 4: the archive change did not rewrite the executable"
[ "$(stat_of "$link_map")" != "$pre_map_stat" ] ||
  fail "stage 4: the archive change did not regenerate the link map"
[ "$(report link_archive_sha256)" = "$variant_sha" ] ||
  fail "stage 4: the linked archive is not the C-built archive"
assert_map_binding "stage 4"
assert_exe_definition "stage 4"
assert_runs "stage 4"
assert_pinned_archive_untouched "stage 4" "$pinned_archive"

# ---- stage 5: the same archive again leaves everything alone ---------------
printf 'stage 5: an unchanged archive leaves the executable and map alone\n'
exe_stat=$(stat_of "$exe")
map_stat=$(stat_of "$link_map")
run_route --capture "$capture" --archive "$variant"
assert_route "stage 5"
[ "$(report decision)" = "unchanged" ] ||
  fail "stage 5: the unchanged archive reported decision=$(report decision)"
[ "$(report exe_sha256)" = "$relink_exe_sha" ] ||
  fail "stage 5: the executable's sha256 changed on an unchanged archive ($(report exe_sha256))"
[ "$(stat_of "$exe")" = "$exe_stat" ] ||
  fail "stage 5: the unchanged archive rewrote the executable"
[ "$(stat_of "$link_map")" = "$map_stat" ] ||
  fail "stage 5: the unchanged archive rewrote the link map"

# ---- stage 6: restoring the pinned archive reproduces the first link ------
printf 'stage 6: restoring the pinned archive\n'
run_route --capture "$capture"
assert_route "stage 6"
[ "$(report archive_sha256)" = "$pinned_archive_sha" ] ||
  fail "stage 6: archive_sha256 is $(report archive_sha256), expected the pinned $pinned_archive_sha"
[ "$(report decision)" = "relinked" ] ||
  fail "stage 6: restoring the pinned archive reported decision=$(report decision)"
restored_exe_sha=$(report exe_sha256)
[ "$restored_exe_sha" = "$baseline_exe_sha" ] ||
  fail "stage 6: the restored archive produced $restored_exe_sha, expected the first run's $baseline_exe_sha"
assert_map_binding "stage 6"
assert_exe_definition "stage 6"
assert_runs "stage 6"

printf 'PASS: revision=%s manifest_sha256=%s archive_sha256=%s baseline_exe_sha256=%s relink_exe_sha256=%s restored_exe_sha256=%s map_row=%s\n' \
  "$revision" "$manifest_sha" "$pinned_archive_sha" "$baseline_exe_sha" "$relink_exe_sha" "$restored_exe_sha" "$baseline_map_row"
exit 0
