#!/usr/bin/env bash
# native-tape-ir.sh -- capture the scored native lane as LLVM IR, build the
# archive from the pinned IR without compiling any C, and link an external
# Lean client against the built archive.
#
#   nix develop -c bash probes/bench/native-tape-ir.sh capture
#   nix develop -c bash probes/bench/native-tape-ir.sh build            # latest capture
#   nix develop -c bash probes/bench/native-tape-ir.sh build --capture <dir>
#   nix develop -c bash probes/bench/native-tape-ir.sh client [<dir>] \
#       [--capture <dir>] [--archive <path>] [--client <dir>] \
#       [--success <path>] [--refusal <path>]
#
# `capture` and `build` run the scored lane exactly as `probes/bench/native-tape.sh`
# derives it -- `FLAT_VALIDATE=1 TAPE_BATCH=0` with `CC=clang` -- by setting
# `CC` to `native-tape-ir-wrap.sh`.  The recipe is not duplicated: the wrapper
# sees the same argv the recipe would have handed clang, so the flags and the
# macros are the recipe's at both capture and build time.
#
# `capture` runs the ordinary object build and, for every translation unit,
# emits optimized IR (`-S -emit-llvm`) with those same flags.  It writes:
#
#   .lake/build/native-tape-ir/<id>/ir/<object>.ll      pinned modules
#   .lake/build/native-tape-ir/<id>/manifest.tsv        per-object record
#   .lake/build/native-tape-ir/<id>/SHA256SUMS          the pins
#   .lake/build/native-tape-ir/<id>/archive/*.a         the C-built archive
#
# The manifest has one row per archive object: object, source, source hash,
# the full recorded compiler argv, IR path, IR hash, object hash, clang
# version, target triple and data layout.  The IR directory and the manifest
# are made read-only; a capture never overwrites an existing id.
#
# `build` reruns the same lane with the wrapper in build mode: every
# `-c <source>.c -o <object>` is mapped to the manifest's pinned `.ll`, checked
# against the source hash, the IR hash and the recorded argv, and compiled
# from IR.  The wrapper logs every real invocation and the driver asserts that
# no C compile reached the compiler, that the IR hashes match the pins, that
# the archive exports `leanllvm_json_tape_native`, and it writes the member,
# symbol, reachability and external-call inventory beside the build.
#
# `client` links the external package at `<dir>` (default `tests/native-client`;
# `--client` names the same directory) against the IR-built archive.  It
# resolves the capture -- `--capture`, else the newest capture that has
# `ir-build/libnative_tape.a`, else it runs `capture` and `build` itself --
# and takes `--archive` or that build's `libnative_tape.a`.  The archive is
# copied to the client's stable link path `<client>/.lake/link/libnative_tape.a`
# and its sha256 is recorded in `<client>/.lake/link/archive.sha256`.  That
# hash is the tracked link input: a matching stamp over an existing link
# archive and executable is the unchanged case -- nothing is removed or copied
# -- while any other state removes the executable and link map, copies the
# archive and writes the stamp.  The build `CC=leanc lake build native_client`
# from the client directory is always invoked; Lake's own inputs decide what is
# rebuilt, and when the archive and the client are unchanged its build is a
# no-op so the link artifacts stay untouched.  `decision` reports the archive,
# not the client.
#
# It then requires the link map's included-member block to bind
# `libnative_tape.a(tape_abi.o)` to `ParseNative.c.o.export
# (leanllvm_json_tape_native)`, requires the stable link archive's `tape_abi.o`
# to define `leanllvm_json_tape_native` as global text and the executable to
# contain a defined symbol of that name (local text under the archive member's
# hidden visibility), and runs the executable on the success and refusal
# documents (`--success`/`--refusal`, defaulting to `inputs/success.json` and
# `inputs/refusal.json` under the client).  Its report is one `key=value` line
# per promise: `revision` (the repository HEAD, or `NATIVE_TAPE_IR_REVISION`),
# `manifest`, `manifest_sha256`, `archive`, `archive_sha256`,
# `link_archive_sha256`, `exe`, `exe_sha256`, `link_map`, `decision`
# (`relinked` or `unchanged`), `archive_member`, `archive_member_binding`,
# `archive_member_visibility`, `exe_symbol_type` and `exe_binding`.  Exit 0
# when every promise holds, 1 when one fails (a `FAIL:` line names it), 2 when
# setup or an expected artefact is absent (a `SETUP:` line names it).
#
# Generated files live under `.lake/`, which is ignored; nothing is written to
# tracked source.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base=$repo/.lake/build/native-tape-ir
wrap=$here/native-tape-ir-wrap.sh
real_cc=${NATIVE_TAPE_IR_REAL_CC:-clang}

usage() { sed -n '2,/^set -euo pipefail$/{/^set -euo pipefail$/d;p;}' "$0"; }

mode=${1:-}
case "$mode" in
  capture|build|client) shift ;;
  -h|--help|"") usage; exit 0 ;;
  *) printf 'SETUP: unknown mode %s\n' "$mode" >&2; exit 2 ;;
esac

capture_dir=""
client_dir=""
archive_path=""
success_path=""
refusal_path=""
if [ "$mode" = client ]; then
  while [ $# -gt 0 ]; do
    case "$1" in
      --capture) capture_dir=${2:-}; shift 2 ;;
      --capture=*) capture_dir=${1#*=}; shift ;;
      --archive) archive_path=${2:-}; shift 2 ;;
      --archive=*) archive_path=${1#*=}; shift ;;
      --client) client_dir=${2:-}; shift 2 ;;
      --client=*) client_dir=${1#*=}; shift ;;
      --success) success_path=${2:-}; shift 2 ;;
      --success=*) success_path=${1#*=}; shift ;;
      --refusal) refusal_path=${2:-}; shift 2 ;;
      --refusal=*) refusal_path=${1#*=}; shift ;;
      -*) printf 'SETUP: unknown argument %s\n' "$1" >&2; exit 2 ;;
      *)
        [ -z "$client_dir" ] ||
          { printf 'SETUP: more than one client directory\n' >&2; exit 2; }
        client_dir=$1; shift ;;
    esac
  done
else
  while [ $# -gt 0 ]; do
    case "$1" in
      --capture) capture_dir=${2:-}; shift 2 ;;
      --capture=*) capture_dir=${1#*=}; shift ;;
      *) printf 'SETUP: unknown argument %s\n' "$1" >&2; exit 2 ;;
    esac
  done
fi

if [ "$mode" != client ]; then
  command -v "$real_cc" >/dev/null 2>&1 ||
    { printf 'SETUP: no %s on PATH; run this under nix develop\n' "$real_cc" >&2; exit 2; }
  [ -x "$wrap" ] || { printf 'SETUP: absent wrapper: %s\n' "$wrap" >&2; exit 2; }

  ccver=$("$real_cc" --version | head -1)
fi

# Run the scored lane with the wrapper as the compiler.  `native-tape.sh`
# derives its own flags from FLAT_VALIDATE and passes them through unchanged.
run_lane() { # extra env assignments precede the call
  env FLAT_VALIDATE=1 TAPE_BATCH=0 CC="$wrap" \
    NATIVE_TAPE_IR_MODE="$mode" \
    NATIVE_TAPE_IR_REAL_CC="$real_cc" \
    "$@" \
    bash "$here/native-tape.sh" --lib-only
}

sha() { sha256sum "$1" | cut -d' ' -f1; }

# Where each `.ll` came from: the manifest lookup key is the object basename,
# which is unique in this lane (13 objects, one per translation unit).
member_of_nm() { sed -E 's/^[^:]+:([^:]+):.*$/\1/'; }

case "$mode" in
capture)
  mkdir -p "$base"
  capdir=$(mktemp -d "$base/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
  capid=$(basename "$capdir")
  irdir=$capdir/ir
  mkdir -p "$irdir" "$capdir/raw"
  raw=$capdir/raw/compile.tsv
  : >"$raw"

  printf '# capture %s\n' "$capid"
  run_lane NATIVE_TAPE_IR_LOG="$capdir/raw/decisions.tsv" \
           NATIVE_TAPE_IR_IRDIR="$irdir" \
           NATIVE_TAPE_IR_COMPILE_LOG="$raw" 2>&1 |
    tee "$capdir/raw/build.log"
  [ "${PIPESTATUS[0]}" = 0 ] || { printf 'SETUP: the lane failed during capture\n' >&2; exit 2; }

  [ -s "$raw" ] || { printf 'SETUP: capture recorded no compile\n' >&2; exit 2; }
  n_obj=$(wc -l <"$raw")
  [ "$(cut -f1 "$raw" | sort -u | wc -l)" = "$n_obj" ] ||
    { printf 'SETUP: duplicate object in the compile records\n' >&2; exit 2; }

  # Snapshot the C-built archive before any later build replaces it.
  mkdir -p "$capdir/archive"
  cp "$repo/.lake/build/native-tape/libnative_tape.a" \
     "$capdir/archive/libnative_tape.c-built.a"
  c_arch=$capdir/archive/libnative_tape.c-built.a

  # Every object the scored build put in the archive has a manifest record,
  # and the manifest names nothing else.
  ar t "$c_arch" | sort >"$capdir/raw/members.c.sorted"
  cut -f1 "$raw" | sort >"$capdir/raw/objects.sorted"
  cmp -s "$capdir/raw/objects.sorted" "$capdir/raw/members.c.sorted" ||
    { printf 'SETUP: manifest objects do not match the C archive members\n' >&2; exit 2; }

  manifest=$capdir/manifest.tsv
  {
    printf '# schema leanllvm-native-tape-ir-v1\n'
    printf '# capture %s\n' "$capid"
    printf '# created %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    printf '# repository %s\n' "$repo"
    printf '# revision %s\n' "$(git -C "$repo" rev-parse HEAD)"
    printf '# lane FLAT_VALIDATE=1 TAPE_BATCH=0\n'
    printf '# recipe CC=<wrap> bash probes/bench/native-tape.sh --lib-only\n'
    printf '# real_compiler %s\n' "$ccver"
    printf '# archive archive/libnative_tape.c-built.a sha256=%s\n' "$(sha "$c_arch")"
    printf '# columns object\tsource\tsource_sha256\targv\tir\tir_sha256\tobject_sha256\tclang_version\ttarget_triple\tdata_layout\n'
    sort -t$'\t' -k1,1 "$raw" |
    while IFS=$'\t' read -r objbase src srcsha obj objsha ir irsha argvkey; do
      triple=$(sed -n 's/^target triple = "\(.*\)"$/\1/p' "$ir" | head -1)
      layout=$(sed -n 's/^target datalayout = "\(.*\)"$/\1/p' "$ir" | head -1)
      [ -n "$triple" ] && [ -n "$layout" ] ||
        { printf 'SETUP: %s has no target triple/datalayout\n' "$ir" >&2; exit 2; }
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$objbase" "$src" "$srcsha" "$argvkey" "$ir" "$irsha" "$objsha" \
        "$ccver" "$triple" "$layout"
    done
  } >"$manifest.tmp"
  mv "$manifest.tmp" "$manifest"

  (cd "$capdir" && sha256sum manifest.tsv archive/libnative_tape.c-built.a ir/*.ll) \
    >"$capdir/SHA256SUMS"

  # Freeze the pins: the route never rewrites this capture.
  chmod -R a-w "$irdir"
  chmod a-w "$manifest" "$capdir/SHA256SUMS" "$c_arch"

  printf '# captured %s objects\n' "$n_obj"
  printf 'archive members: %s (one manifest row each)\n' "$(wc -l <"$capdir/raw/members.c.sorted")"
  printf 'capture: %s\n' "$capdir"
  printf 'manifest: %s (sha256=%s)\n' "$manifest" "$(sha "$manifest")"
  printf 'ir dir: %s (%s modules pinned)\n' "$irdir" "$(ls "$irdir"/*.ll | wc -l)"
  printf 'c-built archive: %s (sha256=%s)\n' "$c_arch" "$(sha "$c_arch")"
  ;;

build)
  if [ -z "$capture_dir" ]; then
    [ -d "$base" ] || { printf 'SETUP: no capture under %s; run capture first\n' "$base" >&2; exit 2; }
    capture_dir=$(find "$base" -mindepth 1 -maxdepth 1 -type d | sort | tail -1)
  fi
  capdir=$(cd "$capture_dir" && pwd)
  manifest=$capdir/manifest.tsv
  [ -f "$manifest" ] || { printf 'SETUP: absent manifest: %s\n' "$manifest" >&2; exit 2; }
  [ -f "$capdir/SHA256SUMS" ] || { printf 'SETUP: absent pins: %s\n' "$capdir/SHA256SUMS" >&2; exit 2; }
  (cd "$capdir" && sha256sum -c SHA256SUMS) ||
    { printf 'SETUP: the capture pins do not verify\n' >&2; exit 2; }

  out=$capdir/ir-build
  rm -rf "$out"
  mkdir -p "$out"
  dec=$out/decisions.tsv
  : >"$dec"

  n_manifest=$(awk -F'\t' '!/^#/ && NF >= 10' "$manifest" | wc -l)
  printf '# IR-only build from %s\n' "$capdir"
  run_lane NATIVE_TAPE_IR_LOG="$dec" \
           NATIVE_TAPE_IR_MANIFEST="$manifest" 2>&1 |
    tee "$out/build.log"
  [ "${PIPESTATUS[0]}" = 0 ] || { printf 'SETUP: the IR-only lane failed\n' >&2; exit 2; }

  # --- the zero-C assertion ------------------------------------------------
  # Build mode has exactly two real-invocation classes: the recipe's version
  # probe (`pass`) and an IR compile (`ir`).  A C compile would be logged as
  # `object`, which only capture writes; and the wrapper's build branch has no
  # path that forwards a C source to the compiler.
  if awk -F'\t' '$1 == "REAL" && $2 == "object" { found = 1 } END { exit !found }' "$dec"; then
    printf 'SETUP: a C compile reached the real compiler in build mode\n' >&2
    exit 2
  fi
  ir_rows=$(awk -F'\t' '$1 == "IR"' "$dec" | wc -l)
  [ "$ir_rows" = "$n_manifest" ] ||
    { printf 'SETUP: %s IR compiles for %s manifest rows\n' "$ir_rows" "$n_manifest" >&2; exit 2; }
  dup=$(awk -F'\t' '$1 == "IR" { print $2 }' "$dec" | sort | uniq -d)
  [ -z "$dup" ] || { printf 'SETUP: duplicate IR compile: %s\n' "$dup" >&2; exit 2; }

  # Every IR compile used the pinned module at the pinned hash.
  awk -F'\t' '!/^#/ && NF >= 10 { print $1 "\t" $5 "\t" $6 }' "$manifest" |
    sort -t$'\t' -k1,1 >"$out/manifest.ir.tsv"
  awk -F'\t' '$1 == "IR" { print $2 "\t" $3 "\t" $4 }' "$dec" |
    sort -t$'\t' -k1,1 >"$out/built.ir.tsv"
  if ! cmp -s "$out/manifest.ir.tsv" "$out/built.ir.tsv"; then
    printf 'SETUP: the build did not compile the pinned IR\n' >&2
    diff -u "$out/manifest.ir.tsv" "$out/built.ir.tsv" >&2 || true
    exit 2
  fi

  # Each object the wrapper wrote exists, and its hash is what was logged.
  while IFS=$'\t' read -r objbase ll llsha obj objsha; do
    [ -f "$obj" ] || { printf 'SETUP: absent object %s\n' "$obj" >&2; exit 2; }
    [ "$(sha "$obj")" = "$objsha" ] ||
      { printf 'SETUP: object hash changed: %s\n' "$obj" >&2; exit 2; }
  done < <(awk -F'\t' '$1 == "IR" { print $2 "\t" $3 "\t" $4 "\t" $5 "\t" $6 }' "$dec")

  # --- the archive ---------------------------------------------------------
  ir_arch=$repo/.lake/build/native-tape/libnative_tape.a
  cp "$ir_arch" "$out/libnative_tape.a"
  ir_arch=$out/libnative_tape.a
  c_arch=$capdir/archive/libnative_tape.c-built.a

  ar t "$ir_arch" >"$out/members.txt"
  if ! ar t "$ir_arch" | sort >"$out/members.sorted" ||
     ! ar t "$c_arch" | sort >"$out/members.c.sorted"; then
    printf 'SETUP: ar could not list an archive\n' >&2; exit 2
  fi
  cmp -s "$out/members.sorted" "$out/members.c.sorted" ||
    { printf 'SETUP: the IR archive and the C archive differ in member names\n' >&2; exit 2; }
  n_members=$(wc -l <"$out/members.txt")
  [ "$n_members" = "$n_manifest" ] ||
    { printf 'SETUP: %s archive members for %s manifest rows\n' "$n_members" "$n_manifest" >&2; exit 2; }

  # Member hashes, C archive beside IR archive.
  : >"$out/members.tsv"
  while IFS= read -r m; do
    ch=$(ar p "$c_arch" "$m" | sha256sum | cut -d' ' -f1)
    ih=$(ar p "$ir_arch" "$m" | sha256sum | cut -d' ' -f1)
    same=no; [ "$ch" = "$ih" ] && same=yes
    printf '%s\t%s\t%s\t%s\n' "$m" "$ch" "$ih" "$same" >>"$out/members.tsv"
  done <"$out/members.txt"

  # Symbol sets per member: a size difference is codegen, but a symbol-set
  # difference would mean the two builds define or import different names.
  mkdir -p "$out/c-members" "$out/ir-members"
  (cd "$out/c-members" && ar x "$c_arch")
  (cd "$out/ir-members" && ar x "$ir_arch")
  : >"$out/symbols.tsv"
  while IFS= read -r m; do
    c_gdef=$("${LLVM_NM:-llvm-nm}" -g --defined-only "$out/c-members/$m" | awk '{ print $NF }' | sort)
    i_gdef=$("${LLVM_NM:-llvm-nm}" -g --defined-only "$out/ir-members/$m" | awk '{ print $NF }' | sort)
    c_def=$("${LLVM_NM:-llvm-nm}" --defined-only "$out/c-members/$m" | awk '{ print $NF }' | sort)
    i_def=$("${LLVM_NM:-llvm-nm}" --defined-only "$out/ir-members/$m" | awk '{ print $NF }' | sort)
    c_und=$("${LLVM_NM:-llvm-nm}" -u "$out/c-members/$m" | awk '{ print $NF }' | sort)
    i_und=$("${LLVM_NM:-llvm-nm}" -u "$out/ir-members/$m" | awk '{ print $NF }' | sort)
    same_gdef=no; [ "$c_gdef" = "$i_gdef" ] && same_gdef=yes
    same_def=no; [ "$c_def" = "$i_def" ] && same_def=yes
    same_und=no; [ "$c_und" = "$i_und" ] && same_und=yes
    printf '%s\t%s\t%s\t%s\n' "$m" "$same_gdef" "$same_def" "$same_und" >>"$out/symbols.tsv"
  done <"$out/members.txt"

  # --- the exported entry --------------------------------------------------
  nm_all=$("${LLVM_NM:-llvm-nm}" -A "$ir_arch")
  entry_line=$(printf '%s\n' "$nm_all" |
    awk '$NF == "leanllvm_json_tape_native" && $(NF-1) == "T"')
  [ -n "$entry_line" ] ||
    { printf 'SETUP: the archive does not define leanllvm_json_tape_native\n' >&2; exit 2; }
  entry_member=$(printf '%s\n' "$entry_line" | member_of_nm)
  entry_addr=$(printf '%s\n' "$entry_line" | awk '{ print $2 }')
  printf 'entry: leanllvm_json_tape_native  member=%s  offset=%s  (T, global text)\n' \
    "$entry_member" "$entry_addr"

  # --- symbol inventory and object reachability ----------------------------
  "${LLVM_NM:-llvm-nm}" -A --defined-only "$ir_arch" |
    sed -E 's/^[^:]+:([^:]+): [0-9a-f]+ ([A-Za-z]) (.*)$/\1\t\2\t\3/' \
    >"$out/inventory.defined.tsv"
  "${LLVM_NM:-llvm-nm}" -A -u "$ir_arch" |
    sed -E 's/^[^:]+:([^:]+):[[:space:]]+U (.*)$/\1\tU\t\2/' \
    >"$out/inventory.undefined.tsv"
  "${LLVM_NM:-llvm-nm}" -A -g --defined-only "$ir_arch" |
    sed -E 's/^[^:]+:([^:]+): [0-9a-f]+ ([A-Za-z]) (.*)$/\1\t\2\t\3/' \
    >"$out/reach.def.tsv"
  "${LLVM_NM:-llvm-nm}" -A -g -u "$ir_arch" |
    sed -E 's/^[^:]+:([^:]+):[[:space:]]+U (.*)$/\1\tU\t\2/' \
    >"$out/reach.und.tsv"

  # Object graph: a member reaches another when it has an undefined global the
  # other defines.  The entry's member is the root.
  awk -F'\t' -v root="$entry_member" '
    FNR == NR {
      if ($2 != "U") { def[$3] = $1; member[$1] = 1 }
      next
    }
    {
      member[$1] = 1
      und[$1] = und[$1] "\n" $3
      allund[$3] = 1
    }
    END {
      for (m in member) {
        n = split(und[m], u, "\n")
        for (i = 1; i <= n; i++) {
          if (u[i] in def && def[u[i]] != m) {
            e = def[u[i]]
            if (!((m, e) in seen)) { seen[m, e] = 1; edge[m] = edge[m] "\n" e }
          }
        }
      }
      if (!(root in member)) { print "ERR\tthe entry member is not in the archive"; exit 1 }
      reach[root] = 1; head = 1; tail = 1; q[1] = root
      while (head <= tail) {
        m = q[head++]
        n = split(edge[m], nxt, "\n")
        for (i = 1; i <= n; i++)
          if (nxt[i] != "" && !(nxt[i] in reach)) { reach[nxt[i]] = 1; q[++tail] = nxt[i] }
      }
      for (m in reach) print "REACHABLE\t" m
      for (m in member) if (!(m in reach)) print "UNREACHABLE\t" m
      for (s in allund) if (!(s in def)) print "EXTERNAL\t" s
    }' "$out/reach.def.tsv" "$out/reach.und.tsv" | sort -t$'\t' -k1,1 -k2,2 \
    >"$out/reachability.tsv"

  # Intrinsics named by the pinned IR.  They do not appear in the object
  # symbol table, so this is evidence from the modules, not from the archive.
  grep -hoE '@llvm\.[A-Za-z0-9_.]+' "$capdir"/ir/*.ll 2>/dev/null |
    sed 's/^@//' | sort -u >"$out/intrinsics.txt" || true

  # The entry's own relocations, from its defining member.
  tmpobj=$out/entry-member.o
  ar p "$ir_arch" "$entry_member" >"$tmpobj"
  "${LLVM_OBJDUMP:-llvm-objdump}" -dr --no-show-raw-insn \
    --disassemble-symbols=leanllvm_json_tape_native "$tmpobj" 2>/dev/null |
    grep -E 'R_X86_64_(PLT32|PC32|REX_GOTPCRELX|GOTPCREL)' |
    sed -E 's/.*R_X86_64_[A-Z0-9_]+\t//; s/-0x[0-9a-f]+$//' |
    sort -u >"$out/entry-calls.txt" || true
  rm -f "$tmpobj"

  # --- the report ----------------------------------------------------------
  {
    printf '# native-tape IR-only build\n'
    printf 'capture: %s\n' "$capdir"
    printf 'manifest: %s (sha256=%s)\n' "$manifest" "$(sha "$manifest")"
    printf 'pins: sha256sum -c SHA256SUMS -> OK (%s entries)\n' "$(wc -l <"$capdir/SHA256SUMS")"
    printf 'lane: FLAT_VALIDATE=1 TAPE_BATCH=0 CC=%s bash probes/bench/native-tape.sh --lib-only\n' "$wrap"
    printf 'real compiler: %s\n' "$ccver"
    printf 'manifest rows: %s\n' "$n_manifest"
    printf 'IR compiles: %s (one per manifest row; every hash matched the pin)\n' "$ir_rows"
    printf 'C compiles in build mode: 0 (no REAL object record; only version probes and IR compiles)\n'
    printf 'IR-built archive: %s\n' "$ir_arch"
    printf 'IR-built archive sha256: %s\n' "$(sha "$ir_arch")"
    printf 'C-built archive sha256: %s\n' "$(sha "$c_arch")"
    printf 'members: %s (same member names in both archives)\n' "$n_members"
    printf '\n## entry\n'
    printf '%s\n' "$entry_line"
    printf 'relocations in leanllvm_json_tape_native:\n'
    sed 's/^/  /' "$out/entry-calls.txt"
    printf '\n## reachable members (object graph from the entry)\n'
    printf '# An object reaches another when any of its undefined globals is\n'
    printf '# defined there, so this is an over-approximation at member\n'
    printf '# granularity, not a per-function call graph.\n'
    awk -F'\t' '$1 == "REACHABLE" { print "  " $2 }' "$out/reachability.tsv"
    printf 'unreachable members (excluded from the entry claim):\n'
    if awk -F'\t' '$1 == "UNREACHABLE"' "$out/reachability.tsv" | grep -q .; then
      awk -F'\t' '$1 == "UNREACHABLE" { print "  " $2 }' "$out/reachability.tsv"
    else
      printf '  none\n'
    fi
    printf '\n## external undefined symbols (not defined by the archive)\n'
    awk -F'\t' '$1 == "EXTERNAL" { print "  " $2 }' "$out/reachability.tsv"
    printf '\n## intrinsics named by the pinned IR\n'
    sed 's/^/  /' "$out/intrinsics.txt"
    printf '\n## per-member hashes (C archive vs IR archive)\n'
    printf '  member\tC sha256\tIR sha256\tsame\n'
    awk -F'\t' '{ printf "  %s\t%s\t%s\t%s\n", $1, $2, $3, $4 }' "$out/members.tsv"
    printf '\n## per-member symbol sets (C archive vs IR archive)\n'
    printf '  member\tglobals-same\tall-defined-same\tundefined-same\n'
    awk -F'\t' '{ printf "  %s\t%s\t%s\t%s\n", $1, $2, $3, $4 }' "$out/symbols.tsv"
    printf '\ndetail files: %s/{inventory.defined.tsv,inventory.undefined.tsv,reachability.tsv,members.tsv,symbols.tsv,intrinsics.txt,entry-calls.txt}\n' "$out"
  } | tee "$out/report.txt"
  ;;

client)
  command -v lake >/dev/null 2>&1 && command -v leanc >/dev/null 2>&1 ||
    { printf 'SETUP: no lake/leanc on PATH; run this under nix develop\n' >&2; exit 2; }

  [ -n "$client_dir" ] || client_dir=$repo/tests/native-client
  [ -d "$client_dir" ] ||
    { printf 'SETUP: absent client directory: %s\n' "$client_dir" >&2; exit 2; }
  client=$(cd "$client_dir" && pwd)
  [ -f "$client/lakefile.toml" ] ||
    { printf 'SETUP: absent client lakefile: %s/lakefile.toml\n' "$client" >&2; exit 2; }
  [ -n "$success_path" ] || success_path=$client/inputs/success.json
  [ -n "$refusal_path" ] || refusal_path=$client/inputs/refusal.json

  # The capture: explicit, else the newest one that carries a build, else one
  # built here.  `--archive` can name a different archive over the same pins.
  capdir=""
  if [ -n "$capture_dir" ]; then
    capdir=$(cd "$capture_dir" 2>/dev/null && pwd) ||
      { printf 'SETUP: absent capture directory: %s\n' "$capture_dir" >&2; exit 2; }
  elif [ -d "$base" ]; then
    while IFS= read -r d; do
      if [ -f "$d/ir-build/libnative_tape.a" ]; then capdir=$d; fi
    done < <(find "$base" -mindepth 1 -maxdepth 1 -type d | sort)
  fi

  if [ -z "$capdir" ]; then
    caplog=$(mktemp)
    if ! bash "$0" capture 2>&1 | tee "$caplog"; then
      rm -f "$caplog"
      printf 'SETUP: the capture failed\n' >&2
      exit 2
    fi
    capdir=$(sed -n 's/^capture: //p' "$caplog" | tail -1)
    rm -f "$caplog"
    [ -n "$capdir" ] || { printf 'SETUP: the capture reported no directory\n' >&2; exit 2; }
  fi

  if [ -n "$archive_path" ]; then
    [ -f "$archive_path" ] ||
      { printf 'SETUP: absent archive: %s\n' "$archive_path" >&2; exit 2; }
    archive=$(cd "$(dirname "$archive_path")" && pwd)/$(basename "$archive_path")
  else
    archive=$capdir/ir-build/libnative_tape.a
    if [ ! -f "$archive" ]; then
      bash "$0" build --capture "$capdir" ||
        { printf 'SETUP: the IR build failed\n' >&2; exit 2; }
    fi
  fi
  manifest=$capdir/manifest.tsv
  [ -f "$manifest" ] || { printf 'SETUP: absent manifest: %s\n' "$manifest" >&2; exit 2; }
  [ -f "$archive" ] || { printf 'SETUP: absent archive: %s\n' "$archive" >&2; exit 2; }

  linkdir=$client/.lake/link
  link_arch=$linkdir/libnative_tape.a
  link_map=$linkdir/link.map
  stamp=$linkdir/archive.sha256
  exe=$client/.lake/build/bin/native_client
  mkdir -p "$linkdir"

  src_sha=$(sha "$archive")
  decision=relinked
  if [ -f "$stamp" ] && [ "$(cat "$stamp")" = "$src_sha" ] &&
     [ -f "$link_arch" ] && [ -x "$exe" ]; then
    decision=unchanged
  else
    rm -f "$exe" "$link_map"
    cp "$archive" "$link_arch"
    printf '%s\n' "$src_sha" >"$stamp"
  fi
  ( cd "$client" && CC=leanc lake build native_client ) ||
    { printf 'FAIL: the client did not link\n' >&2; exit 1; }

  [ -f "$link_map" ] ||
    { printf 'SETUP: absent link map: %s\n' "$link_map" >&2; exit 2; }
  [ -x "$exe" ] || { printf 'SETUP: absent executable: %s\n' "$exe" >&2; exit 2; }

  revision=${NATIVE_TAPE_IR_REVISION:-}
  if [ -z "$revision" ]; then
    revision=$(git -C "$repo" rev-parse HEAD 2>/dev/null) || revision=unknown
    [ -n "$revision" ] || revision=unknown
  fi

  rc=0
  succ_out=""
  ref_out=""

  map_row=$(awk '
    /^[^[:space:]].*libnative_tape\.a\(tape_abi\.o\)$/ {
      line = $0; getline nxt; print line " <- " nxt; exit
    }' "$link_map")

  if ! awk '
    /^[^[:space:]].*libnative_tape\.a\(tape_abi\.o\)$/ {
      getline nxt
      if (nxt ~ /ParseNative\.c\.o\.export/ && nxt ~ /\(leanllvm_json_tape_native\)/) ok = 1
      exit
    }
    END { exit !ok }' "$link_map"; then
    printf 'FAIL: the link map does not bind libnative_tape.a(tape_abi.o) to ParseNative.c.o.export (leanllvm_json_tape_native)\n' >&2
    rc=1
  fi

  archive_member_line=$("${LLVM_NM:-llvm-nm}" -A "$link_arch" |
    awk '$NF == "leanllvm_json_tape_native" && $(NF-1) == "T" && !found { print; found = 1 }')
  if [ -z "$archive_member_line" ]; then
    printf 'FAIL: %s does not define leanllvm_json_tape_native as global text (T)\n' "$link_arch" >&2
    rc=1
  fi

  exe_symbol_line=$("${LLVM_NM:-llvm-nm}" "$exe" |
    awk '$NF == "leanllvm_json_tape_native" && $(NF-1) ~ /^[Tt]$/ && !found { print; found = 1 }')
  if [ -z "$exe_symbol_line" ]; then
    printf 'FAIL: %s does not contain a defined leanllvm_json_tape_native symbol (T or t)\n' "$exe" >&2
    rc=1
  fi

  tmpobj=$(mktemp)
  if ar p "$link_arch" tape_abi.o >"$tmpobj" 2>/dev/null; then
    member_binding=$("${LLVM_READELF:-readelf}" -sW "$tmpobj" 2>/dev/null |
      awk '$NF == "leanllvm_json_tape_native" && $4 == "FUNC" && !found { print $5; found = 1 }') || true
    member_visibility=$("${LLVM_READELF:-readelf}" -sW "$tmpobj" 2>/dev/null |
      awk '$NF == "leanllvm_json_tape_native" && $4 == "FUNC" && !found { print $6; found = 1 }') || true
  else
    member_binding=""
    member_visibility=""
  fi
  rm -f "$tmpobj"
  [ -n "${member_binding:-}" ] || member_binding=unknown
  [ -n "${member_visibility:-}" ] || member_visibility=unknown
  exe_binding=$("${LLVM_READELF:-readelf}" -sW "$exe" 2>/dev/null |
    awk '$NF == "leanllvm_json_tape_native" && !found { print $5; found = 1 }') || true
  [ -n "${exe_binding:-}" ] || exe_binding=unknown
  exe_symbol_type=$(printf '%s\n' "$exe_symbol_line" | awk '{ print $(NF-1) }')
  [ -n "$exe_symbol_type" ] || exe_symbol_type=unknown

  if ! succ_out=$("$exe" "$success_path"); then
    printf 'FAIL: the client rejected the success fixture %s\n' "$success_path" >&2
    rc=1
  fi
  if ! ref_out=$("$exe" "$refusal_path"); then
    printf 'FAIL: the client did not refuse the refusal fixture %s\n' "$refusal_path" >&2
    rc=1
  fi

  [ -z "$map_row" ] || printf '# link map row: %s\n' "$map_row"
  if [ -n "$succ_out" ]; then
    printf '# success fixture %s:\n' "$success_path"
    printf '%s\n' "$succ_out" | sed 's/^/#   /'
  fi
  if [ -n "$ref_out" ]; then
    printf '# refusal fixture %s:\n' "$refusal_path"
    printf '%s\n' "$ref_out" | sed 's/^/#   /'
  fi

  printf 'revision=%s\n' "$revision"
  printf 'manifest=%s\n' "$manifest"
  printf 'manifest_sha256=%s\n' "$(sha "$manifest")"
  printf 'archive=%s\n' "$archive"
  printf 'archive_sha256=%s\n' "$src_sha"
  printf 'link_archive_sha256=%s\n' "$(sha "$link_arch")"
  printf 'exe=%s\n' "$exe"
  printf 'exe_sha256=%s\n' "$(sha "$exe")"
  printf 'link_map=%s\n' "$link_map"
  printf 'decision=%s\n' "$decision"
  printf 'archive_member=%s\n' 'libnative_tape.a(tape_abi.o)'
  printf 'archive_member_binding=%s\n' "$member_binding"
  printf 'archive_member_visibility=%s\n' "$member_visibility"
  printf 'exe_symbol_type=%s\n' "$exe_symbol_type"
  printf 'exe_binding=%s\n' "$exe_binding"
  exit "$rc"
  ;;
esac
