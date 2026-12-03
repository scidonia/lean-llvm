#!/usr/bin/env bash
# native-tape-ir.sh -- capture the scored native lane as LLVM IR, then build
# the archive from the pinned IR without compiling any C.
#
#   nix develop -c bash probes/bench/native-tape-ir.sh capture
#   nix develop -c bash probes/bench/native-tape-ir.sh build            # latest capture
#   nix develop -c bash probes/bench/native-tape-ir.sh build --capture <dir>
#
# Both modes run the scored lane exactly as `probes/bench/native-tape.sh`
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
# Generated files live under `.lake/`, which is ignored; nothing is written to
# tracked source.
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base=$repo/.lake/build/native-tape-ir
wrap=$here/native-tape-ir-wrap.sh
real_cc=${NATIVE_TAPE_IR_REAL_CC:-clang}

usage() { sed -n '2,36p' "$0"; }

mode=${1:-}
case "$mode" in
  capture|build) shift ;;
  -h|--help|"") usage; exit 0 ;;
  *) printf 'SETUP: unknown mode %s\n' "$mode" >&2; exit 2 ;;
esac

capture_dir=""
while [ $# -gt 0 ]; do
  case "$1" in
    --capture) capture_dir=${2:-}; shift 2 ;;
    --capture=*) capture_dir=${1#*=}; shift ;;
    *) printf 'SETUP: unknown argument %s\n' "$1" >&2; exit 2 ;;
  esac
done

command -v "$real_cc" >/dev/null 2>&1 ||
  { printf 'SETUP: no %s on PATH; run this under nix develop\n' "$real_cc" >&2; exit 2; }
[ -x "$wrap" ] || { printf 'SETUP: absent wrapper: %s\n' "$wrap" >&2; exit 2; }

ccver=$("$real_cc" --version | head -1)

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
esac
