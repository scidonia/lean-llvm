#!/usr/bin/env bash
# Pin the direct-IR installation's behaviour: D1 green install, D2 alignment,
# D3 provenance.
#
#   nix develop -c bash probes/install/direct-ir/contract.sh
#
# D1  `build.sh --both` builds the C and IR arms from one module, both `--suite`
#     runs are byte-identical at `total=4 agree=4 diagnostic=0 behaviour=0`,
#     and the IR object is reproducible across independent compilations.
# D3  `build.sh --both --ir-object <C object>` refuses the archive that does not
#     carry `s1_masks.direct.o`: exit 1 with
#     `provenance: the IR archive does not carry s1_masks.direct.o`, while the
#     two arms' `--suite` rows stay byte-identical and green.
# D2  The module with the captured loads' `align 1` removed compiles, and the
#     ABI probe faults at offset 1 (SIGSEGV, exit 139).  The committed module,
#     with `align 1` restored, returns rows byte-identical to the C object's
#     over the full `--arms` set (688136 rows).
#
# Both the green and the red observation are produced in one run.  Commands and
# their output are written as observed to `contract-record.txt` beside this
# script; the run exits 0 only when every expected observation holds.
set -uo pipefail
export LC_ALL=C
ulimit -c 0 2>/dev/null || true

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=${OUT:-/tmp/p10-direct-ir-contract}
record=$here/contract-record.txt
logs=$out/logs

if ! command -v clang >/dev/null 2>&1 || ! command -v lean >/dev/null 2>&1; then
  printf 'contract: run under the dev shell: nix develop -c bash %s\n' "$0" >&2
  exit 2
fi

rm -rf "$out"
mkdir -p "$logs"
: >"$record"

checks=0
failures=0
last_rc=
last_out=

log() { printf '%s\n' "$*" | tee -a "$record"; }
log_stream() { local line; while IFS= read -r line || [ -n "$line" ]; do log "    $line"; done; }
log_file() { log_stream <"$1"; }

ok() { checks=$((checks + 1)); log "PASS: $*"; }
bad() { failures=$((failures + 1)); log "FAIL: $*"; }

check_rc() {
  if [ "$last_rc" = "$2" ]; then ok "$1: exit $last_rc"; else bad "$1: exit $last_rc, want $2"; fi
}
check_eq() {
  if [ "$2" = "$3" ]; then ok "$1 = $2"; else bad "$1: '$2' is not '$3'"; fi
}
check_pair() { # name a b; both operands must be non-empty
  if [ -z "$2" ] || [ -z "$3" ]; then
    bad "$1: empty operand ('$2' / '$3')"
  else
    check_eq "$1" "$2" "$3"
  fi
}
check_file() {
  if [ -f "$2" ]; then ok "$1: $2"; else bad "$1: absent $2"; fi
}

run_dump() { # label command...
  local label=$1
  shift
  local f=$logs/$label.log
  log "\$ $*"
  set +e
  "$@" >"$f" 2>&1
  last_rc=$?
  set +e
  log "[exit $last_rc]"
  log_file "$f"
  last_out=$f
}

run_quiet() { # label command...
  local label=$1
  shift
  local f=$logs/$label.log
  log "\$ $*"
  set +e
  "$@" >"$f" 2>&1
  last_rc=$?
  set +e
  log "[exit $last_rc]"
  last_out=$f
}

mget() { # key file
  sed -n "s/^$1=//p" "$2" 2>/dev/null | head -1
}

log "schema=leanllvm-direct-ir-contract-record-v1"
log "record_scope=commands and output as observed; machine paths, user names and process IDs are retained, not sanitised"
log "repo=$repo"
log "git_head=$(git -C "$repo" rev-parse HEAD)"
log "git_status:"
git -C "$repo" status --porcelain | log_stream
log "revision_scope=probe paths untracked at this revision; the record is reproducible from the working tree, not from committed history alone"
log "contract_script_sha256=$(sha256sum "$here/contract.sh" | cut -d' ' -f1)"
log "probe_source_sha256=$(sha256sum "$here/unaligned_probe.c" | cut -d' ' -f1)"
log "selection_sha256=$(sha256sum "$here/selection.env" | cut -d' ' -f1)"
log "module_sha256=$(sha256sum "$here/s1_masks.direct.ll" | cut -d' ' -f1)"
log "lean=$(lean --version 2>/dev/null | head -1)"
log "clang=$(clang --version 2>/dev/null | head -1)"
log "leanc=$(leanc --version 2>/dev/null | head -1)"
log "out=$out"

# ---------------------------------------------------------------------------
# D1: the green install
# ---------------------------------------------------------------------------
log ""
log "== D1: build.sh --both =="
green=$out/green
run_dump d1-build env OUT="$green" bash "$here/build.sh" --both
check_rc D1-build 0

manifest=$green/manifest.env
check_file D1-manifest "$manifest"
if [ -f "$manifest" ]; then
  log "--- $manifest ---"
  log_file "$manifest"
  check_eq D1-schema "$(mget schema "$manifest")" "leanllvm-direct-ir-manifest-v1"
  check_eq D1-selection-sha "$(mget selection_sha256 "$manifest")" "$(sha256sum "$here/selection.env" | cut -d' ' -f1)"
  check_eq D1-base "$(mget base_revision "$manifest")" "a902d52"
  module_sha=$(sha256sum "$here/s1_masks.direct.ll" | cut -d' ' -f1)
  check_eq D1-module "$(mget module_sha256 "$manifest")" "$module_sha"
  check_eq D1-suite-c "$(mget suite_c "$manifest")" "total=4 agree=4 diagnostic=0 behaviour=0"
  check_eq D1-suite-ir "$(mget suite_ir "$manifest")" "total=4 agree=4 diagnostic=0 behaviour=0"
  check_eq D1-ir-object-rebuild "$(mget ir_object_sha256 "$manifest")" \
    "$(mget ir_object_rebuild_sha256 "$manifest")"
  check_pair D1-exe-c-relink "$(mget exe_c_1_sha256 "$manifest")" \
    "$(mget exe_c_2_sha256 "$manifest")"
  check_pair D1-exe-ir-relink "$(mget exe_ir_1_sha256 "$manifest")" \
    "$(mget exe_ir_2_sha256 "$manifest")"
  check_eq D1-symbol-address "$(mget symbol_addresses_equal "$manifest")" "1"
  check_pair D1-symbol-size "$(mget symbol_c_size "$manifest")" "$(mget symbol_ir_size "$manifest")"
  check_eq D1-object-body "$(mget body_c_object_sha256 "$manifest")" \
    "$(mget body_ir_object_sha256 "$manifest")"
  check_eq D1-exe-body "$(mget body_c_exe_sha256 "$manifest")" \
    "$(mget body_ir_exe_sha256 "$manifest")"
  check_eq D1-emission-roundtrip "$(mget emission_roundtrip_equals_c_object "$manifest")" "1"
fi

if cmp -s "$green/gate/c-suite.txt" "$green/gate/ir-suite.txt"; then
  ok "D1-suite-rows byte-identical"
else
  bad "D1-suite-rows differ"
fi
check_eq D1-suite-c-rows "$(grep '^total=' "$green/gate/c-suite.txt" | tail -1)" \
  "total=4 agree=4 diagnostic=0 behaviour=0"
check_eq D1-suite-ir-rows "$(grep '^total=' "$green/gate/ir-suite.txt" | tail -1)" \
  "total=4 agree=4 diagnostic=0 behaviour=0"

if ar t "$green/c/libnative_tape.a" | grep -qx 's1_masks.direct.o'; then
  bad "D1-c-archive carries s1_masks.direct.o"
else
  ok "D1-c-archive does not carry s1_masks.direct.o"
fi
if ar t "$green/ir/libnative_tape.a" | grep -qx 's1_masks.direct.o'; then
  ok "D1-ir-archive carries s1_masks.direct.o"
else
  bad "D1-ir-archive lacks s1_masks.direct.o"
fi
if ar t "$green/ir/libnative_tape.a" | grep -qx 's1_block.o'; then
  bad "D1-ir-archive still carries s1_block.o"
else
  ok "D1-ir-archive does not carry s1_block.o"
fi

# Independent reproducibility: compile the committed module twice through
# --object-only and compare the two objects, and the manifest's own rebuild.
run_dump d1-object-a env OUT="$green" bash "$here/build.sh" --object-only \
  --object-out "$green/repro/a/s1_masks.direct.o"
check_rc D1-object-a 0
run_dump d1-object-b env OUT="$green" bash "$here/build.sh" --object-only \
  --object-out "$green/repro/b/s1_masks.direct.o"
check_rc D1-object-b 0
if cmp -s "$green/repro/a/s1_masks.direct.o" "$green/repro/b/s1_masks.direct.o"; then
  ok "D1-ir-object reproducible across independent --object-only builds"
else
  bad "D1-ir-object differs across independent --object-only builds"
fi
check_eq D1-ir-object-sha "$(sha256sum "$green/repro/a/s1_masks.direct.o" | cut -d' ' -f1)" \
  "$(mget ir_object_sha256 "$manifest")"

# ---------------------------------------------------------------------------
# D3: the provenance cut
# ---------------------------------------------------------------------------
log ""
log "== D3: build.sh --both --ir-object <C object> =="
red=$out/red
run_dump d3-cut env OUT="$red" bash "$here/build.sh" --both \
  --ir-object "$green/c/s1_block.o"
check_rc D3-cut 1

message='build: FAIL: provenance: the IR archive does not carry s1_masks.direct.o'
if [ "$(grep -Fxc -- "$message" "$logs/d3-cut.log")" = 1 ]; then
  ok "D3-cut refusal: $message"
else
  bad "D3-cut refusal line absent or repeated: $message"
fi
if grep -Fq 'both arms built and asserted' "$logs/d3-cut.log"; then
  bad "D3-cut reached the green ending"
else
  ok "D3-cut stopped before the green ending"
fi

if ar t "$red/ir/libnative_tape.a" | grep -qx 's1_masks.direct.o'; then
  bad "D3-cut IR archive carries s1_masks.direct.o"
else
  ok "D3-cut IR archive lacks s1_masks.direct.o"
fi
if ar t "$red/ir/libnative_tape.a" | grep -qx 's1_block.o'; then
  ok "D3-cut IR archive carries the substituted s1_block.o"
else
  bad "D3-cut IR archive lacks the substituted s1_block.o"
fi

# The refusal must not change behaviour: both linked arms still agree.
run_quiet d3-suite-c "$red/c/exe.1" --suite
check_rc D3-suite-c 0
run_quiet d3-suite-ir "$red/ir/exe.1" --suite
check_rc D3-suite-ir 0
if cmp -s "$logs/d3-suite-c.log" "$logs/d3-suite-ir.log"; then
  ok "D3-cut suite rows byte-identical between the arms"
else
  bad "D3-cut suite rows differ between the arms"
fi
check_eq D3-cut-totals "$(grep '^total=' "$logs/d3-suite-c.log" | tail -1)" \
  "total=4 agree=4 diagnostic=0 behaviour=0"

# ---------------------------------------------------------------------------
# D2: the alignment probe
# ---------------------------------------------------------------------------
log ""
log "== D2: unaligned call at offset 1 =="
align=$out/align
mkdir -p "$align"
module=$here/s1_masks.direct.ll
fixture=$repo/probes/install/ir/json-s1-masks.candidate.ll
cut_o=$align/json-s1-masks.candidate.o
restored_o=$green/ir/s1_masks.direct.o
c_o=$green/c/s1_block.o

# The cut is the committed fixture as-is: the loads carry no alignment field,
# which is the captured form the module restores `align 1` to.
check_file D2-fixture "$fixture"
check_eq D2-fixture-align-tokens "$(grep -c ', align 1' "$fixture")" "0"
check_eq D2-module-align-tokens "$(grep -c ', align 1' "$module")" "2"

ir_compile=$(sed -n 's/^ir_compile=//p' "$here/selection.env")
run_dump d2-cut-object bash -c "cd '$repo' && $ir_compile '$fixture' -o '$cut_o'"
check_rc D2-cut-object 0
check_file D2-restored-object "$restored_o"
check_file D2-c-object "$c_o"
if [ -f "$cut_o" ] && [ -f "$restored_o" ]; then
  if [ "$(sha256sum "$cut_o" | cut -d' ' -f1)" != "$(sha256sum "$restored_o" | cut -d' ' -f1)" ]; then
    ok "D2-cut object differs from the restored object"
  else
    bad "D2-cut object equals the restored object"
  fi
fi

probe_cc=(clang -O2 -march=x86-64-v3 -mpclmul -std=gnu11 "$here/unaligned_probe.c")
run_dump d2-link-cut "${probe_cc[@]}" "$cut_o" -o "$align/probe-cut"
check_rc D2-link-cut 0
run_dump d2-link-restored "${probe_cc[@]}" "$restored_o" -o "$align/probe-restored"
check_rc D2-link-restored 0
run_dump d2-link-c "${probe_cc[@]}" "$c_o" -o "$align/probe-c"
check_rc D2-link-c 0

run_quiet d2-cut-run "$align/probe-cut" --arms
check_rc D2-cut-run 139
check_eq D2-cut-rows "$(wc -l <"$logs/d2-cut-run.log")" "0"

run_quiet d2-restored-run "$align/probe-restored" --arms
check_rc D2-restored-run 0
run_quiet d2-c-run "$align/probe-c" --arms
check_rc D2-c-run 0
check_eq D2-restored-rows "$(wc -l <"$logs/d2-restored-run.log")" "688136"
check_eq D2-c-rows "$(wc -l <"$logs/d2-c-run.log")" "688136"
if cmp -s "$logs/d2-restored-run.log" "$logs/d2-c-run.log"; then
  ok "D2-restored rows byte-identical to the C object over all --arms rows"
else
  bad "D2-restored rows differ from the C object"
fi

# ---------------------------------------------------------------------------
log ""
if [ "$failures" -eq 0 ]; then
  log "contract: PASS ($checks checks; D1 green, D3 provenance red, D2 alignment all observed)"
  exit 0
fi
log "contract: FAIL ($failures failed of $((checks + failures)) checks)"
exit 1
