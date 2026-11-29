#!/usr/bin/env bash
# The import boundary of the generic refinement layer.
#
# The generic layer takes parameters; the JSON development supplies them.  In
# module terms that is one claim, checked against the actual Lean `import`
# declarations:
#
#   no module directly under `LeanLLVM/Refinement/` imports `LeanLLVM.JSON`,
#   directly or through any local module it reaches.
#
# The layer is generic by file position: `LeanLLVM/Refinement/` holds the
# abstractions (`Relation`, `ModuleRefinement`, `LoopFuel`, `BitLanes`,
# `BlockSemantics`, `BlockEval`, `PathTransport`, …) and `LeanLLVM/JSON/`
# holds the JSON development, the refinement instances included.  A generic
# module that names `LeanLLVM.JSON` is therefore an inversion, whether it names
# it on its own import line or reaches it through a helper.
#
# Both claims are filters over the module names an `import` line declares.  The
# direct filter is run on a planted import before any absence is asserted, and
# the transitive walk is run on a planted two-node chain before it is trusted;
# a filter that matches nothing cannot pass as an absence.
#
# Usage: bash tests/refinement-boundary.sh
set -euo pipefail
cd "$(dirname "$0")/.."

fail=0
report() { printf 'FAIL: %s\n' "$*" >&2; fail=1; }

# Print the module names of a file's Lean `import` declarations.  Block and line
# comments are removed first, and only lines of the form `import M ...` are
# taken, so a commented-out or quoted mention is not an import.  Several modules
# may be listed on one line.
imports_of() {
  awk '
    BEGIN { inblock = 0 }
    {
      line = $0; out = ""; i = 1; n = length(line)
      while (i <= n) {
        two = substr(line, i, 2)
        if (inblock) {
          if (two == "-/") { inblock = 0; i += 2 } else { i += 1 }
          continue
        }
        if (two == "/-") { inblock = 1; i += 2; continue }
        if (two == "--") { break }
        out = out substr(line, i, 1)
        i += 1
      }
      if (out ~ /^[ \t]*import[ \t]+[^ \t]/) {
        sub(/^[ \t]*import[ \t]+/, "", out); sub(/[ \t]+$/, "", out)
        nf = split(out, mods, /[ \t]+/)
        for (k = 1; k <= nf; k++) print mods[k]
      }
    }
  ' "$@"
}

# --- the detectors -----------------------------------------------------------
# Each reads module names on stdin, one per line, and prints what it selects.

# A module of the JSON development: the core grammar, the tape, or an instance
# under `LeanLLVM.JSON.Refinement`.
json_hits() { grep -E '^LeanLLVM\.JSON(\.|$)' || true; }

# An import that still names a JSON module at its pre-split address under the
# refinement directory.
old_path_hits() {
  grep -E '^LeanLLVM\.Refinement\.(Json|PipelineBody|PipelineDischarge|QuoteDerive)' || true
}

# The local modules a file at `$root` reaches, following `LeanLLVM.*` imports.
# A module name maps to its file by replacing dots with slashes; a name with no
# file under the root is an external dependency and the walk stops there.
# Prints every `LeanLLVM.JSON*` module reached, transitively included.
transitive_json_hits() {
  local root=$1 start=$2
  local -a queue=("$start")
  local -A seen=()
  local f m p hit=""
  while [ "${#queue[@]}" -gt 0 ]; do
    f=${queue[0]}; queue=("${queue[@]:1}")
    [ -n "${seen[$f]:-}" ] && continue
    seen[$f]=1
    while read -r m; do
      [ -z "$m" ] && continue
      case "$m" in
        LeanLLVM.JSON|LeanLLVM.JSON.*) hit="$hit $m"; continue ;;
      esac
      case "$m" in
        LeanLLVM.*)
          p="$root/${m//./\/}.lean"
          [ -f "$p" ] && queue+=("$p")
          ;;
      esac
    done < <(imports_of "$f")
  done
  printf '%s' "$hit"
}

mapfile -t generic_files < <(find LeanLLVM/Refinement -maxdepth 1 -type f -name '*.lean' | sort)
if [ "${#generic_files[@]}" -eq 0 ]; then
  report "no generic refinement modules found under LeanLLVM/Refinement"
fi

echo "generic refinement modules:"
for f in "${generic_files[@]}"; do printf '  %s\n' "$f"; done

# --- positive controls, before any absence assertion ------------------------
tmp=$(mktemp)
tmproot=$(mktemp -d)
trap 'rm -f "$tmp"; rm -rf "$tmproot"' EXIT

printf 'import LeanLLVM.JSON.Refinement.JsonSeam\n' > "$tmp"
hits=$(imports_of "$tmp" | json_hits | tr '\n' ' ')
[ -n "${hits// /}" ] \
  || report "control: the JSON detector missed a planted 'import LeanLLVM.JSON.Refinement.JsonSeam'"
echo "control: JSON detector catches a planted 'import LeanLLVM.JSON.Refinement.JsonSeam' (caught:${hits%, })"

printf 'import LeanLLVM.Refinement.LoopFuel\nimport LeanLLVM.Refinement.BlockSemantics\nimport LeanLLVM.Semantics\n' > "$tmp"
hits=$(imports_of "$tmp" | json_hits | tr '\n' ' ')
[ -z "${hits// /}" ] \
  || report "control: the JSON detector flagged a generic import (${hits%, })"
echo "control: JSON detector passes generic imports"

printf 'import LeanLLVM.Refinement.JsonSeam\n' > "$tmp"
hits=$(imports_of "$tmp" | old_path_hits | tr '\n' ' ')
[ -n "${hits// /}" ] \
  || report "control: the old-path detector missed a planted 'import LeanLLVM.Refinement.JsonSeam'"
echo "control: old-path detector catches a planted 'import LeanLLVM.Refinement.JsonSeam'"

# The transitive walk, on a planted chain: a generic-looking module reaches a
# helper, which reaches the JSON development.  The helper is not itself a file
# under `LeanLLVM/Refinement/`, so only the walk can see the second edge.
mkdir -p "$tmproot/LeanLLVM/Refinement" "$tmproot/LeanLLVM/Helper"
printf 'import LeanLLVM.Helper.Bridge\n' > "$tmproot/LeanLLVM/Refinement/Entry.lean"
printf 'import LeanLLVM.JSON.Refinement.JsonSeam\n' > "$tmproot/LeanLLVM/Helper/Bridge.lean"
hits=$(transitive_json_hits "$tmproot" "$tmproot/LeanLLVM/Refinement/Entry.lean" | tr '\n' ' ')
[ -n "${hits// /}" ] \
  || report "control: the transitive walk missed a planted chain Entry -> Bridge -> LeanLLVM.JSON.Refinement.JsonSeam"
echo "control: transitive walk catches a planted two-node chain to JSON (caught:${hits%, })"
mkdir -p "$tmproot/Clean/Refinement" "$tmproot/Clean/Helper"
printf 'import LeanLLVM.Helper.Plain\n' > "$tmproot/Clean/Refinement/Entry.lean"
printf 'import LeanLLVM.Semantics\n' > "$tmproot/Clean/Helper/Plain.lean"
hits=$(transitive_json_hits "$tmproot/Clean" "$tmproot/Clean/Refinement/Entry.lean" | tr '\n' ' ')
[ -z "${hits// /}" ] \
  || report "control: the transitive walk flagged a JSON-free chain (${hits%, })"
echo "control: transitive walk passes a JSON-free chain"

# --- 1. no direct JSON import from a generic module -------------------------
for f in "${generic_files[@]}"; do
  bad=$(imports_of "$f" | json_hits | tr '\n' ' ')
  [ -z "${bad// /}" ] || report "$f imports $bad"
done

# --- 2. no generic module reaches JSON transitively -------------------------
for f in "${generic_files[@]}"; do
  bad=$(transitive_json_hits . "$f" | tr '\n' ' ')
  [ -z "${bad// /}" ] || report "$f reaches $bad"
done

# --- 3. the move left no old-path import anywhere ---------------------------
mapfile -t all_lean < <(
  find . -path ./.lake -prune -o -path ./.git -prune -o -path ./reference -prune \
    -o -type f -name '*.lean' -print | sort
)
for f in "${all_lean[@]}"; do
  bad=$(imports_of "$f" | old_path_hits | tr '\n' ' ')
  [ -z "${bad// /}" ] || report "$f still imports the pre-split address $bad"
done

if [ "$fail" -ne 0 ]; then
  echo "boundary check failed" >&2
  exit 1
fi
echo "boundary check passed"
