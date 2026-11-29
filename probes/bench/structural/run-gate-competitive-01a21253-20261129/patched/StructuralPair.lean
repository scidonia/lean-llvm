/-
The paired competitive instrument: arm A (the Lean native tape) and arm B (the
simdjson adapter behind `StructuralArmB`), in one process on one core.

Building this exe requires the adapter lane's `leanllvm_json_simdjson_summary`
and `leanllvm_json_simdjson_parse_only` symbols; `structural-bench.sh --arm-b`
passes the archive that defines them.  The arm-A-only instrument is
`StructuralBench.lean`.
-/
import LeanLLVM.JSON.StructuralArmA
import LeanLLVM.JSON.StructuralArmB

namespace LeanLLVM.JSON.StructuralPair

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralDriver
open LeanLLVM.JSON.StructuralArmB

/-- One adapter summary call, as an IO action, returning the 32-byte result
object.  Two calls are two executions. -/
@[noinline] def armBBuffer (doc : ByteArray) : IO ByteArray :=
  pure (simdjsonSummaryRun doc)

def armB : Arm where
  name := "B-simdjson"
  reuse := "dom-parser+pad-retained"
  summaryCore := fun doc => do
    match simdjsonSummary doc with
    | .ok s => pure (.ok s)
    | .error e => pure (.error e)
  parseOnlyCore := fun doc => do
    match simdjsonParseOnly doc with
    | .ok v => pure (.ok v)
    | .error e => pure (.error e)
  freshAddr := fun doc => do
    let b1 ← armBBuffer doc
    let b2 ← armBBuffer doc
    pure (byteArrayAddr b1, byteArrayAddr b2)

end LeanLLVM.JSON.StructuralPair

open LeanLLVM.JSON.StructuralArmA
open LeanLLVM.JSON.StructuralPair
open LeanLLVM.JSON.StructuralDriver

def main (args : List String) : IO UInt32 := do
  -- The gate alternates which arm runs first between paired rounds, so the
  -- order is a property of the round, not of the build. It is read once, here,
  -- before any document is loaded or timed: neither arm's core changes.
  let order ← IO.getEnv "STRUCTURAL_ORDER"
  match order with
  | some "ba" => runMain [armB, armA] args
  | _ => runMain [armA, armB] args
