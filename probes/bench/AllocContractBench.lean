/-
The output-contract instrument: arm A, the three ownership variants and arm B
in one process, plus the attribution bracket.

    A   `leanllvm_json_tape` behind the shipped adapter: a fresh `n`-word
        ByteArray per call.
    V1  `leanllvm_json_tape_v1`: one retained buffer, shared until the next call.
    V2  `leanllvm_json_tape_v2`: a caller-owned buffer.
    V3  `leanllvm_json_tape_v3`: a session arena folded in C.
    B   simdjson behind its adapter.

`--mode bracket` times the shipped adapter's pieces as separate Lean calls:
`nop` (the crossing and an empty return), `alloc` (the output allocation alone),
`hdr` (the allocation plus the adapter's header and size), `copy` (the
allocation plus a copy of a real tape's bytes), and the A and V1 parse-only
entry points in the same process.  Each is one arm in the same collector, so the
pieces are differences of measured calls, not an inferred remainder.

The competitive modes (`check`, `self-check`, `bench`, `shapes`, `small`,
`reject`) are `StructuralDriver`'s; the arm order reverses when
`STRUCTURAL_ORDER=ba`, once, before any document is loaded.
-/
import LeanLLVM.JSON.StructuralArmA
import LeanLLVM.JSON.StructuralArmB
import LeanLLVM.JSON.StructuralVariants
import LeanLLVM.JSON.StructuralCorpus

namespace LeanLLVM.JSON.AllocContractBench

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralDriver
open LeanLLVM.JSON.StructuralArmA
open LeanLLVM.JSON.StructuralArmB
open LeanLLVM.JSON.StructuralVariants
open LeanLLVM.JSON.StructuralCorpus

/-- The five arms, in the order A, V1, V2, V3, B. -/
def arms : List Arm := [armA, armV1, armV2, armV3, armB]

/-- The ten priority documents: the six heldout documents and the four
generated one-MiB shapes. -/
def bracketDocs (o : Opts) : IO (Array (String × String × ByteArray)) := do
  let held ←
    if o.corpus.isSome && o.manifest.isSome then do
      let ds ← loadAll { o with set := some "heldout" }
      pure (ds.map (fun (r, d) => (r.file, r.set, d)))
    else
      pure #[]
  let shs := shapes.toArray.map (fun (n, d) => ("shape/" ++ n, "shape", d))
  pure (held ++ shs)

/-- One timed force value: the action's result consumed as a `Nat` so no call is
elided. -/
@[noinline] def forceNat (act : ByteArray → IO Nat) (doc : ByteArray) :
    IO (Except String Nat) := do
  pure (.ok (← act doc))

/-- Time one attribution arm over one document and print its sample. -/
def bracketArm (run name set : String) (armName : String)
    (act : ByteArray → IO Nat) (doc : ByteArray) (reps : Nat) : IO Unit := do
  let _ ← act doc
  let (ts, consumed) ← collectParseOnly (timedParseOnly (forceNat act)) reps doc
  let st := statOf ts
  IO.println s!"BRACKET run={run} doc={name} set={set} arm={armName} n={st.n} median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} consumed={consumed}"

def runBracket (o : Opts) : IO UInt32 := do
  let docs ← bracketDocs o
  let reverse ←
    match ← IO.getEnv "STRUCTURAL_ORDER" with
    | some "ba" => pure true
    | _ => pure false
  let reps := o.reps
  for (name, set, doc) in docs do
    -- A real tape for the copy arm's source, produced outside every clock.
    let src := nativeTapeRun doc Limits.default.maxInput.toUInt64
      Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
    let acts : List (String × (ByteArray → IO Nat)) :=
      [ ("nop", fun d => do pure (allocNop d).size),
        ("alloc", fun d => do pure (allocRaw d).size),
        ("hdr", fun d => do pure (allocHdr d).size),
        ("copy", fun d => do pure (allocCopy d src).size),
        ("A", fun d => do
          pure (nativeTapeRun d Limits.default.maxInput.toUInt64
            Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64).size),
        ("V1", fun d => do
          let r := v1Run d Limits.default.maxInput.toUInt64
            Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
          pure ((v1View d r).size + packedCount r)) ]
    let acts := if reverse then acts.reverse else acts
    for (armName, act) in acts do
      bracketArm o.run name set armName act doc reps
  pure 0

end LeanLLVM.JSON.AllocContractBench

open LeanLLVM.JSON.StructuralDriver
open LeanLLVM.JSON.AllocContractBench

def main (args : List String) : IO UInt32 := do
  let o := parseArgs args
  if o.mode == "bracket" then
    runBracket o
  else
    -- The order is a property of the round, read once before any document is
    -- loaded: the arms themselves are unchanged.
    match ← IO.getEnv "STRUCTURAL_ORDER" with
    | some "ba" => runMain arms.reverse args
    | _ => runMain arms args
