/-
The staging gate's refusals, assembled.

`RefusalsArm1`, `RefusalsArm2` and `RefusalsArm3` prove the three conjuncts of
the frozen `staging_gate_refusalsStatement` — the input bound, the byte-order
mark and the `malloc` failure — each against the same base module.  This module
binds them into the single `staging_gate_refusals` theorem and pins its axiom
footprint.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm1
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm2
import LeanLLVM.JSON.Refinement.JsonTapeStaging.RefusalsArm3

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonS1MasksSteps
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonB8Steps
open LeanLLVM.Refinement.JsonEscapeIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonPipelineIR (firstFunction parsedDeclCount callTargets
  allocaTypes)

/-- The gate's refusal arms: the input bound, the byte-order mark, and the
`malloc` failure. -/
theorem staging_gate_refusals (l : Limits) (bs : List UInt8) {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64) (hbslt : bs.length < 2 ^ 64) :
    -- inputTooLong: status 2, offset n
    ((bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
      ∃ M' : Mem,
        runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 2))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 2 0 0 0 bs.length 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)]) ∧
    -- the byte-order mark: status 1, reason 16, offset 0
    (¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
     bs.length ≥ 3 → bs[0]? = some 0xEF → bs[1]? = some 0xBB → bs[2]? = some 0xBF →
      ∃ M' : Mem,
        runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 1))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 1 16 0 0 0 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)]) ∧
    -- the malloc failure: status 5, every other word zero
    (¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
     ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧ bs[2]? = some 0xBF) →
      ∃ M' : Mem,
        runFuel (stageCallsNull fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 5))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 5 0 0 0 0 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)])
  := by
  exact ⟨staging_gate_refusals_arm1 l bs hpre hmaxlt hbslt,
    staging_gate_refusals_arm2 l bs hpre hmaxlt hbslt,
    staging_gate_refusals_arm3 l bs hpre hmaxlt hbslt⟩

example : staging_gate_refusalsStatement := staging_gate_refusals

#print axioms staging_gate_refusals

end LeanLLVM.Refinement.JsonTapeStaging
