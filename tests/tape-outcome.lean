/-
The producer's two outcomes, checked at the kernel.

`fuelSufficient` says the bounded run is not the out-of-fuel word;
`modelRefusalStatus` says every refusal the model constructs carries a non-zero
status.  The checks here pin both at their public interfaces, show the fallback
is still the zero-fuel word (so the separation is not vacuous), and exercise the
gate, the grammar and the body branch on closed documents.  The body rows are
the branch `JsonTapeProducer` left unsplit: a refusal propagated out of
`walkBody` is the walk's own word, not the fuel's.

Elaborated by `nix develop -c lake env lean tests/tape-outcome.lean`.  A `#guard`
that does not hold stops elaboration with a nonzero exit status.
-/
import LeanLLVM.JSON.Refinement.JsonTapeOutcome

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.JSON.Refinement

namespace TapeOutcomeScenario

/-! ### The interfaces -/

#check @fuelSufficient
#check @walkRun_ne_fuelFallback
#check @walkBody_error_status
#check @walkBody_error_reason_ne_zero
#check @step_halt_ne_fuelFallback
#check @step_halt_refused_status
#check @modelRefusalStatus

/-- info: 'LeanLLVM.Refinement.fuelSufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fuelSufficient

/-- info: 'LeanLLVM.Refinement.walkRun_ne_fuelFallback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walkRun_ne_fuelFallback

/-- info: 'LeanLLVM.Refinement.step_halt_ne_fuelFallback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_halt_ne_fuelFallback

/-- info: 'LeanLLVM.JSON.Refinement.step_halt_refused_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_halt_refused_status

/-- info: 'LeanLLVM.JSON.Refinement.modelRefusalStatus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms modelRefusalStatus

/-! ### The fallback is the zero-fuel word -/

#guard decide
  (walkGo Limits.default [] [] [] false 0 0 .value {} = fuelFallback)

/-! ### The gate's refusals -/

-- A byte-order mark is the gate's refusal, and its status is the invalid one.
#guard (match producer Limits.default [0xEF, 0xBB, 0xBF] with
        | .refused r => r.status != 0 && r.reason == rByteOrderMark
        | .ok _ => false)
#guard decide (producer Limits.default [0xEF, 0xBB, 0xBF] ≠ fuelFallback)

/-! ### The walk's refusals -/

-- `[1]` is accepted; its word is not the fallback.
#guard (match producer Limits.default [0x5B, 0x31, 0x5D] with
        | .ok _ => true | .refused _ => false)
#guard decide (producer Limits.default [0x5B, 0x31, 0x5D] ≠ fuelFallback)

-- Five opening brackets: refused at the fuel bound by the walk's own word, not
-- by running out.
#guard (match producer Limits.default [0x5B, 0x5B, 0x5B, 0x5B, 0x5B] with
        | .refused r => r.status != 0 && decide (POut.refused r ≠ fuelFallback)
        | .ok _ => false)

-- The accepted ladder at the bound, `[[[[1]]]]`.
#guard (match producer Limits.default
          [0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D] with
        | .ok _ => true | .refused _ => false)

/-! ### The body branch's refusals -/

-- `"\uD800"`: a lone surrogate, refused by the decoded-body scan with the
-- body's reason word, propagated through `walkBody` and `step`.
#guard (match producer Limits.default
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22] with
        | .refused r => r.status != 0 && r.reason == rUnpairedSurrogate
        | .ok _ => false)
#guard decide
  (producer Limits.default
    [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22] ≠ fuelFallback)

-- `"\uFDD0"`: a noncharacter, the same branch's other reason word.
#guard (match producer Limits.default
          [0x22, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22] with
        | .refused r => r.status != 0 && r.reason == rNoncharacter
        | .ok _ => false)

end TapeOutcomeScenario
