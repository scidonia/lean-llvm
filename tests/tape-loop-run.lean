/-
The loop-run induction's per-arm bundle, arm by arm.

`JsonTapeValidateLoopRun` proves the induction that turns `FlatValidateBodyArms`
into `FlatValidateBodyArmsObligation`, and proves the bundle's six fields.  An
interface whose hypotheses no reachable state satisfies would be vacuous, so
this file exhibits one for each field:

* a `while.body` head, produced by the pinned entry block's step from the
  caller's staging — not merely a state that satisfies `FlatValidateBodyHead`;
* its `FlatValidateBodyArmHyps` (the body and position-list reads, the list
  contract, the widths and the region apartness);
* its `flatValidateBodyArmAt` class, one of the bundle's six.

The six witnesses are the body module's own witness family: `\n`, the joined
pair `\uD800\uDC00`, a control byte, the malformed escape `\q`, the lone high
surrogate `\uD800`, and the noncharacter `\uFDD0`.  Every staging is at
`p = 100`, `xp = 200`, `xj = 300`, `reason = 400`, `off = 500` and `next = 1`,
with the entry cursor `k0 = 0`.

The model laws (`validatePositions_drop_acceptOne` and its companions), the prefix
step, the arm-hypotheses transport, the exit prefix conversion, the past-the-end
exit and the `%inc` tie are exercised at concrete instances below, and
`flatValidateBody_armsObligation_of_steps` is observed as a conditional
implication: the antecedent `FlatValidateBodyArms` is not hypothesis-free.  The
bundle, the obligation, the unconditional refinement, the artifact relation
`FlatValidateBodyArtifact` and the switch record are exercised as closed
instances at the end.

Elaborated by `lake env lean tests/tape-loop-run.lean`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidateLoopRun

set_option autoImplicit false
set_option maxRecDepth 10000

namespace LeanLLVM.Refinement.JsonTapeValidateLoopRun

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonTapeValidateIR
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonTapeValidateBodyIR

/-! ### The staging

The caller's memory for a witness: the body at 100, the position list at 200,
and the cursor word at 300.  `witnessBodyMem` is the body module's, restated
here so this file reads without unfolding the module's private staging
witnesses. -/
def loopWitnessMem (body : List UInt8) (ps : List Nat) : Mem :=
  writeBytes (writeBytes (writeBytes [] 100 body) 200 (positionsBytes 4 ps))
    300 (wordBytes 8 0)

/-- The position list's byte count: `positionsBytes` writes a fixed-width word per
entry. -/
theorem loopPositionsBytes_length (w : Nat) (ps : List Nat) :
    (positionsBytes w ps).length = w * ps.length := by
  unfold positionsBytes
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        natToBytes_length, List.length_cons, ih]
      rw [Nat.mul_succ]
      omega

/-- The two staging reads the arm hypotheses consume: the body at `%p` and the
position list at `%xp`. -/
theorem loopWitnessMem_reads (body : List UInt8) (ps : List Nat)
    (h1 : 100 + body.length ≤ 200) (h2 : 200 + 4 * ps.length ≤ 300) :
    readBytes (loopWitnessMem body ps) 100 body.length = some body ∧
      readBytes (loopWitnessMem body ps) 200 (4 * ps.length) =
        some (positionsBytes 4 ps) := by
  constructor
  · unfold loopWitnessMem
    rw [readBytes_writeBytes_below _ _ body.length 100 300 (by omega)]
    rw [readBytes_writeBytes_below _ _ body.length 100 200 (by omega)]
    exact readBytes_writeBytes_same [] _
  · unfold loopWitnessMem
    rw [readBytes_writeBytes_below _ _ (4 * ps.length) 200 300 (by omega)]
    have hsame : readBytes (writeBytes (writeBytes [] 100 body) 200 (positionsBytes 4 ps))
        200 (positionsBytes 4 ps).length = some (positionsBytes 4 ps) :=
      readBytes_writeBytes_same _ _
    rw [loopPositionsBytes_length] at hsame
    exact hsame

/-- The cursor word the entry block reads. -/
theorem loopWitnessMem_cursor (body : List UInt8) (ps : List Nat) :
    readBytes (loopWitnessMem body ps) 300 8 = some (wordBytes 8 0) := by
  unfold loopWitnessMem
  exact readBytes_writeBytes_same _ _

/-! ### The six arm hypotheses

Each is the 24-conjunct `FlatValidateBodyArmHyps` at the witness staging, with
the two reads from `loopWitnessMem_reads` and the numeric facts decided. -/

theorem loopArmHyps_n : FlatValidateBodyArmHyps (loopWitnessMem [0x5C, 0x6E] [7])
    1 [0x5C, 0x6E] [7] 100 200 300 400 500 7 0 := by
  refine ⟨(loopWitnessMem_reads _ _ (by decide) (by decide)).1,
    (loopWitnessMem_reads _ _ (by decide) (by decide)).2,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨0x5C, by decide, Or.inl rfl⟩

theorem loopArmHyps_pair : FlatValidateBodyArmHyps
    (loopWitnessMem [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
      0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] [0, 6]) 1
    [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
    [0, 6] 100 200 300 400 500 0 0 := by
  refine ⟨(loopWitnessMem_reads _ _ (by decide) (by decide)).1,
    (loopWitnessMem_reads _ _ (by decide) (by decide)).2,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact ⟨0x5C, by decide, Or.inl rfl⟩

theorem loopArmHyps_control : FlatValidateBodyArmHyps (loopWitnessMem [0x01] [7])
    1 [0x01] [7] 100 200 300 400 500 7 0 := by
  refine ⟨(loopWitnessMem_reads _ _ (by decide) (by decide)).1,
    (loopWitnessMem_reads _ _ (by decide) (by decide)).2,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨0x01, by decide, Or.inr (by decide)⟩

theorem loopArmHyps_badEscape : FlatValidateBodyArmHyps
    (loopWitnessMem [0x5C, 0x71] [0]) 1 [0x5C, 0x71] [0] 100 200 300 400 500 0 0 := by
  refine ⟨(loopWitnessMem_reads _ _ (by decide) (by decide)).1,
    (loopWitnessMem_reads _ _ (by decide) (by decide)).2,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨0x5C, by decide, Or.inl rfl⟩

theorem loopArmHyps_surrogate : FlatValidateBodyArmHyps
    (loopWitnessMem [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0]) 1
    [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0] 100 200 300 400 500 0 0 := by
  refine ⟨(loopWitnessMem_reads _ _ (by decide) (by decide)).1,
    (loopWitnessMem_reads _ _ (by decide) (by decide)).2,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨0x5C, by decide, Or.inl rfl⟩

theorem loopArmHyps_noncharacter : FlatValidateBodyArmHyps
    (loopWitnessMem [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0]) 1
    [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0] 100 200 300 400 500 0 0 := by
  refine ⟨(loopWitnessMem_reads _ _ (by decide) (by decide)).1,
    (loopWitnessMem_reads _ _ (by decide) (by decide)).2,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨0x5C, by decide, Or.inl rfl⟩

/-! ### The six classes

Each witness's `flatValidateBodyArmAt` at the head cursor, by evaluation. -/

#guard decide (flatValidateBodyArmAt [0x5C, 0x6E] 7 ([7] : List Nat) =
  some .acceptOne)
#guard decide (flatValidateBodyArmAt
  [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] 0
  ([0, 6] : List Nat) = some .acceptPair)
#guard decide (flatValidateBodyArmAt [0x01] 7 ([7] : List Nat) = some .control)
#guard decide (flatValidateBodyArmAt [0x5C, 0x71] 0 ([0] : List Nat) = some .badEscape)
#guard decide (flatValidateBodyArmAt [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] 0
  ([0] : List Nat) = some .unpairedSurrogate)
#guard decide (flatValidateBodyArmAt [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] 0
  ([0] : List Nat) = some .noncharacter)

/-! ### The reachable heads

Each head is the pinned entry block's step from the caller's staging: the
`step` premise is the transition the bundle's fields start from, so the state is
reachable, not merely a `FlatValidateBodyHead` witness. -/

theorem reachable_acceptOne :
    ∃ s', step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 2), .ptr 200, .ptr 300,
           .int 64 (BitVec.ofNat 64 1), .int 64 (BitVec.ofNat 64 7),
           .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem (loopWitnessMem [0x5C, 0x6E] [7]) 1) 1) = .jump s' ∧
      FlatValidateBodyHead (loopWitnessMem [0x5C, 0x6E] [7]) [0x5C, 0x6E] [7]
        100 200 300 400 500 7 1 0 0 s' ∧
      flatValidateBodyArmAt [0x5C, 0x6E] 7 ([7] : List Nat) = some .acceptOne := by
  obtain ⟨s', hstep, hhead, -⟩ :=
    flatValidateBody_entry (loopWitnessMem [0x5C, 0x6E] [7]) 1 [0x5C, 0x6E] [7]
      100 200 300 400 500 7 0 (loopWitnessMem_cursor _ _) (by decide) (by decide)
      (by unfold RegionsApart; decide) (by decide)
  exact ⟨s', hstep, hhead, by decide⟩

theorem reachable_acceptPair :
    ∃ s', step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 12), .ptr 200, .ptr 300,
           .int 64 (BitVec.ofNat 64 2), .int 64 (BitVec.ofNat 64 0),
           .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem (loopWitnessMem
            [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
            [0, 6]) 1) 1) = .jump s' ∧
      FlatValidateBodyHead (loopWitnessMem
        [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
        [0, 6]) [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43,
        0x30, 0x30] [0, 6] 100 200 300 400 500 0 1 0 0 s' ∧
      flatValidateBodyArmAt
        [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] 0
        ([0, 6] : List Nat) = some .acceptPair := by
  obtain ⟨s', hstep, hhead, -⟩ :=
    flatValidateBody_entry (loopWitnessMem
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
      [0, 6]) 1
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
      [0, 6] 100 200 300 400 500 0 0 (loopWitnessMem_cursor _ _) (by decide)
      (by decide) (by unfold RegionsApart; decide) (by decide)
  exact ⟨s', hstep, hhead, by decide⟩

theorem reachable_control :
    ∃ s', step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 1), .ptr 200, .ptr 300,
           .int 64 (BitVec.ofNat 64 1), .int 64 (BitVec.ofNat 64 7),
           .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem (loopWitnessMem [0x01] [7]) 1) 1) = .jump s' ∧
      FlatValidateBodyHead (loopWitnessMem [0x01] [7]) [0x01] [7]
        100 200 300 400 500 7 1 0 0 s' ∧
      flatValidateBodyArmAt [0x01] 7 ([7] : List Nat) = some .control := by
  obtain ⟨s', hstep, hhead, -⟩ :=
    flatValidateBody_entry (loopWitnessMem [0x01] [7]) 1 [0x01] [7]
      100 200 300 400 500 7 0 (loopWitnessMem_cursor _ _) (by decide) (by decide)
      (by unfold RegionsApart; decide) (by decide)
  exact ⟨s', hstep, hhead, by decide⟩

theorem reachable_badEscape :
    ∃ s', step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 2), .ptr 200, .ptr 300,
           .int 64 (BitVec.ofNat 64 1), .int 64 (BitVec.ofNat 64 0),
           .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem (loopWitnessMem [0x5C, 0x71] [0]) 1) 1) = .jump s' ∧
      FlatValidateBodyHead (loopWitnessMem [0x5C, 0x71] [0]) [0x5C, 0x71] [0]
        100 200 300 400 500 0 1 0 0 s' ∧
      flatValidateBodyArmAt [0x5C, 0x71] 0 ([0] : List Nat) = some .badEscape := by
  obtain ⟨s', hstep, hhead, -⟩ :=
    flatValidateBody_entry (loopWitnessMem [0x5C, 0x71] [0]) 1 [0x5C, 0x71] [0]
      100 200 300 400 500 0 0 (loopWitnessMem_cursor _ _) (by decide) (by decide)
      (by unfold RegionsApart; decide) (by decide)
  exact ⟨s', hstep, hhead, by decide⟩

theorem reachable_unpairedSurrogate :
    ∃ s', step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 6), .ptr 200, .ptr 300,
           .int 64 (BitVec.ofNat 64 1), .int 64 (BitVec.ofNat 64 0),
           .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem
            (loopWitnessMem [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0]) 1) 1) = .jump s' ∧
      FlatValidateBodyHead (loopWitnessMem [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0])
        [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0] 100 200 300 400 500 0 1 0 0 s' ∧
      flatValidateBodyArmAt [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] 0
        ([0] : List Nat) = some .unpairedSurrogate := by
  obtain ⟨s', hstep, hhead, -⟩ :=
    flatValidateBody_entry (loopWitnessMem [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0]) 1
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] [0] 100 200 300 400 500 0 0
      (loopWitnessMem_cursor _ _) (by decide) (by decide)
      (by unfold RegionsApart; decide) (by decide)
  exact ⟨s', hstep, hhead, by decide⟩

theorem reachable_noncharacter :
    ∃ s', step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 6), .ptr 200, .ptr 300,
           .int 64 (BitVec.ofNat 64 1), .int 64 (BitVec.ofNat 64 0),
           .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem
            (loopWitnessMem [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0]) 1) 1) = .jump s' ∧
      FlatValidateBodyHead (loopWitnessMem [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0])
        [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0] 100 200 300 400 500 0 1 0 0 s' ∧
      flatValidateBodyArmAt [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] 0
        ([0] : List Nat) = some .noncharacter := by
  obtain ⟨s', hstep, hhead, -⟩ :=
    flatValidateBody_entry (loopWitnessMem [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0]) 1
      [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] [0] 100 200 300 400 500 0 0
      (loopWitnessMem_cursor _ _) (by decide) (by decide)
      (by unfold RegionsApart; decide) (by decide)
  exact ⟨s', hstep, hhead, by decide⟩

/-! ### The concrete `%inc` tie

The `if.end` block's increment at a concrete cursor: `%k.0267 = 5` binds
`%inc = 6`, the successor the `cleanup131` phi reads. -/

example :
    ∃ s', evalInstr flatValidateCalls
        ((stagedState flatValidateBodyBody [] [] 0).bind "%k.0267"
          (.int 64 (BitVec.ofNat 64 5)))
        (Instr.binop "%inc" BinOp.add 64 (Operand.reg "%k.0267")
          (Operand.imm (Const.int 64 0x0000000000000001#64))) = some s' ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 6)) := by
  refine flatValidateBody_inc_step _ 5 ?_
  simp [State.bind, lookupName_cons_self]


/-! ### The model's accepting steps, at the witnesses -/

example : validatePositions [0x5C, 0x6E] ((List.drop 0 [7]).map fun q => q - 7) =
    validatePositions [0x5C, 0x6E] ((List.drop 1 [7]).map fun q => q - 7) :=
  validatePositions_drop_acceptOne (by decide) (by decide)

example : (validateCursor [0x5C, 0x6E] ((List.drop 0 [7]).map fun q => q - 7)).2 =
    1 + (validateCursor [0x5C, 0x6E] ((List.drop 1 [7]).map fun q => q - 7)).2 :=
  validateCursor_drop_acceptOne (by decide) (by decide)

example : validatePositions
    [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
    ((List.drop 0 [0, 6]).map fun q => q - 0) =
    validatePositions
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
      ((List.drop 2 [0, 6]).map fun q => q - 0) :=
  validatePositions_drop_acceptPair (by decide) (by decide)

example : (validateCursor
    [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
    ((List.drop 0 [0, 6]).map fun q => q - 0)).2 =
    2 + (validateCursor
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
      ((List.drop 2 [0, 6]).map fun q => q - 0)).2 :=
  validateCursor_drop_acceptPair (by decide) (by decide)

/-- The one-entry witness's prefix: the origin advanced by the model's step. -/
example : FlatValidateBodyPrefix [0x5C, 0x6E] [7] 7 0 1 :=
  flatValidateBodyPrefix_step (FlatValidateBodyPrefix.refl _ _ _ _)
    (validatePositions_drop_acceptOne (by decide) (by decide))
    (validateCursor_drop_acceptOne (by decide) (by decide))

/-- The joined-pair hypotheses transported to the second entry's cursor. -/
example : FlatValidateBodyArmHyps (loopWitnessMem [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
    0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] [0, 6]) 1
    [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
    [0, 6] 100 200 300 400 500 0 1 :=
  flatValidateBodyArmHyps_forward loopArmHyps_pair (by decide)

/-! ### A direct `cleanup131` state

The exit the loop reaches is the `cleanup131` handoff.  One staged state serves
the exit-prefix conversion, the past-the-end exit and the `%inc` tie: a
`cleanup131` state at a chosen cursor, with the leaf predecessor and the
registers the block reads. -/
def directCleanupMem : Mem := writeBytes [] 1 (wordBytes 4 0)

/-- The direct `cleanup131` state at cursor `j`: `%inc` and `%k.3` both read `j`,
and the register file is the staged one at `p = 100`, `xp = 200`, `xj = 300`,
`reason = 400`, `off = 500`, `next = 1`. -/
def directCleanupState (psLen pos0 bsLen j : Nat) (pre : String) : State :=
  let s0 : State := stagedState flatValidateBodyBody [] directCleanupMem 5
  let s1 : State := { s0 with pc := "cleanup131", pre := some pre }
  let s2 := s1.bind "%inc" (.int 64 (BitVec.ofNat 64 j))
  let s3 := s2.bind "%k.3" (.int 64 (BitVec.ofNat 64 j))
  let s4 := s3.bind "%nxp" (.int 64 (BitVec.ofNat 64 psLen))
  let s5 := s4.bind "%xj" (.ptr 300)
  let s6 := s5.bind "%p" (.ptr 100)
  let s7 := s6.bind "%xp" (.ptr 200)
  let s8 := s7.bind "%reason" (.ptr 400)
  let s9 := s8.bind "%off" (.ptr 500)
  let s10 := s9.bind "%lo" (.ptr 1)
  let s11 := s10.bind "%pos0" (.int 64 (BitVec.ofNat 64 pos0))
  let s12 := s11.bind "%len" (.int 64 (BitVec.ofNat 64 bsLen))
  s12.bind "%add" (.int 64 (BitVec.ofNat 64 (pos0 + bsLen)))

/-- The direct state satisfies the `cleanup131` head from the leaf predecessor. -/
theorem directCleanupState_head (bs : List UInt8) (ps : List Nat) (pos0 j : Nat)
    (_hps : ps.length < 2 ^ 63) :
    FlatValidateBodyCleanupHead [] bs ps 100 200 300 400 500 pos0 1 0 j
      (directCleanupState ps.length pos0 bs.length j "LeafBlock") := by
  refine ⟨rfl, rfl, rfl, Or.inr ⟨⟨"LeafBlock", by decide, rfl⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [directCleanupState, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]

/-! ### The exit prefix conversion

The body module's exhausted exit at `j = 1` reads back at the entry cursor `0`
under the one-entry prefix. -/
example : ∃ M', FlatValidateBodyExit [] 1 [0x5C, 0x6E] [7] 7 400 500 300 0
    (.int 32 1) M' := by
  obtain ⟨M', -, -, hexit⟩ :=
    flatValidateBody_cleanup131_exhausted
      (directCleanupState_head [0x5C, 0x6E] [7] 7 1 (by decide)) (by decide)
      (by decide) (FlatValidateBodyPrefix.refl _ _ _ 1)
  exact ⟨M', flatValidateBodyExit_of_prefix
    (flatValidateBodyPrefix_step (FlatValidateBodyPrefix.refl _ _ _ _)
      (validatePositions_drop_acceptOne (by decide) (by decide))
      (validateCursor_drop_acceptOne (by decide) (by decide)))
    hexit⟩

/-! ### The past-the-end exit

A pair at the last listed position reaches `cleanup131` at `j = 2` with
`ps = [0]`; the past-the-end transition stores `2` and returns at the entry
cursor `0`. -/
example : ∃ M', runFuel flatValidateCalls 2 flatValidateBodyBody
      (directCleanupState 1 0 12 2 "LeafBlock") =
        some (.ret (some (.int 32 1)) M') ∧
    FlatValidateBodyExit [] 1
      [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
      [0] 0 400 500 300 0 (.int 32 1) M' := by
  obtain ⟨M', hrun, -, hexit⟩ :=
    flatValidateBody_cleanup131_past_end
      (directCleanupState_head
        [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44, 0x43, 0x30, 0x30]
        [0] 0 2 (by decide)) (by decide) (by decide) (by decide)
      (flatValidateBodyPrefix_step (FlatValidateBodyPrefix.refl _ _ _ _)
        (validatePositions_drop_acceptPair (by decide) (by decide))
        (validateCursor_drop_acceptPair (by decide) (by decide)))
  exact ⟨M', hrun, hexit⟩

/-! ### The `%inc` tie

The increment's value, the phi's leaf reading, and the single-entry exit. -/
example : ∃ s', evalInstr flatValidateCalls
      ((stagedState flatValidateBodyBody [] [] 0).bind "%k.0267"
        (.int 64 (BitVec.ofNat 64 0)))
      (Instr.binop "%inc" BinOp.add 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000001#64))) = some s' ∧
    lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 1)) := by
  refine flatValidateBody_inc_step _ 0 ?_
  simp [State.bind, lookupName_cons_self]

example : FlatValidateBodyCleanupHead [] [0x5C, 0x6E] [7] 100 200 300 400 500 7 1
    0 1 (directCleanupState 1 7 2 1 "LeafBlock") := by
  obtain ⟨-, h⟩ := flatValidateBody_inc_tie (k := 0) (j := 1)
    (directCleanupState_head [0x5C, 0x6E] [7] 7 1 (by decide))
    ⟨"LeafBlock", by decide, rfl⟩ (by decide) (by decide) (by decide)
  exact h

example : ∃ M', runFuel flatValidateCalls 2 flatValidateBodyBody
      (directCleanupState 1 7 2 1 "LeafBlock") =
        some (.ret (some (.int 32 1)) M') ∧
    FlatValidateBodyExit [] 1 [0x5C, 0x6E] [7] 7 400 500 300 0 (.int 32 1) M' :=
  flatValidateBody_single_entry_exit
    (directCleanupState_head [0x5C, 0x6E] [7] 7 1 (by decide)) (by decide)
    (by decide)
    (flatValidateBodyPrefix_step (FlatValidateBodyPrefix.refl _ _ _ _)
      (validatePositions_drop_acceptOne (by decide) (by decide))
      (validateCursor_drop_acceptOne (by decide) (by decide)))

/-! ### The induction is conditional

The bundle is a parameter: the induction's conclusion holds for any bundle, and
the antecedent is not hypothesis-free. -/
example (h : FlatValidateBodyArms) : FlatValidateBodyArmsObligation :=
  flatValidateBody_armsObligation_of_steps h

/-- The classifier's remaining two outcomes. -/
example : flatValidateBodyArmAt [0x5C, 0x6E] 7 ([] : List Nat) = some .exhausted := by
  decide

example : flatValidateBodyArmAt [] 0 ([0] : List Nat) = none := by decide

/-! ### The proved bundle and the unconditional refinement

The closing section of `JsonTapeValidateLoopRun` proves the fields, so the
bundle and the obligation are inhabited and the pinned refinement is
unconditional.  The emitted-level theorem assumes `FlatValidateBodyArtifact`,
the artifact relation between the emitted body and the pinned body; its
reflexive instance is the pinned body itself, so the premise is satisfiable. -/
example : FlatValidateBodyArms := flatValidateBody_arms

example : FlatValidateBodyArmsObligation := flatValidateBody_armsObligation

example : flatValidateBody_refines := flatValidateBody_refines_proof

example : FlatValidateBodyArtifact flatValidateBodyBody := ⟨rfl, rfl, fun _ => rfl⟩

example : flatValidateBody_switchLowering =
    ⟨switchLowering_i8, switchLowering_i32⟩ := rfl

end LeanLLVM.Refinement.JsonTapeValidateLoopRun
