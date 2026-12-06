/-
The value dispatch's object arm carried to the first key's cutpoint.

The walk reaches the value dispatch with the entry cursor on a `{` of the input
window.  The dispatch reads that byte, pushes the object's depth, writes one
record — the open brace, tag `2`, spanning the cursor and the entry after it —
and lands at block `98`, the state from which the object's first key is read.
That one word is the emission; block `98` is the cutpoint the object's next
phase starts from, and the state this module hands over carries the simulation
relation at `%72`, the entry cursor's two slots, the depth and the frame's
start, which are exactly the premises the next cutpoint's statement names.

What is claimed:

* the four-step run from block `45` through `55`/`58`/`64` to `98` at the pinned
  walk function `walkCutFunction`, on a `0x7B` at the cursor;
* the model's `.value → .cont .objFirst` step at those states, carrying the one
  emitted word `recWord 2 pk (pk + 1)` and the state it is written into;
* that word's fields — tag `2`, start and stop the entry cursor and the entry
  after it — so the word is the tape's record of the open brace over that span;
* the record buffer's extension by that one word, and the preservation of the
  earlier record slots, the staged entry array and the escape cursor;
* a buffer read with the wrong span at the emitted slot is rejected.

What is not claimed:

* no step past block `98`: the quote read at the next entry, the key's body,
  its colon and the object's close belong to `objFirst_cutpoint` and
  `keyBody_cutpoint`, whose own premises include the window's byte at the next
  entry; this module does not transport that byte;
* no stack-slot write and no stack-byte preservation: at depth zero block `60`
  is not entered, and `WalkSim`'s stack clause is vacuous at the depth this
  cutpoint leaves;
* no transport from `walkCutFunction` to `walkRealFunction`: the blocks this
  module runs are literal in both, and `step_walkCut_eq_walkReal_of_pc` is the
  entry modules' bridge, not this cutpoint's claim;
* no ABI status word, no producer outcome, and no refinement to the reference
  parser.
-/
import LeanLLVM.JSON.Refinement.JsonTapeWalkEntrySim
import LeanLLVM.JSON.TapePacked
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeEntryStaging

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement.JsonTapeSuccess

open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.JSON
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonTapeWalkIR

/-- The bytes of the first emitted record slot at address `32`: the record
`recWord 2 0 1` as eight little-endian bytes. -/
private def successSlotMem : Mem :=
  (List.range 8).map (fun j =>
    (32 + j, (natToBytes (recWord 2 0 1).toNat 8).getD j 0))

/-- Extending the record buffer by one word leaves every earlier slot's bytes
unchanged and writes the new word's eight bytes in the slot after the last. -/
theorem recordsAt_cons_reverse_extends
    (m m' : Mem) (o : Nat) (out : List UInt64) (x : UInt64)
    (h0 : RecordsAt m o out.reverse)
    (h1 : RecordsAt m' o (x :: out).reverse) :
    (∀ j, j < out.length →
      readBytes m' (o + 8 * j) 8 = readBytes m (o + 8 * j) 8) ∧
    readBytes m' (o + 8 * out.length) 8 = some (natToBytes x.toNat 8) := by
  have hrev : (x :: out).reverse = out.reverse ++ [x] := List.reverse_cons
  have hget : ∀ j, j < out.length →
      ((x :: out).reverse).getD j 0 = out.reverse.getD j 0 := by
    intro j hj
    rw [hrev, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hj)]
  have hend : ((x :: out).reverse).getD out.length 0 = x := by
    rw [hrev, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  constructor
  · intro j hj
    have h1j := h1 j (by rw [hrev]; simpa using Nat.lt_succ_of_lt hj)
    rw [hget j hj] at h1j
    exact h1j.trans (h0 j (by simpa using hj)).symm
  · have h1e := h1 out.length (by rw [hrev]; simp)
    rw [hend] at h1e
    exact h1e

/-- The empty record buffer extended by the open-brace word: the earlier slots
are vacuous and the new slot holds that word's bytes. -/
example :
    (∀ j, j < ([] : List UInt64).length →
      readBytes successSlotMem (32 + 8 * j) 8 =
        readBytes successSlotMem (32 + 8 * j) 8) ∧
    readBytes successSlotMem (32 + 8 * ([] : List UInt64).length) 8 =
      some (natToBytes (recWord 2 0 1).toNat 8) := by
  refine recordsAt_cons_reverse_extends successSlotMem successSlotMem 32
    ([] : List UInt64) (recWord 2 0 1) ?_ ?_
  · intro j hj
    simp at hj
  · intro j hj
    have hj1 : j < 1 := by simpa using hj
    have hj0 : j = 0 := by omega
    subst j
    decide

/-- The emitted record word decodes to `.punct .openBrace` over its own span,
with kind `2` and start and stop the two entry positions. -/
theorem emitted_record_token
    (pk : Nat) (hpk : pk < 2 ^ 30) (hpk1 : pk + 1 < 2 ^ 30) :
    LeanLLVM.JSON.tokenOf (recWord 2 pk (pk + 1)) = .punct .openBrace ⟨pk, pk + 1⟩ ∧
    LeanLLVM.JSON.kindOf (recWord 2 pk (pk + 1)) = 2 ∧
    LeanLLVM.JSON.startOf (recWord 2 pk (pk + 1)) = pk ∧
    LeanLLVM.JSON.stopOf (recWord 2 pk (pk + 1)) = pk + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show LeanLLVM.Refinement.recWord 2 pk (pk + 1) =
        LeanLLVM.JSON.enc 2 pk (pk + 1) from rfl]
    unfold LeanLLVM.JSON.tokenOf
    rw [LeanLLVM.JSON.kindOf_enc (tag := 2) (start := pk) (stop := pk + 1)
        (by decide) hpk hpk1,
      LeanLLVM.JSON.startOf_enc (tag := 2) (start := pk) (stop := pk + 1)
        (by decide) hpk hpk1,
      LeanLLVM.JSON.stopOf_enc (tag := 2) (start := pk) (stop := pk + 1)
        (by decide) hpk hpk1]
    rfl
  · have h := LeanLLVM.JSON.kindOf_enc (tag := 2) (start := pk) (stop := pk + 1)
      (by decide) hpk hpk1
    simpa [LeanLLVM.Refinement.recWord] using h
  · have h := LeanLLVM.JSON.startOf_enc (tag := 2) (start := pk) (stop := pk + 1)
      (by decide) hpk hpk1
    simpa [LeanLLVM.Refinement.recWord] using h
  · have h := LeanLLVM.JSON.stopOf_enc (tag := 2) (start := pk) (stop := pk + 1)
      (by decide) hpk hpk1
    simpa [LeanLLVM.Refinement.recWord] using h

/-- The open-brace word's four fields at the first span. -/
example :
    LeanLLVM.JSON.tokenOf (recWord 2 0 (0 + 1)) = .punct .openBrace ⟨0, 0 + 1⟩ ∧
    LeanLLVM.JSON.kindOf (recWord 2 0 (0 + 1)) = 2 ∧
    LeanLLVM.JSON.startOf (recWord 2 0 (0 + 1)) = 0 ∧
    LeanLLVM.JSON.stopOf (recWord 2 0 (0 + 1)) = 0 + 1 :=
  emitted_record_token 0 (by decide) (by decide)

/-- The same fields by evaluation on the concrete word. -/
example :
    LeanLLVM.JSON.tokenOf (recWord 2 0 1) = .punct .openBrace ⟨0, 1⟩ ∧
    LeanLLVM.JSON.kindOf (recWord 2 0 1) = 2 ∧
    LeanLLVM.JSON.startOf (recWord 2 0 1) = 0 ∧
    LeanLLVM.JSON.stopOf (recWord 2 0 1) = 1 := by
  decide

/-- A buffer holding the emitted slot's right-span bytes does not satisfy the
same buffer read with the wrong span at that slot. -/
theorem wrong_span_rejected
    (m : Mem) (o : Nat) (out : List UInt64) (pk : Nat)
    (hpk : pk < 2 ^ 30) (hpk1 : pk + 1 < 2 ^ 30)
    (hemit : readBytes m (o + 8 * out.length) 8 =
      some (natToBytes (recWord 2 pk (pk + 1)).toNat 8)) :
    ¬ RecordsAt m o (recWord 2 pk pk :: out).reverse := by
  intro hbad
  have hrev : (recWord 2 pk pk :: out).reverse = out.reverse ++ [recWord 2 pk pk] :=
    List.reverse_cons
  have hidx : out.length < (recWord 2 pk pk :: out).reverse.length := by
    rw [hrev]; simp
  have hbadslot := hbad out.length hidx
  have hget : ((recWord 2 pk pk :: out).reverse).getD out.length 0 = recWord 2 pk pk := by
    rw [hrev, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  rw [hget] at hbadslot
  have hbound : ∀ (a b : Nat), a < 2 ^ 30 → b < 2 ^ 30 →
      (recWord 2 a b).toNat < 2 ^ 64 := by
    intro a b ha hb
    have hrec : (recWord 2 a b).toNat = LeanLLVM.JSON.codec.record 2 a b := by
      simpa [LeanLLVM.Refinement.recWord] using
        LeanLLVM.JSON.enc_toRecord (tag := 2) (start := a) (stop := b)
          (by decide) ha hb
    have hlt := LeanLLVM.Refinement.ProofKit.Codec.record_lt_two_pow_width
      (c := LeanLLVM.JSON.codec) (tag := 2) (start := a) (stop := b)
      (by decide) ha hb
    have hw : LeanLLVM.JSON.codec.width = 64 := by decide
    rw [hw] at hlt
    rwa [hrec]
  have hbytes : natToBytes (recWord 2 pk (pk + 1)).toNat 8 =
      natToBytes (recWord 2 pk pk).toNat 8 :=
    Option.some.inj (hemit.symm.trans hbadslot)
  have hword : (recWord 2 pk (pk + 1)).toNat = (recWord 2 pk pk).toNat :=
    natToBytes8_inj (hbound pk (pk + 1) hpk hpk1) (hbound pk pk hpk hpk) hbytes
  have hrec1 : (recWord 2 pk (pk + 1)).toNat =
      LeanLLVM.JSON.codec.record 2 pk (pk + 1) := by
    simpa [LeanLLVM.Refinement.recWord] using
      LeanLLVM.JSON.enc_toRecord (tag := 2) (start := pk) (stop := pk + 1)
        (by decide) hpk hpk1
  have hrec2 : (recWord 2 pk pk).toNat = LeanLLVM.JSON.codec.record 2 pk pk := by
    simpa [LeanLLVM.Refinement.recWord] using
      LeanLLVM.JSON.enc_toRecord (tag := 2) (start := pk) (stop := pk)
        (by decide) hpk hpk
  have hrecEq : LeanLLVM.JSON.codec.record 2 pk (pk + 1) =
      LeanLLVM.JSON.codec.record 2 pk pk := by
    rw [← hrec1, ← hrec2]
    exact hword
  have hfields := LeanLLVM.JSON.codec.record_injective
    (tag := 2) (tag' := 2) (start := pk) (start' := pk)
    (stop := pk + 1) (stop' := pk) (by decide) (by decide) hpk hpk hpk1 hpk hrecEq
  have hstop : pk + 1 = pk := hfields.2.2
  omega

/-- Reading the emitted slot with the wrong span is refused. -/
example :
    ¬ RecordsAt successSlotMem 32
        (recWord 2 0 0 :: ([] : List UInt64)).reverse :=
  wrong_span_rejected successSlotMem 32 ([] : List UInt64) 0
    (by decide) (by decide) (by decide)

/-- The right-span read at the same slot is accepted, so the refutation names a
reachable configuration. -/
example : RecordsAt successSlotMem 32 ([(recWord 2 0 1)] : List UInt64).reverse := by
  intro j hj
  have hj1 : j < 1 := by simpa using hj
  have hj0 : j = 0 := by omega
  subst j
  decide

/-- From a dispatch state at block `45` under the walk frame, four wired steps
and the model's `.value → .objFirst` step reach block `98` with exactly the one
open-brace record emitted and the frame outside that slot preserved, the
reached state carrying the relation and the four register facts the next
cutpoint's premises name. -/
theorem valueDispatch_obj_rec
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (hpc : s0.pc = "45")
    (hpre : s0.pre = some "233")
    (hsp0 : sp = 0)
    (h241 : lookupName env "%241" = some (.int 64 (BitVec.ofNat 64 (epAt ep n k))))
    (h240 : lookupName env "%240" = some (.int 32 (BitVec.ofNat 32 (epAt ep n k))))
    (h238 : lookupName env "%238" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (h237 : lookupName env "%237" = some (.int 64 (BitVec.ofNat 64 k)))
    (h236 : lookupName env "%236" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h235 : lookupName env "%235" = some (.int 8 (BitVec.ofNat 8 frame)))
    (h42 : lookupName env "%42" = some (.int 32 (BitVec.ofNat 32 (depthLimit l))))
    (hspd : sp < depthLimit l)
    (hpos30 : epAt ep n k + 1 < 2 ^ 30)
    (hnlt : n < 2 ^ 30)
    (hnext : epAt ep n (k + 1) < n)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7B])
    (hatB : atB bs (epAt ep n k) = 0x7B)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStkO : stkA + sp ≤ o ∨ o + 8 * out.length + 8 ≤ stkA)
    (hdisjStkEp : stkA + sp ≤ epA ∨ epA + (ep.length + 1) * 4 ≤ stkA)
    (hdisjStkX : stkA + sp ≤ xslot ∨ xslot + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%234" winA stkA) :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt env s0) = .jump s1 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls sub) walkCutFunction s3 = .jump s4 ∧
      s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "64" ∧ s4.pc = "98" ∧
      s4.pre = some "64" ∧
      LeanLLVM.Refinement.step l bs ep xp hi n .value
          ⟨k, sp, frame, stk, p, out⟩ =
        .cont .objFirst
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩ ∧
      WalkSim s4 n ep epA xslot xj nxp
          ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk),
            epAt ep n k, recWord 2 (epAt ep n k) (epAt ep n k + 1) :: out⟩
          o "%72" winA stkA ∧
      lookupName s4.env "%75" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n (k + 1)))) ∧
      lookupName s4.env "%74" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n (k + 1)))) ∧
      lookupName s4.env "%65" = some (.int 32 (BitVec.ofNat 32 (sp + 1))) ∧
      lookupName s4.env "%49" = some (.int 64 (BitVec.ofNat 64 k)) ∧
      (∀ j, j < out.length →
        readBytes s4.mem (o + 8 * j) 8 =
          readBytes (stateAt env s0).mem (o + 8 * j) 8) ∧
      readBytes s4.mem (o + 8 * out.length) 8 =
        some (natToBytes (recWord 2 (epAt ep n k) (epAt ep n k + 1)).toNat 8) ∧
      (∀ j, j ≤ ep.length →
        readBytes s4.mem (epA + j * 4) 4 =
          readBytes (stateAt env s0).mem (epA + j * 4) 4) ∧
      readBytes s4.mem xslot 8 =
        readBytes (stateAt env s0).mem xslot 8 := by
  have h := LeanLLVM.Refinement.JsonTapeWalkIR.value_cutpoint_object
    sub env s0 l bs ep xp hi k sp frame stk p n out epA xslot xj nxp o winA stkA
    hpc hpre h241 h240 h238 h237 h236 h235 h42 hspd hpos30 hnlt hnext hklt hcountlt
    hbyte hatB hdisjEp hdisjX hdisjStkO hdisjStkEp hdisjStkX hsim
  dsimp only at h
  rcases h with
    ⟨_, s1, s2, s3, s4, hstep1, hstep2, hstep3, hstep4, hp1, hp2, hp3, hp4,
      hpre4, hmodel, hsim4, l75, l74, l65, l49⟩ | ⟨hne, _⟩
  · refine ⟨s1, s2, s3, s4, hstep1, hstep2, hstep3, hstep4, hp1, hp2, hp3, hp4,
      hpre4, hmodel, hsim4, l75, l74, l65, l49, ?_, ?_, ?_, ?_⟩
    · exact (recordsAt_cons_reverse_extends (stateAt env s0).mem s4.mem o out
        (recWord 2 (epAt ep n k) (epAt ep n k + 1)) hsim.hbuf hsim4.hbuf).1
    · exact (recordsAt_cons_reverse_extends (stateAt env s0).mem s4.mem o out
        (recWord 2 (epAt ep n k) (epAt ep n k + 1)) hsim.hbuf hsim4.hbuf).2
    · intro j hj
      rw [hsim4.hepMem j hj, hsim.hepMem j hj]
    · rw [hsim4.hxjMem, hsim.hxjMem]
  · exact absurd hsp0 hne

/-- The dispatch at the object witness emits the open-brace record and lands at
block `98` with the frame outside that slot preserved. -/
example :
    ∃ s1 s2 s3 s4,
      LeanLLVM.step (walkCalls noCalls) walkCutFunction
          (stateAt valueDispatch_witEnv (valueDispatch_witState 0x7B)) = .jump s1 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s1 = .jump s2 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s2 = .jump s3 ∧
      LeanLLVM.step (walkCalls noCalls) walkCutFunction s3 = .jump s4 ∧
      s1.pc = "55" ∧ s2.pc = "58" ∧ s3.pc = "64" ∧ s4.pc = "98" ∧
      s4.pre = some "64" ∧
      LeanLLVM.Refinement.step Limits.default [0x7B, 0x22, 0x7D] [0, 1, 3] [] false 3
          .value ⟨0, 0, 0, [], 0, []⟩ =
        .cont .objFirst
          ⟨0 + 1, 0 + 1, 0, (if 0 = 0 then [] else 0 :: []),
            epAt [0, 1, 3] 3 0,
            recWord 2 (epAt [0, 1, 3] 3 0) (epAt [0, 1, 3] 3 0 + 1) :: []⟩ ∧
      WalkSim s4 3 [0, 1, 3] 8 24 0 0
          ⟨0 + 1, 0 + 1, 0, (if 0 = 0 then [] else 0 :: []),
            epAt [0, 1, 3] 3 0,
            recWord 2 (epAt [0, 1, 3] 3 0) (epAt [0, 1, 3] 3 0 + 1) :: []⟩
          32 "%72" 0 40 ∧
      lookupName s4.env "%75" =
        some (.int 64 (BitVec.ofNat 64 (epAt [0, 1, 3] 3 (0 + 1)))) ∧
      lookupName s4.env "%74" =
        some (.int 32 (BitVec.ofNat 32 (epAt [0, 1, 3] 3 (0 + 1)))) ∧
      lookupName s4.env "%65" = some (.int 32 (BitVec.ofNat 32 (0 + 1))) ∧
      lookupName s4.env "%49" = some (.int 64 (BitVec.ofNat 64 0)) ∧
      (∀ j, j < ([] : List UInt64).length →
        readBytes s4.mem (32 + 8 * j) 8 =
          readBytes (stateAt valueDispatch_witEnv
            (valueDispatch_witState 0x7B)).mem (32 + 8 * j) 8) ∧
      readBytes s4.mem (32 + 8 * ([] : List UInt64).length) 8 =
        some (natToBytes
          (recWord 2 (epAt [0, 1, 3] 3 0) (epAt [0, 1, 3] 3 0 + 1)).toNat 8) ∧
      (∀ j, j ≤ ([0, 1, 3] : List Nat).length →
        readBytes s4.mem (8 + j * 4) 4 =
          readBytes (stateAt valueDispatch_witEnv
            (valueDispatch_witState 0x7B)).mem (8 + j * 4) 4) ∧
      readBytes s4.mem 24 8 =
        readBytes (stateAt valueDispatch_witEnv
          (valueDispatch_witState 0x7B)).mem 24 8 := by
  exact valueDispatch_obj_rec noCalls valueDispatch_witEnv (valueDispatch_witState 0x7B)
    Limits.default [0x7B, 0x22, 0x7D] [0, 1, 3] [] false 0 0 0 [] 0 3 [] 8 24 0 0 32 0 40
    rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa [stateAt, valueDispatch_witState, epAt] using
      (by decide : readBytes (valueDispatch_witMem 0x7B) 0 1 = some [0x7B]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    valueDispatch_witSim_obj

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.Refinement.JsonTapeSuccess.valueDispatch_obj_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueDispatch_obj_rec

/-- info: 'LeanLLVM.Refinement.JsonTapeSuccess.recordsAt_cons_reverse_extends' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms recordsAt_cons_reverse_extends

/-- info: 'LeanLLVM.Refinement.JsonTapeSuccess.emitted_record_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emitted_record_token

/-- info: 'LeanLLVM.Refinement.JsonTapeSuccess.wrong_span_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrong_span_rejected

end LeanLLVM.Refinement.JsonTapeSuccess
