/-
The generic `hi`-independence of the walk, with no scan model dependency.

`walkBody` consults `hi` only in the unescaped-body branch: the guarded arm runs
the source-span noncharacter scan and the unguarded arm returns.  When that
body's scan slot is empty, the two arms are the same step.  This module states
that fact and lifts it through `step`, `walkGo` and `walkRun`:

* `walkBody_hi_eq` — a clean body makes the guarded and unguarded body steps
  equal;
* `step_hi_eq` — only the key and string-value phases consult `hi`, and each
  consults it through `walkBody`;
* `walkGo_hi_eq` / `walkRun_hi_eq` — fuel induction, then the run.

The hypothesis is the slice law `JsonTapePolicyScan` proves under the UTF-8
gate; this module keeps the walk algebra apart from that proof so the generic
equivalence is checkable on its own.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStringPhase

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

set_option autoImplicit false
set_option maxRecDepth 8000

/-- A clean body makes the guarded and unguarded body steps the same. -/
theorem walkBody_hi_eq (bs : List UInt8) (xp : List Nat) (quote close : Nat)
    (hbody : (bodyScan ((bs.drop (quote + 1)).take (close - (quote + 1)))).nc = none) :
    walkBody bs xp true quote close = walkBody bs xp false quote close := by
  unfold walkBody
  dsimp only
  split
  · rename_i hempty
    simp only [ite_true]
    cases hnc : (bodyScan ((bs.drop (quote + 1)).take (close - (quote + 1)))).nc with
    | none => rfl
    | some x =>
        rw [hnc] at hbody
        cases hbody
  · rfl

/-- One step is `hi`-independent when every body slice is clean. -/
theorem step_hi_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat) (n : Nat)
    (hslice : ∀ (i k : Nat), (bodyScan ((bs.drop i).take k)).nc = none)
    (ph : Phase) (s : WSt) :
    step l bs ep xp true n ph s = step l bs ep xp false n ph s := by
  cases ph with
  | keyBody =>
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step]
      split
      · rfl
      · rw [walkBody_hi_eq bs xp p (epAt ep n k)
          (hslice (p + 1) (epAt ep n k - (p + 1)))]
  | stringValue =>
      obtain ⟨k, sp, frame, stk, p, out⟩ := s
      simp only [step]
      split
      · rfl
      · rw [walkBody_hi_eq bs xp p (epAt ep n k)
          (hslice (p + 1) (epAt ep n k - (p + 1)))]
  | value => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | objFirst => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | objKey => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | expectColon => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | arrFirst => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | afterValue => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | closeObj => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | closeArr => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl
  | accept => obtain ⟨k, sp, frame, stk, p, out⟩ := s; rfl

/-- The fuel-indexed walk is `hi`-independent when every body slice is clean. -/
theorem walkGo_hi_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat) (n : Nat)
    (hslice : ∀ (i k : Nat), (bodyScan ((bs.drop i).take k)).nc = none) :
    ∀ (f : Nat) (ph : Phase) (s : WSt),
      walkGo l bs ep xp true n f ph s = walkGo l bs ep xp false n f ph s := by
  intro f
  induction f with
  | zero => intro ph s; rfl
  | succ f ih =>
      intro ph s
      simp only [walkGo]
      rw [step_hi_eq l bs ep xp n hslice ph s]
      split
      · exact ih _ _
      · rfl

/-- **The generic equivalence.**  With every raw body slice clean, the walk's
records and refusal words do not depend on `hi`.  This is the lemma the
whole-document dispatch consumes. -/
theorem walkRun_hi_eq (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hslice : ∀ (i k : Nat), (bodyScan ((bs.drop i).take k)).nc = none) :
    walkRun l bs ⟨ep, xp, true⟩ = walkRun l bs ⟨ep, xp, false⟩ := by
  unfold walkRun
  exact walkGo_hi_eq l bs ep xp bs.length hslice _ _ _

example : walkBody [0x22, 0x41, 0x22] [] true 0 2 =
    walkBody [0x22, 0x41, 0x22] [] false 0 2 :=
  walkBody_hi_eq _ _ _ _ (by decide)

/-- info: 'LeanLLVM.Refinement.walkBody_hi_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkBody_hi_eq
/-- info: 'LeanLLVM.Refinement.walkRun_hi_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walkRun_hi_eq

end LeanLLVM.Refinement
