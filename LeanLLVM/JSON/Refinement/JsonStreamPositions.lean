import LeanLLVM.JSON.Refinement.JsonEntryIR
import LeanLLVM.JSON.Refinement.JsonScanSpec

set_option autoImplicit false
set_option maxRecDepth 64000

namespace LeanLLVM.Refinement
namespace WalkScope

open LeanLLVM.Refinement.JsonScanSpec (positionsOf)
open LeanLLVM.Refinement.JsonEntryIR (streamPrefix)

/-!
# Literal mask positions without the sixty-four-lane filter

`positionsOf` is a filter over `List.range 64`, so deciding it directly pays a
sixty-four-lane test per literal.  These lemmas turn that filter into a range of
the *known* length, so a literal's positions are decided in the few lanes it sets -
which is what every concrete statement about the emitter's stream needs.
-/

/-- A range filtered by a low-bound test. -/
theorem filter_range_lt (w n : Nat) :
    (List.range w).filter (fun i => decide (i < n)) = List.range (min w n) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
    by_cases h : w < n
    · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_left (by omega),
        Nat.min_eq_left (by omega), ← List.range_succ]
    · rw [decide_eq_false h, ite_eq_right (by simp), List.append_nil,
        Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- A word whose lanes below the width are exactly a low range's has that range
as its set lanes: the `List.range` filter is over the known list, not decided
lane by lane. -/
theorem setLanes_eq_range {w n : Nat} {m : BitVec w} (hn : n ≤ w)
    (h : ∀ k, k < w → m.getLsbD k = decide (k < n)) :
    BitLanes.setLanes m = List.range n := by
  unfold BitLanes.setLanes
  rw [List.filter_congr (p := fun i => m.getLsbD i)
    (q := fun i => decide (i < n)) (fun i hi => h i (List.mem_range.mp hi)),
    filter_range_lt, Nat.min_eq_right hn]

/-- `7#64`'s set lanes are `0, 1, 2`. -/
theorem setLanes_ofNat_seven : BitLanes.setLanes (BitVec.ofNat 64 7) = [0, 1, 2] := by
  have h : ∀ k, k < 64 → (BitVec.ofNat 64 7).getLsbD k = decide (k < 3) := by
    intro k hk
    simp only [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and]
    rw [show (7 : Nat) = 2 ^ 3 - 1 from by decide, BitLanes.testBit_two_pow_sub_one]
  rw [setLanes_eq_range (w := 64) (n := 3) (m := BitVec.ofNat 64 7) (by decide) h]
  rfl

/-- Seven's positions from a base are its three lanes offset by the base. -/
theorem positionsOf_ofNat_seven (base : Nat) :
    positionsOf (BitVec.ofNat 64 7) base = [base, base + 1, base + 2] := by
  unfold positionsOf
  rw [setLanes_ofNat_seven]
  simp

/-- Seven's stream at the literal: a three-lane popcount, no staged block. -/
theorem streamPrefix_seven :
    streamPrefix [BitVec.ofNat 64 7] 0 1 = [0, 1, 2] := by
  have h : streamPrefix [BitVec.ofNat 64 7] 0 1 = positionsOf (BitVec.ofNat 64 7) 0 := by
    simp [streamPrefix]
  rw [h, positionsOf_ofNat_seven]

end WalkScope
end LeanLLVM.Refinement
