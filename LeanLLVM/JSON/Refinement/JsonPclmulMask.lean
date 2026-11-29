/-
The JSON classifier's mask identities, in carry-less-multiplication arithmetic.

`JsonScanSpec.inStringMask` is the specification's in-string mask, defined by its
fold.  The generic `LeanLLVM.Refinement.Pclmul` proves that the all-ones product
is prefix parity and pins it by its difference and its seed; this module states
that the classifier's mask is that product, over a full thirty-two-lane window
and over the joined sixty-four-lane block the kernel stores, and that the carry
the next block inherits is the joined mask's bit 63.  It is an instance: the
algebra stays in `Pclmul`, and only the names the JSON classification supplies
appear below.

A short final window is not covered and does not hold: the fold leaves lanes past
the data clear while the product would set them.
-/
import LeanLLVM.Refinement.Pclmul
import LeanLLVM.JSON.Refinement.JsonScanSpec

namespace LeanLLVM.Refinement.Pclmul

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The 32-lane window

`JsonScanSpec.inStringMask` is defined by the fold, and `inStringMask_getLsbD`
reads one lane: bit `k` is the state after byte `k`.  The two lemmas below turn
that into the prefix-parity recurrence `x_k = q_k ⊕ x_{k-1}`. -/

theorem inStringAfter_apply (s : ClassState) (b : UInt8) :
    inStringAfter s b = (s.inside ^^ isUnescapedQuote s b) := rfl

theorem inStringAfter_classStep (s : ClassState) (b b' : UInt8) :
    inStringAfter (classStep s b) b'
      = (inStringAfter s b ^^ isUnescapedQuote (classStep s b) b') := rfl

/-- The fold at index zero is the incoming state. -/
theorem classCarryAt_zero (bs : List UInt8) (st : ClassState) :
    classCarryAt bs st 0 = st := by
  show (bs.take 0).foldl classStep st = st
  rw [List.take_zero, List.foldl_nil]

/-- Lane zero of the in-string mask: the seed, flipped by the first byte. -/
theorem inStringMask_zero {bs : List UInt8} {st : ClassState} {b : UInt8}
    (hb : bs[0]? = some b) :
    (inStringMask bs st).getLsbD 0 = ((quoteMask bs st).getLsbD 0 ^^ st.inside) := by
  rw [inStringMask_getLsbD (by decide : 0 < 32) hb,
    quoteMask_getLsbD (by decide : 0 < 32) hb,
    classCarryAt_zero, inStringAfter_apply, Bool.xor_comm]

/-- The lane step of the in-string mask: `x_{k+1} = q_{k+1} ⊕ x_k`. -/
theorem inStringMask_recur {bs : List UInt8} {st : ClassState} {i : Nat} {b b' : UInt8}
    (hi : i + 1 < 32) (hbi : bs[i]? = some b) (hbi1 : bs[i + 1]? = some b') :
    (inStringMask bs st).getLsbD (i + 1)
      = ((quoteMask bs st).getLsbD (i + 1) ^^ (inStringMask bs st).getLsbD i) := by
  rw [inStringMask_getLsbD hi hbi1, quoteMask_getLsbD hi hbi1,
    inStringMask_getLsbD (Nat.lt_of_succ_lt hi) hbi, classCarryAt_succ bs st i, hbi,
    inStringAfter_classStep, Bool.xor_comm]

/-- **The in-string mask is the all-ones carry-less product of the unescaped-quote
mask, XOR the carry**, over a **full** thirty-two-lane window.  This is the
specification module's `inStringMask` stated in the kernel's arithmetic:
`m = pclmul(q, all-ones) ⊕ carry`.  The `hlen` hypothesis is not cosmetic: on a
short window the fold leaves the lanes past the data clear while the product would
set them, so the two disagree. -/
theorem inStringMask_eq_clmul (bs : List UInt8) (st : ClassState) (hlen : 32 ≤ bs.length) :
    inStringMask bs st =
      clmul (quoteMask bs st) (BitVec.allOnes 32) ^^^ seedVec 32 st.inside := by
  refine eq_clmul_of_recur (a := quoteMask bs st)
    (c := clmul (quoteMask bs st) (BitVec.allOnes 32)) (m := inStringMask bs st)
    (seed := st.inside) ?_ ?_ ?_ ?_
  · exact clmul_allOnes_getLsbD_zero _
  · intro k hk
    exact clmul_allOnes_getLsbD_succ hk
  · exact inStringMask_zero (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 0 < 32) hlen))
  · intro k hk
    exact inStringMask_recur hk
      (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk) hlen))
      (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hlen))

/-! ### The sixty-four-lane block

The kernel reads a block as two halves and joins their masks; the high half is
entered with the carry the low half leaves.  The per-lane lemmas read the joined
mask back apart. -/

theorem ofFn_getElem? {lo : Block32} {k : Nat} (hk : k < 32) :
    (List.ofFn lo)[k]? = some (lo ⟨k, hk⟩) := by
  rw [List.getElem?_ofFn, dite_eq_left hk]

/-- Bit `k` of the joined in-string mask, below the halfway point. -/
theorem specInString64_bit_lo {lo hi : Block32} {st : ClassState} {k : Nat} (hk : k < 32) :
    (specInString64 lo hi st).getLsbD k = (inStringMask (List.ofFn lo) st).getLsbD k := by
  unfold specInString64
  exact classMask64_getLsbD_lo inStringMask lo hi st hk

/-- Bit `m + 32` of the joined in-string mask, above the halfway point. -/
theorem specInString64_bit_hi {lo hi : Block32} {st : ClassState} {m : Nat} (hm : m < 32) :
    (specInString64 lo hi st).getLsbD (m + 32) =
      (inStringMask (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).getLsbD m := by
  unfold specInString64
  exact classMask64_getLsbD_hi inStringMask lo hi st hm

/-- Bit `j` of the joined in-string mask, above the halfway point, indexed by the
block lane. -/
theorem specInString64_bit_hi' {lo hi : Block32} {st : ClassState} {j : Nat}
    (h32 : 32 ≤ j) (hj : j < 64) :
    (specInString64 lo hi st).getLsbD j =
      (inStringMask (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).getLsbD (j - 32) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 32 := ⟨j - 32, by omega⟩
  rw [show (m + 32) - 32 = m from Nat.add_sub_cancel m 32]
  exact specInString64_bit_hi (m := m) (by omega)

/-- Bit `k` of the joined unescaped-quote mask, below the halfway point. -/
theorem specQuote64_bit_lo {lo hi : Block32} {st : ClassState} {k : Nat} (hk : k < 32) :
    (specQuote64 lo hi st).getLsbD k = (quoteMask (List.ofFn lo) st).getLsbD k := by
  unfold specQuote64
  exact classMask64_getLsbD_lo quoteMask lo hi st hk

/-- Bit `m + 32` of the joined unescaped-quote mask, above the halfway point. -/
theorem specQuote64_bit_hi {lo hi : Block32} {st : ClassState} {m : Nat} (hm : m < 32) :
    (specQuote64 lo hi st).getLsbD (m + 32) =
      (quoteMask (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).getLsbD m := by
  unfold specQuote64
  exact classMask64_getLsbD_hi quoteMask lo hi st hm

/-- Bit `j` of the joined unescaped-quote mask, above the halfway point, indexed by
the block lane. -/
theorem specQuote64_bit_hi' {lo hi : Block32} {st : ClassState} {j : Nat}
    (h32 : 32 ≤ j) (hj : j < 64) :
    (specQuote64 lo hi st).getLsbD j =
      (quoteMask (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).getLsbD (j - 32) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 32 := ⟨j - 32, by omega⟩
  rw [show (m + 32) - 32 = m from Nat.add_sub_cancel m 32]
  exact specQuote64_bit_hi (m := m) (by omega)

/-- Bit `32`, the first lane of the high half. -/
theorem specInString64_bit_32 {lo hi : Block32} {st : ClassState} :
    (specInString64 lo hi st).getLsbD 32 =
      (inStringMask (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).getLsbD 0 :=
  specInString64_bit_hi (m := 0) (by decide : 0 < 32)

/-- Bit `32` of the joined unescaped-quote mask. -/
theorem specQuote64_bit_32 {lo hi : Block32} {st : ClassState} :
    (specQuote64 lo hi st).getLsbD 32 =
      (quoteMask (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).getLsbD 0 :=
  specQuote64_bit_hi (m := 0) (by decide : 0 < 32)

/-- The state the high half is entered with is the in-string bit of the low half's
last lane: the carry crosses the boundary as the mask's top bit.  The window is
full here — as for `inStringMask_eq_clmul`, a short window leaves the trailing
lanes clear and the top bit is then not the state the next block inherits. -/
theorem classWindow_carry_inside (bs : List UInt8) (st : ClassState) (hlen : 32 ≤ bs.length) :
    (classWindow bs st).carry.inside = (inStringMask bs st).getLsbD 31 := by
  have h31 : 31 < bs.length := Nat.lt_of_lt_of_le (by decide : 31 < 32) hlen
  rw [classWindow_carry,
    inStringMask_getLsbD (by decide : 31 < 32) (List.getElem?_eq_getElem h31),
    classCarryAt_succ bs st 31, List.getElem?_eq_getElem h31]
  rfl

/-- The lane step at the halfway point: lane 32's seed is lane 31's bit. -/
theorem specInString64_step_32 {lo hi : Block32} {st : ClassState} :
    (specInString64 lo hi st).getLsbD 32
      = ((specQuote64 lo hi st).getLsbD 32 ^^ (specInString64 lo hi st).getLsbD 31) := by
  rw [specInString64_bit_32, specQuote64_bit_32,
    specInString64_bit_lo (k := 31) (by decide : 31 < 32),
    inStringMask_zero (ofFn_getElem? (by decide : 0 < 32)),
    classWindow_carry_inside (List.ofFn lo) st (by simp)]

/-- The lane step inside the high half: `x_{k+1} = q_{k+1} ⊕ x_k`. -/
theorem specInString64_step_hi {lo hi : Block32} {st : ClassState} {k : Nat}
    (hk : 33 ≤ k + 1) (hk64 : k + 1 < 64) :
    (specInString64 lo hi st).getLsbD (k + 1)
      = ((specQuote64 lo hi st).getLsbD (k + 1) ^^ (specInString64 lo hi st).getLsbD k) := by
  have hk32 : 32 ≤ k := by omega
  rw [specInString64_bit_hi' (j := k + 1) (Nat.le_trans (by decide : 32 ≤ 33) hk) hk64,
    specQuote64_bit_hi' (j := k + 1) (Nat.le_trans (by decide : 32 ≤ 33) hk) hk64,
    specInString64_bit_hi' (j := k) hk32 (by omega)]
  rw [show k + 1 - 32 = ((k - 32) + 1) from by omega]
  exact inStringMask_recur (bs := List.ofFn hi)
    (st := (classWindow (List.ofFn lo) st).carry) (i := k - 32) (by omega)
    (ofFn_getElem? (by omega)) (ofFn_getElem? (by omega))

/-- **The sixty-four-lane identity.**  The kernel's in-string mask over one block
is the all-ones carry-less product of its unescaped-quote mask, XOR the carry
word: `m = pclmul(qm, all-ones) ⊕ carry`.  No hypothesis is needed here because
`Block32` is total: both halves are full windows, which is the case the identity
is stated for. -/
theorem specInString64_eq_clmul (lo hi : Block32) (st : ClassState) :
    specInString64 lo hi st =
      clmul (specQuote64 lo hi st) (BitVec.allOnes 64) ^^^ seedVec 64 st.inside := by
  refine eq_clmul_of_recur (a := specQuote64 lo hi st)
    (c := clmul (specQuote64 lo hi st) (BitVec.allOnes 64))
    (m := specInString64 lo hi st) (seed := st.inside) ?_ ?_ ?_ ?_
  · exact clmul_allOnes_getLsbD_zero _
  · intro k hk
    exact clmul_allOnes_getLsbD_succ hk
  · rw [specInString64_bit_lo (k := 0) (by decide : 0 < 32),
      specQuote64_bit_lo (k := 0) (by decide : 0 < 32)]
    exact inStringMask_zero (ofFn_getElem? (by decide : 0 < 32))
  · intro k hk
    by_cases hlt : k + 1 < 32
    · rw [specInString64_bit_lo (k := k + 1) hlt, specQuote64_bit_lo (k := k + 1) hlt,
        specInString64_bit_lo (k := k) (Nat.lt_of_succ_lt hlt)]
      exact inStringMask_recur hlt (ofFn_getElem? (Nat.lt_of_succ_lt hlt)) (ofFn_getElem? hlt)
    · by_cases hb : k + 1 = 32
      · have hk31 : k = 31 := by omega
        rw [hb, hk31]
        exact specInString64_step_32
      · exact specInString64_step_hi (by omega) hk

/-! ### The outgoing carry

The carry the next block is entered with is this block's top in-string bit, which
is the kernel's `%carryn = ashr %m, 63`. -/

/-- **The outgoing carry.**  The carry the next block inherits is bit 63 of the
joined in-string mask: the block boundary is not a second rule, it is the mask's
top lane. -/
theorem specInString64_outgoing_carry (lo hi : Block32) (st : ClassState) :
    (classWindow (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).carry.inside
      = (specInString64 lo hi st).getLsbD 63 := by
  rw [classWindow_carry_inside (List.ofFn hi) _ (by simp)]
  rw [show (31 : Nat) = 63 - 32 from by decide]
  exact (specInString64_bit_hi' (j := 63) (by decide : 32 ≤ 63) (by decide : 63 < 64)).symm

/-- The same fact read through the identity: the carry the next block inherits is
bit 63 of `pclmul(qm, all-ones) ⊕ carry`. -/
theorem specInString64_outgoing_carry_pclmul (lo hi : Block32) (st : ClassState) :
    (classWindow (List.ofFn hi) ((classWindow (List.ofFn lo) st).carry)).carry.inside
      = ((clmul (specQuote64 lo hi st) (BitVec.allOnes 64)
          ^^^ seedVec 64 st.inside)).getLsbD 63 := by
  rw [specInString64_outgoing_carry, specInString64_eq_clmul]

end LeanLLVM.Refinement.Pclmul
