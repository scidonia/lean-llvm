import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonEntryIR

/-!
# Staging alignment: the entry stream's byte positions

This module proves P13's **R1**: the staged entry stream's positions agree with the
reference's literal byte scan at every boundary the walk consumes. It proves the
byte-position alignment only; the value, container and string phases, token kinds,
spans and the walk's record emission are N2–N4.

`entryPositions`' positions are characterized as the document's filtered byte range;
the successor of an entry at a delimiter, a closing quote, a scalar run start or an
opening quote is the reference's `skipFrom` cursor. `kEntryWords_eq` and
`kEntryPositions_eq` are consumed as the mask pipeline's landed result, not proved
here.

The scalar successor is stated twice: as the first entry at or after the run's end
(`firstEntryFrom (scalarRunEnd bs p)`) and as the reference's `skipFrom` cursor at
that end. Both are unconditional: the old stop predicate is true at every scalar
run end (the end is the document's length, an unescaped quote, a delimiter outside a
string, or whitespace whose first non-space is an entry), so this is a strengthening
by a vacuous hypothesis, not a dropped side condition.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR

/-! ### The document-level predicates -/

/-- The classifier's carry before byte `j` of the padded window. -/
def alignCarry (bs : List UInt8) (j : Nat) : ClassState :=
  classCarryAt (padded bs) ⟨false, false⟩ j

/-- Byte `j` of the padded window; zero past the end. -/
def alignByte (bs : List UInt8) (j : Nat) : UInt8 :=
  (padded bs).getD j 0

/-- The scalar decision at byte `j`: outside a string and not a quote, delimiter
or whitespace. -/
def scalarAt (bs : List UInt8) (j : Nat) : Bool :=
  !(isUnescapedQuote (alignCarry bs j) (alignByte bs j) ||
    IsDelimB (alignByte bs j) ||
    inStringAfter (alignCarry bs j) (alignByte bs j) ||
    IsSpaceB (alignByte bs j))

/-- The entry decision at byte `j`: an unescaped quote, a delimiter outside a
string, or the first byte of a scalar run. -/
def entryAt (bs : List UInt8) (j : Nat) : Bool :=
  isUnescapedQuote (alignCarry bs j) (alignByte bs j) ||
    (IsDelimB (alignByte bs j) && !inStringAfter (alignCarry bs j) (alignByte bs j)) ||
    (scalarAt bs j && !(if j = 0 then false else scalarAt bs (j - 1)))

/-- The first entry at or after `i`; the document's length when there is none. -/
def firstEntryFrom (bs : List UInt8) (i : Nat) : Nat :=
  i + ((List.range (bs.length - i)).filter (fun t => entryAt bs (i + t))).headD
        (bs.length - i)

/-- The first entry after `p`, for `p < bs.length`. -/
def nextEntryAfter (bs : List UInt8) (p : Nat) : Nat :=
  firstEntryFrom bs (p + 1)

/-- The first non-scalar byte at or after `p`; the document's length when the
rest is scalar. -/
def scalarRunEnd (bs : List UInt8) (p : Nat) : Nat :=
  p + ((List.range (bs.length - p)).filter (fun t => !scalarAt bs (p + t))).headD
        (bs.length - p)

private theorem alignByte_eq_getD (bs : List UInt8) (j : Nat) :
    alignByte bs j = (padded bs).getD j 0 := rfl

/-! ### Reading a byte and a carry out of a block -/

private theorem getD_drop_eq (l : List UInt8) (a b : Nat) :
    (l.drop a).getD b 0 = l.getD (a + b) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem ofFn_blockLo_getElem? (bs : List UInt8) (i k : Nat) (hk : k < 32) :
    (List.ofFn (blockLo (padded bs) i))[k]? =
      some ((padded bs).getD (64 * i + k) 0) := by
  rw [List.getElem?_ofFn]
  simp only [hk, dite_true]
  congr 1
  exact getD_drop_eq (padded bs) (64 * i) k

private theorem ofFn_blockHi_getElem? (bs : List UInt8) (i k : Nat) (hk : k < 32) :
    (List.ofFn (blockHi (padded bs) i))[k]? =
      some ((padded bs).getD (64 * i + 32 + k) 0) := by
  rw [List.getElem?_ofFn]
  simp only [hk, dite_true]
  congr 1
  exact getD_drop_eq (padded bs) (64 * i + 32) k

/-! ### The carry across a block's halves -/

private theorem classCarryAt_blockLo_gen (bs : List UInt8) {i : Nat}
    (hi : i < blocksOf bs.length) (st : ClassState) (k : Nat) (hk : k ≤ 32) :
    classCarryAt (List.ofFn (blockLo (padded bs) i))
        (classCarryAt (padded bs) st (64 * i)) k =
      classCarryAt (padded bs) st (64 * i + k) := by
  have h1 : classCarryAt (List.ofFn (blockLo (padded bs) i))
        (classCarryAt (padded bs) st (64 * i)) k =
      classCarryAt ((padded bs).drop (64 * i))
        (classCarryAt (padded bs) st (64 * i)) k := by
    rw [← take32_blockLo bs hi]
    rw [← classCarryAt_take]
    rw [List.take_take, Nat.min_eq_left hk]
    exact classCarryAt_take _ _ k
  rw [h1]
  exact (classCarryAt_drop (padded bs) st (64 * i) k).symm

private theorem classCarryAt_blockHi_gen (bs : List UInt8) {i : Nat}
    (hi : i < blocksOf bs.length) (st : ClassState) (m : Nat) (hm : m ≤ 32) :
    classCarryAt (List.ofFn (blockHi (padded bs) i))
        (classCarryAt (padded bs) st (64 * i + 32)) m =
      classCarryAt (padded bs) st (64 * i + 32 + m) := by
  have h1 : classCarryAt (List.ofFn (blockHi (padded bs) i))
        (classCarryAt (padded bs) st (64 * i + 32)) m =
      classCarryAt ((padded bs).drop (64 * i + 32))
        (classCarryAt (padded bs) st (64 * i + 32)) m := by
    rw [← take32_blockHi bs hi]
    rw [← classCarryAt_take]
    rw [List.take_take, Nat.min_eq_left hm]
    exact classCarryAt_take _ _ m
  rw [h1]
  exact (classCarryAt_drop (padded bs) st (64 * i + 32) m).symm

/-- The tail clamp's lane, without a bound on the clamp. -/
private theorem getLsbD_and_limMask_any (m : BitVec 64) (lim k : Nat) (hk : k < 64) :
    (m &&& limMask lim).getLsbD k = (m.getLsbD k && decide (k < lim)) := by
  by_cases hlim : lim < 64
  · exact getLsbD_and_limMask m lim k (by omega)
  · have hsame : limMask lim = limMask 64 := by
      unfold limMask
      rw [ite_eq_right hlim, ite_eq_right (by omega : ¬ (64 : Nat) < 64)]
    rw [hsame, getLsbD_and_limMask m 64 k (by omega),
      decide_eq_true hk, decide_eq_true (by omega : k < lim)]

/-! ### The masks, lane by lane -/

section Lanes
variable (bs : List UInt8)

private theorem specQuote64_lane {i : Nat} (hi : i < blocksOf bs.length) (k : Nat)
    (hk : k < 64) :
    (specQuote64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      isUnescapedQuote (classCarryAt (padded bs) ⟨false, false⟩ (64 * i + k))
        ((padded bs).getD (64 * i + k) 0) := by
  by_cases hk32 : k < 32
  · unfold specQuote64
    rw [classMask64_getLsbD_lo quoteMask _ _ _ hk32,
      quoteMask_getLsbD hk32 (ofFn_blockLo_getElem? bs i k hk32),
      classCarryAt_blockLo_gen bs hi ⟨false, false⟩ k (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specQuote64
    rw [classMask64_getLsbD_hi quoteMask _ _ _ (by omega : m < 32),
      quoteMask_getLsbD (by omega : m < 32) (ofFn_blockHi_getElem? bs i m (by omega)),
      classWindow_carry,
      classCarryAt_blockLo_gen bs hi ⟨false, false⟩ 32 (by omega),
      classCarryAt_blockHi_gen bs hi ⟨false, false⟩ m (by omega)]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]

private theorem specDelimiter64_lane {i : Nat} (k : Nat) (hk : k < 64) :
    (specDelimiter64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      IsDelimB ((padded bs).getD (64 * i + k) 0) := by
  by_cases hk32 : k < 32
  · unfold specDelimiter64
    rw [classMask64_getLsbD_lo delimiterMask _ _ _ hk32,
      delimiterMask_getLsbD hk32 (ofFn_blockLo_getElem? bs i k hk32)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specDelimiter64
    rw [classMask64_getLsbD_hi delimiterMask _ _ _ (by omega : m < 32),
      delimiterMask_getLsbD (by omega : m < 32) (ofFn_blockHi_getElem? bs i m (by omega))]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]

private theorem specInString64_lane {i : Nat} (hi : i < blocksOf bs.length) (k : Nat)
    (hk : k < 64) :
    (specInString64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      inStringAfter (classCarryAt (padded bs) ⟨false, false⟩ (64 * i + k))
        ((padded bs).getD (64 * i + k) 0) := by
  by_cases hk32 : k < 32
  · unfold specInString64
    rw [classMask64_getLsbD_lo inStringMask _ _ _ hk32,
      inStringMask_getLsbD hk32 (ofFn_blockLo_getElem? bs i k hk32),
      classCarryAt_blockLo_gen bs hi ⟨false, false⟩ k (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specInString64
    rw [classMask64_getLsbD_hi inStringMask _ _ _ (by omega : m < 32),
      inStringMask_getLsbD (by omega : m < 32) (ofFn_blockHi_getElem? bs i m (by omega)),
      classWindow_carry,
      classCarryAt_blockLo_gen bs hi ⟨false, false⟩ 32 (by omega),
      classCarryAt_blockHi_gen bs hi ⟨false, false⟩ m (by omega)]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]

private theorem specSpace64_lane {i : Nat} (k : Nat) (hk : k < 64) :
    (specSpace64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      IsSpaceB ((padded bs).getD (64 * i + k) 0) := by
  by_cases hk32 : k < 32
  · unfold specSpace64
    rw [classMask64_getLsbD_lo spaceMask _ _ _ hk32]
    unfold spaceMask
    rw [maskOfListWith_getLsbD hk32 (ofFn_blockLo_getElem? bs i k hk32)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specSpace64
    rw [classMask64_getLsbD_hi spaceMask _ _ _ (by omega : m < 32)]
    unfold spaceMask
    rw [maskOfListWith_getLsbD (by omega : m < 32) (ofFn_blockHi_getElem? bs i m (by omega))]
    have hidx : 64 * i + 32 + m = 64 * i + (m + 32) := by omega
    rw [hidx]

private theorem specScalar64_lane {i : Nat} (hi : i < blocksOf bs.length) (k : Nat)
    (hk : k < 64) :
    (specScalar64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD k =
      scalarAt bs (64 * i + k) := by
  unfold specScalar64 scalarAt
  simp only [alignCarry, alignByte_eq_getD]
  rw [BitLanes.getLsbD_not_of_lt _ hk]
  simp only [BitVec.getLsbD_or]
  rw [specQuote64_lane bs hi k hk, specDelimiter64_lane bs k hk,
    specInString64_lane bs hi k hk, specSpace64_lane bs k hk]

/-- The previous-lane scalar term, as the document reads it. -/
private theorem prevScalar_eq {i : Nat} (hi : i < blocksOf bs.length) (k : Nat) (hk : k < 64) :
    (if k = 0 then stage1PrevS bs i
      else (specScalar64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))).getLsbD (k - 1))
      = (if 64 * i + k = 0 then false else scalarAt bs (64 * i + k - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl]
    by_cases hi0 : i = 0
    · subst hi0
      simp [stage1PrevS]
    · rw [ite_eq_right (by omega : ¬ (64 * i + 0 = 0))]
      unfold stage1PrevS
      rw [ite_eq_right hi0]
      rw [specScalar64_lane bs (i := i - 1) (by omega) 63 (by omega)]
      congr 1
      omega
  · rw [ite_eq_right hk0, ite_eq_right (by omega : ¬ (64 * i + k = 0))]
    rw [specScalar64_lane bs hi (k - 1) (by omega)]
    congr 1
    omega

/-- **The staged word's lane is the document's entry decision.** -/
private theorem stage1Word_lane {i k : Nat} (hi : i < blocksOf bs.length) (hk : k < 64)
    (hjn : 64 * i + k < bs.length) :
    (stage1Word bs i).getLsbD k = entryAt bs (64 * i + k) := by
  have hkl : k < bs.length - 64 * i := by omega
  unfold stage1Word entryAt
  simp only [alignCarry, alignByte_eq_getD]
  rw [getLsbD_and_limMask_any _ _ k hk]
  rw [decide_eq_true hkl, Bool.and_true]
  rw [entry_mask_eq _ _ _ _ k hk]
  rw [specQuote64_lane bs hi k hk, specDelimiter64_lane bs k hk,
    specInString64_lane bs hi k hk, specScalar64_lane bs hi k hk,
    prevScalar_eq bs hi k hk]

end Lanes

/-! ### The set-lane read of the clamped word -/

private theorem setLanes_and_limMask_any (m : BitVec 64) (lim : Nat) :
    BitLanes.setLanes (m &&& limMask lim) =
      (BitLanes.setLanes m).filter (· < lim) := by
  by_cases hlim : lim < 64
  · exact setLanes_and_limMask m lim (by omega)
  · have hsame : limMask lim = limMask 64 := by
      unfold limMask
      rw [ite_eq_right hlim, ite_eq_right (by omega : ¬ (64 : Nat) < 64)]
    rw [hsame, setLanes_and_limMask m 64 (by omega)]
    apply List.filter_congr
    intro k hk
    have hk64 : k < 64 := (BitLanes.mem_setLanes.mp hk).1
    rw [decide_eq_true hk64, decide_eq_true (by omega : k < lim)]

/-! ### The `positionsOf` bounds -/

private theorem positionsOf_pairwise_local (m : BitVec 64) (base : Nat) :
    (positionsOf m base).Pairwise (· < ·) := by
  unfold positionsOf
  exact List.Pairwise.map (fun k : Nat => base + k) (fun a b h => by omega)
    (BitLanes.setLanes_pairwise m)

private theorem positionsOf_mem_bounds (m : BitVec 64) (base q : Nat)
    (hq : q ∈ positionsOf m base) : base ≤ q ∧ q < base + 64 := by
  unfold positionsOf at hq
  rw [List.mem_map] at hq
  obtain ⟨k, hk, rfl⟩ := hq
  have hk64 : k < 64 := (BitLanes.mem_setLanes.mp hk).1
  omega

/-! ### Membership in the entry stream -/

private theorem mem_entryPositions_imp (bs : List UInt8) {x : Nat}
    (hx : x ∈ entryPositions bs) : x < bs.length ∧ entryAt bs x = true := by
  unfold entryPositions at hx
  rw [List.mem_flatten] at hx
  obtain ⟨l, hl, hxl⟩ := hx
  rw [List.mem_map] at hl
  obtain ⟨i, hir, rfl⟩ := hl
  rw [List.mem_range] at hir
  rw [positionsOf, List.mem_map] at hxl
  obtain ⟨k, hk, rfl⟩ := hxl
  have hk64 : k < 64 := (BitLanes.mem_setLanes.mp hk).1
  have hstage : (stage1Word bs i).getLsbD k = true := (BitLanes.mem_setLanes.mp hk).2
  have hset : BitLanes.setLanes (stage1Word bs i) =
      (BitLanes.setLanes (entryMask64 (blockLo (padded bs) i) (blockHi (padded bs) i)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) (stage1PrevS bs i))).filter
        (· < bs.length - 64 * i) := by
    unfold stage1Word
    exact setLanes_and_limMask_any _ _
  have hkf : k ∈ (BitLanes.setLanes (entryMask64 (blockLo (padded bs) i)
      (blockHi (padded bs) i) (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))
      (stage1PrevS bs i))).filter (· < bs.length - 64 * i) := by
    rw [← hset]
    exact hk
  rw [List.mem_filter] at hkf
  have hklim : k < bs.length - 64 * i := by simpa using hkf.2
  constructor
  · omega
  · rw [← stage1Word_lane bs hir hk64 (by omega)]
    exact hstage

private theorem mem_entryPositions_mpr (bs : List UInt8) {x : Nat}
    (hx : x < bs.length) (he : entryAt bs x = true) : x ∈ entryPositions bs := by
  have hxk : 64 * (x / 64) + x % 64 = x := Nat.div_add_mod x 64
  have hk64 : x % 64 < 64 := Nat.mod_lt x (by decide)
  have hib : x / 64 < blocksOf bs.length := by
    unfold blocksOf
    rw [Nat.lt_div_iff_mul_lt (by decide : 0 < 64)]
    omega
  have hstage : (stage1Word bs (x / 64)).getLsbD (x % 64) = true := by
    rw [stage1Word_lane bs hib hk64 (by omega), hxk]
    exact he
  unfold entryPositions
  rw [List.mem_flatten]
  refine ⟨positionsOf (stage1Word bs (x / 64)) (64 * (x / 64)), ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨x / 64, List.mem_range.mpr hib, rfl⟩
  · rw [positionsOf, List.mem_map]
    refine ⟨x % 64, ?_, ?_⟩
    · rw [BitLanes.mem_setLanes]
      exact ⟨hk64, hstage⟩
    · omega

theorem mem_entryPositions_iff (bs : List UInt8) (p : Nat) :
    p ∈ entryPositions bs ↔ p < bs.length ∧ entryAt bs p = true :=
  ⟨fun h => mem_entryPositions_imp bs h, fun h => mem_entryPositions_mpr bs h.1 h.2⟩

/-! ### The stream is strictly increasing -/

theorem entryPositions_pairwise (bs : List UInt8) :
    (entryPositions bs).Pairwise (· < ·) := by
  unfold entryPositions
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    exact positionsOf_pairwise_local _ _
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (l := List.range (blocksOf bs.length)) ?_
      (BitLanes.range_pairwise _)
    intro i j _ _ hij x hx y hy
    have hx' := positionsOf_mem_bounds (stage1Word bs i) (64 * i) x hx
    have hy' := positionsOf_mem_bounds (stage1Word bs j) (64 * j) y hy
    omega

/-! ### A strictly increasing list is its membership filter -/

private theorem eq_of_pairwise_mem_iff {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    symm
    rw [List.eq_nil_iff_forall_not_mem]
    intro a
    rw [← hm a]
    simp
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List Nat) := (hm a).mp (by simp)
      exact absurd this (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁
      rw [List.pairwise_cons] at h₂
      obtain ⟨ha, h₁'⟩ := h₁
      obtain ⟨hb, h₂'⟩ := h₂
      have hab : a = b := by
        have hbmem : b ∈ a :: as := (hm b).mpr (by simp)
        rw [List.mem_cons] at hbmem
        rcases hbmem with h | h
        · exact h.symm
        · have hamb : a ∈ b :: bs := (hm a).mp (by simp)
          rw [List.mem_cons] at hamb
          rcases hamb with h' | h'
          · omega
          · have h1 : a < b := ha b h
            have h2 : b < a := hb a h'
            omega
      subst hab
      simp only [List.cons.injEq, true_and]
      refine ih h₁' h₂' ?_
      intro x
      constructor
      · intro hx
        have hx' : x ∈ a :: bs := (hm x).mp (List.mem_cons_of_mem a hx)
        rw [List.mem_cons] at hx'
        rcases hx' with h | h
        · subst h
          exact absurd (ha x hx) (by omega)
        · exact h
      · intro hx
        have hx' : x ∈ a :: as := (hm x).mpr (List.mem_cons_of_mem a hx)
        rw [List.mem_cons] at hx'
        rcases hx' with h | h
        · subst h
          exact absurd (hb x hx) (by omega)
        · exact h

private theorem range_pairwise_lt (n : Nat) :
    List.Pairwise (fun x y => x < y) (List.range n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rw [List.mem_range] at ha
      omega

/-! ### **The staged entry stream is the document's filter** -/

theorem entryPositions_eq_filter (bs : List UInt8) :
    entryPositions bs = (List.range bs.length).filter (entryAt bs) := by
  refine eq_of_pairwise_mem_iff (entryPositions_pairwise bs)
    (List.Pairwise.filter (entryAt bs) (range_pairwise_lt bs.length)) ?_
  intro x
  rw [mem_entryPositions_iff bs x, List.mem_filter, List.mem_range]

theorem epAt_of_lt_length (bs : List UInt8) {k : Nat}
    (hk : k < (entryPositions bs).length) :
    epAt (entryPositions bs) bs.length k = (entryPositions bs)[k]'hk := by
  unfold epAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-! ### The reference's whitespace skip, as a list scan -/

private def spaceRunL : List UInt8 → Nat
  | [] => 0
  | b :: rest => if IsSpaceB b then spaceRunL rest + 1 else 0

private def skipFromL (bs : List UInt8) (i : Nat) : Nat := i + spaceRunL (bs.drop i)

private def skipGo : List UInt8 → Nat → Nat
  | [], i => i
  | b :: rest, i => if IsSpaceB b then skipGo rest (i + 1) else i

private theorem isQuoteB_false_of_space {b : UInt8} (h : IsSpaceB b = true) :
    IsQuoteB b = false := by
  rw [IsQuoteB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)

private theorem isBackslashB_false_of_space {b : UInt8} (h : IsSpaceB b = true) :
    IsBackslashB b = false := by
  rw [IsBackslashB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)

private theorem isDelimB_false_of_space {b : UInt8} (h : IsSpaceB b = true) :
    IsDelimB b = false := by
  have h1 : b ≠ 0x2C := by intro hb; subst hb; exact absurd h (by decide)
  have h2 : b ≠ 0x3A := by intro hb; subst hb; exact absurd h (by decide)
  have h3 : b ≠ 0x7B := by intro hb; subst hb; exact absurd h (by decide)
  have h4 : b ≠ 0x7D := by intro hb; subst hb; exact absurd h (by decide)
  have h5 : b ≠ 0x5B := by intro hb; subst hb; exact absurd h (by decide)
  have h6 : b ≠ 0x5D := by intro hb; subst hb; exact absurd h (by decide)
  simp [IsDelimB, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
    decide_eq_false h4, decide_eq_false h5, decide_eq_false h6]

private theorem isSpaceB_false_of_delim {b : UInt8} (h : IsDelimB b = true) :
    IsSpaceB b = false := by
  have h1 : b ≠ 0x20 := by intro hb; subst hb; exact absurd h (by decide)
  have h2 : b ≠ 0x09 := by intro hb; subst hb; exact absurd h (by decide)
  have h3 : b ≠ 0x0A := by intro hb; subst hb; exact absurd h (by decide)
  have h4 : b ≠ 0x0D := by intro hb; subst hb; exact absurd h (by decide)
  simp [IsSpaceB, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
    decide_eq_false h4]

private theorem isQuoteB_false_of_delim {b : UInt8} (h : IsDelimB b = true) :
    IsQuoteB b = false := by
  rw [IsQuoteB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)

private theorem isBackslashB_false_of_delim {b : UInt8} (h : IsDelimB b = true) :
    IsBackslashB b = false := by
  rw [IsBackslashB, decide_eq_false_iff_not]
  intro hb
  subst hb
  exact absurd h (by decide)

private theorem isDelimB_false_of_quote {b : UInt8} (h : IsQuoteB b = true) :
    IsDelimB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  rfl

private theorem isBackslashB_false_of_quote {b : UInt8} (h : IsQuoteB b = true) :
    IsBackslashB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  rfl

private theorem isSpaceB_false_of_quote {b : UInt8} (h : IsQuoteB b = true) :
    IsSpaceB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  rfl

private theorem isQuoteB_false_of_backslash {b : UInt8} (h : IsBackslashB b = true) :
    IsQuoteB b = false := by
  rw [IsBackslashB] at h
  have hb : b = 0x5C := of_decide_eq_true h
  subst hb
  rfl

private theorem isDelimB_false_of_backslash {b : UInt8} (h : IsBackslashB b = true) :
    IsDelimB b = false := by
  rw [IsBackslashB] at h
  have hb : b = 0x5C := of_decide_eq_true h
  subst hb
  rfl

private theorem isSpaceB_false_of_backslash {b : UInt8} (h : IsBackslashB b = true) :
    IsSpaceB b = false := by
  rw [IsBackslashB] at h
  have hb : b = 0x5C := of_decide_eq_true h
  subst hb
  rfl

private theorem spaceRun_literal (l : List UInt8) :
    spaceRun (ByteString.literal l) = spaceRunL l := by
  induction l with
  | nil => rw [show ByteString.literal [] = ByteString.empty from rfl, spaceRun_empty]; rfl
  | cons b rest ih =>
      rw [show ByteString.literal (b :: rest) = ByteString.cons b (ByteString.literal rest)
        from rfl]
      rw [spaceRun_cons, ih]
      rfl

private theorem skipFrom_literal_eq (bs : List UInt8) (i : Nat) :
    skipFrom (ByteString.literal bs) i = skipFromL bs i := by
  rw [skipFrom_def, skipFromL]
  rw [show (ByteString.literal bs).drop i = ByteString.literal (bs.drop i) from rfl,
    spaceRun_literal]

private theorem skipGo_eq (l : List UInt8) (i : Nat) : skipGo l i = i + spaceRunL l := by
  induction l generalizing i with
  | nil => rfl
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb, ih (i + 1)]
        simp only [spaceRunL, hb, ite_true]
        omega
      · rw [ite_eq_right hb]
        simp [spaceRunL, hb]

private theorem skipFromL_eq_skipGo (bs : List UInt8) (i : Nat) :
    skipFromL bs i = skipGo (bs.drop i) i := by
  rw [skipFromL, skipGo_eq]

private theorem skipGo_ge (l : List UInt8) (i : Nat) : i ≤ skipGo l i := by
  induction l generalizing i with
  | nil => simp [skipGo]
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb]; have := ih (i + 1); omega
      · rw [ite_eq_right hb]; simp

private theorem skipGo_le (l : List UInt8) (i : Nat) : skipGo l i ≤ i + l.length := by
  induction l generalizing i with
  | nil => simp [skipGo]
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb]; have := ih (i + 1); simp only [List.length_cons]; omega
      · rw [ite_eq_right hb]; simp

private theorem padded_getD_eq {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    (padded bs).getD j 0 = bs.getD j 0 := by
  unfold padded
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  rw [ite_eq_left (by simpa using hj)]

private theorem alignByte_of_lt {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    alignByte bs j = bs.getD j 0 := by
  simpa [alignByte] using padded_getD_eq hj

private theorem padded_length_ge (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    j < (padded bs).length := by
  rw [padded_length]
  have := blocksOf_le bs.length
  omega

private theorem alignCarry_eq_alignList (bs : List UInt8) {j : Nat} (hj : j ≤ bs.length) :
    alignCarry bs j = classCarryAt bs ⟨false, false⟩ j := by
  unfold alignCarry
  unfold classCarryAt
  rw [show padded bs = bs ++ List.replicate (64 * blocksOf bs.length - bs.length) 0 from rfl,
    List.take_append_of_le_length hj]

private theorem alignCarry_succ (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    alignCarry bs (j + 1) =
      classStep (alignCarry bs j) (alignByte bs j) := by
  unfold alignCarry
  rw [classCarryAt_succ]
  have hpj : j < (padded bs).length := padded_length_ge bs hj
  have hget : (padded bs)[j]? = some ((padded bs).getD j 0) := by
    rw [List.getElem?_eq_getElem hpj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpj]
    rfl
  rw [hget]
  rfl

private theorem getD_drop_idx (l : List UInt8) (i k : Nat) :
    (l.drop i).getD k 0 = l.getD (i + k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem skipGo_spaces {l : List UInt8} {i k : Nat} (hik : i ≤ k)
    (hkt : k < skipGo l i) :
    IsSpaceB (l.getD (k - i) 0) = true := by
  induction l generalizing i k with
  | nil => simp [skipGo] at hkt; omega
  | cons b rest ih =>
      rw [skipGo] at hkt
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb] at hkt
        by_cases hki : k = i
        · subst hki
          simpa using hb
        · have hgt : i + 1 ≤ k := by omega
          have hidx : k - i = (k - (i + 1)) + 1 := by omega
          rw [hidx]
          simpa using ih hgt hkt
      · rw [ite_eq_right hb] at hkt
        omega

private theorem skipGo_stop {l : List UInt8} {i : Nat} (h : skipGo l i < i + l.length) :
    IsSpaceB (l.getD (skipGo l i - i) 0) = false := by
  induction l generalizing i with
  | nil => simp [skipGo] at h
  | cons b rest ih =>
      rw [skipGo] at h
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb] at h
        have h' : skipGo rest (i + 1) < (i + 1) + rest.length := by
          simp only [List.length_cons] at h; omega
        have hidx : skipGo rest (i + 1) - i = (skipGo rest (i + 1) - (i + 1)) + 1 := by
          have := skipGo_ge rest (i + 1); omega
        rw [show skipGo (b :: rest) i = skipGo rest (i + 1) from by rw [skipGo, ite_eq_left hb]]
        rw [hidx]
        simpa using ih h'
      · have hbf : IsSpaceB b = false := by
          cases hbb : IsSpaceB b <;> simp_all
        have hval : skipGo (b :: rest) i = i := by rw [skipGo, ite_eq_right hb]
        rw [hval]
        simpa using hbf

private theorem skipGo_eq_of {l : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hjl : j ≤ i + l.length)
    (hspace : ∀ k, i ≤ k → k < j → IsSpaceB (l.getD (k - i) 0) = true)
    (hstop : j = i + l.length ∨ IsSpaceB (l.getD (j - i) 0) = false) :
    skipGo l i = j := by
  induction l generalizing i j with
  | nil =>
      have hji : j ≤ i := by simpa using hjl
      have : j = i := by omega
      simp [skipGo, this]
  | cons b rest ih =>
      rw [skipGo]
      by_cases hb : IsSpaceB b = true
      · rw [ite_eq_left hb]
        have hji : i < j := by
          rcases hstop with hstop | hstop
          · simp only [List.length_cons] at hstop; omega
          · by_cases hlt : i < j
            · exact hlt
            · exfalso
              have hje : j = i := by omega
              subst hje
              simp only [Nat.sub_self] at hstop
              change IsSpaceB b = false at hstop
              rw [hb] at hstop
              simp at hstop
        refine ih (i := i + 1) (j := j) (by omega) ?_ ?_ ?_
        · simp only [List.length_cons] at hjl; omega
        · intro k hik hkj
          have hk := hspace k (by omega) hkj
          have hidx : k - i = (k - (i + 1)) + 1 := by omega
          rw [hidx] at hk
          simpa using hk
        · rcases hstop with hstop | hstop
          · left
            simp only [List.length_cons] at hstop; omega
          · right
            have hidx : j - i = (j - (i + 1)) + 1 := by omega
            simpa [hidx] using hstop
      · rw [ite_eq_right hb]
        have hj : j = i := by
          by_cases hlt : i < j
          · have hsp := hspace i (by omega) hlt
            have hsp' : IsSpaceB b = true := by simpa using hsp
            exact absurd hsp' hb
          · omega
        exact hj.symm

private theorem skipFromL_ge (bs : List UInt8) (i : Nat) : i ≤ skipFromL bs i := by
  rw [skipFromL_eq_skipGo]
  exact skipGo_ge _ _

private theorem skipFromL_le {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length) :
    skipFromL bs i ≤ bs.length := by
  rw [skipFromL_eq_skipGo]
  have h := skipGo_le (bs.drop i) i
  rw [List.length_drop] at h
  omega

private theorem skipFromL_spaces {bs : List UInt8} {i k : Nat} (hik : i ≤ k)
    (hkt : k < skipFromL bs i) :
    IsSpaceB (bs.getD k 0) = true := by
  rw [skipFromL_eq_skipGo] at hkt
  have h := skipGo_spaces hik hkt
  rw [getD_drop_idx] at h
  rwa [show i + (k - i) = k from by omega] at h

private theorem skipFromL_stop {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length)
    (hlt : skipFromL bs i < bs.length) :
    IsSpaceB (bs.getD (skipFromL bs i) 0) = false := by
  rw [skipFromL_eq_skipGo] at hlt ⊢
  have h := skipGo_stop (l := bs.drop i) (i := i) (by
    rw [List.length_drop]; omega)
  rw [getD_drop_idx] at h
  rwa [show i + (skipGo (bs.drop i) i - i) = skipGo (bs.drop i) i from by
    have := skipGo_ge (bs.drop i) i; omega] at h

private theorem skipFromL_eq_of {bs : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hjn : j ≤ bs.length)
    (hspace : ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true)
    (hstop : j = bs.length ∨ IsSpaceB (bs.getD j 0) = false) :
    skipFromL bs i = j := by
  rw [skipFromL_eq_skipGo]
  apply skipGo_eq_of hij (by rw [List.length_drop]; omega)
  · intro k hik hkj
    have hk := hspace k hik hkj
    rw [getD_drop_idx]
    rwa [show i + (k - i) = k from by omega]
  · rcases hstop with hstop | hstop
    · left
      rw [hstop, List.length_drop]
      omega
    · right
      rw [getD_drop_idx]
      rwa [show i + (j - i) = j from by omega]

/-! ### The end of the input and the literal's space span -/

private theorem literal_getElem?_getD {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    (ByteString.literal bs)[k]? = some (bs.getD k 0) := by
  rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList, ByteString.data_toList_literal,
    List.getElem?_eq_getElem hk]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private theorem spaceAt_literal_iff {bs : List UInt8} {i j : Nat} (hjn : j ≤ bs.length) :
    SpaceAt (ByteString.literal bs) i j ↔
      i ≤ j ∧ ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true := by
  unfold SpaceAt
  constructor
  · rintro ⟨hij, hall⟩
    refine ⟨hij, fun k hik hkj => ?_⟩
    exact hall k _ hik hkj (literal_getElem?_getD (by omega))
  · rintro ⟨hij, hall⟩
    refine ⟨hij, fun k b hik hkj hb => ?_⟩
    have hk : k < bs.length := by omega
    have hval : b = bs.getD k 0 := by
      rw [literal_getElem?_getD hk] at hb
      exact (Option.some.inj hb).symm
    rw [hval]
    exact hall k hik hkj

private theorem skipFromL_eq_length_iff_list {bs : List UInt8} {i : Nat}
    (hi : i ≤ bs.length) :
    skipFromL bs i = bs.length ↔
      ∀ k, i ≤ k → k < bs.length → IsSpaceB (bs.getD k 0) = true := by
  constructor
  · intro h k hik hkn
    exact skipFromL_spaces (bs := bs) hik (by rw [h]; exact hkn)
  · intro h
    exact skipFromL_eq_of hi (by omega) h (Or.inl rfl)

private theorem skipFromL_eq_length_iff {bs : List UInt8} {i : Nat}
    (hi : i ≤ bs.length) :
    skipFromL bs i = bs.length ↔ SpaceAt (ByteString.literal bs) i bs.length := by
  rw [skipFromL_eq_length_iff_list hi, spaceAt_literal_iff (by omega)]
  exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩

private theorem skipFromL_eq_self_of_ge {bs : List UInt8} {i : Nat} (hi : bs.length ≤ i) :
    skipFromL bs i = i := by
  unfold skipFromL
  rw [List.drop_eq_nil_of_le hi]
  rfl

private theorem skipFromL_stop_or {bs : List UInt8} {i : Nat} (hi : i ≤ bs.length) :
    skipFromL bs i = bs.length ∨
      (skipFromL bs i < bs.length ∧
        IsSpaceB (bs.getD (skipFromL bs i) 0) = false) := by
  by_cases h : skipFromL bs i = bs.length
  · exact Or.inl h
  · refine Or.inr ⟨by
      have := skipFromL_le hi
      omega, ?_⟩
    exact skipFromL_stop hi (by
      have := skipFromL_le hi
      omega)

/-! ### The carry at list positions -/

private theorem classStep_initial_space {b : UInt8} (h : IsSpaceB b = true) :
    classStep (⟨false, false⟩ : ClassState) b = ⟨false, false⟩ := by
  have hq := isQuoteB_false_of_space h
  have hb := isBackslashB_false_of_space h
  simp [classStep, isUnescapedQuote, inStringAfter, hq, hb]

private theorem foldl_classStep_initial_of_spaces {l : List UInt8}
    (h : ∀ k, k < l.length → IsSpaceB (l.getD k 0) = true) :
    l.foldl classStep ⟨false, false⟩ = ⟨false, false⟩ := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
      rw [List.foldl_cons]
      have hb : IsSpaceB b = true := by simpa using h 0 (by simp)
      rw [classStep_initial_space hb]
      apply ih
      intro k hk
      have := h (k + 1) (by simp [hk])
      simpa using this

private theorem getD_take {l : List UInt8} {n k : Nat} (hk : k < n) :
    (l.take n).getD k 0 = l.getD k 0 := by
  by_cases hklen : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left hk]
  · have hklen' : l.length ≤ k := by omega
    have hlen : (l.take n).length ≤ k := by
      rw [List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hlen, List.getElem?_eq_none hklen']

private theorem classCarryAt_initial_of_spaces {bs : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hstate : classCarryAt bs ⟨false, false⟩ i = ⟨false, false⟩)
    (hsp : ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true) :
    classCarryAt bs ⟨false, false⟩ j = ⟨false, false⟩ := by
  have hsplit : classCarryAt bs ⟨false, false⟩ j =
      classCarryAt (bs.drop i) (classCarryAt bs ⟨false, false⟩ i) (j - i) := by
    calc classCarryAt bs ⟨false, false⟩ j
        = classCarryAt bs ⟨false, false⟩ (i + (j - i)) := by
          rw [show i + (j - i) = j from by omega]
      _ = classCarryAt (bs.drop i) (classCarryAt bs ⟨false, false⟩ i) (j - i) :=
          classCarryAt_drop bs ⟨false, false⟩ i (j - i)
  rw [hsplit, hstate]
  unfold classCarryAt
  apply foldl_classStep_initial_of_spaces
  intro k hk
  rw [getD_take (n := j - i) (by
    rw [List.length_take] at hk; omega)]
  rw [getD_drop_idx]
  exact hsp (i + k) (by omega) (by
    rw [List.length_take] at hk; omega)

private theorem alignCarry_initial_of_spaces {bs : List UInt8} {i j : Nat} (hij : i ≤ j)
    (hjn : j ≤ bs.length)
    (hstate : alignCarry bs i = ⟨false, false⟩)
    (hsp : ∀ k, i ≤ k → k < j → IsSpaceB (bs.getD k 0) = true) :
    alignCarry bs j = ⟨false, false⟩ := by
  rw [alignCarry_eq_alignList bs (j := i) (by omega)] at hstate
  rw [alignCarry_eq_alignList bs (j := j) (by omega)]
  exact classCarryAt_initial_of_spaces hij hstate hsp

/-! ### Head-of-filter facts on a range -/

private theorem headD_filter_range_spec {P : Nat → Bool} {n j : Nat}
    (h : ((List.range n).filter P).headD n = j) (hjn : j < n) :
    P j = true ∧ ∀ q, q < j → P q = false := by
  have hpw := List.Pairwise.filter P (range_pairwise_lt n)
  have hnonempty : (List.range n).filter P ≠ [] := by
    intro hnil
    rw [hnil] at h
    simp [List.headD] at h
    omega
  cases hlist : (List.range n).filter P with
  | nil => exact absurd hlist hnonempty
  | cons a rest =>
      have haj : a = j := by
        rw [hlist] at h
        simpa [List.headD] using h
      subst a
      rw [hlist] at hpw
      have hmemj : j ∈ List.filter P (List.range n) := by
        rw [hlist]
        exact List.mem_cons_self ..
      have hPj : P j = true := (List.mem_filter.mp hmemj).2
      refine ⟨hPj, fun q hq => ?_⟩
      by_cases hPq : P q = true
      · have hqmem : q ∈ List.filter P (List.range n) := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨by omega, hPq⟩
        rw [hlist] at hqmem
        rcases List.mem_cons.mp hqmem with hqj | hqrest
        · omega
        · have hlt := (List.pairwise_cons.mp hpw).1 q hqrest
          omega
      · cases hb : P q <;> simp_all

private theorem headD_filter_range_length_spec {P : Nat → Bool} {n : Nat}
    (h : ((List.range n).filter P).headD n = n) :
    ∀ q, q < n → P q = false := by
  intro q hqn
  by_cases hP : P q = true
  · exfalso
    have hmem : q ∈ (List.range n).filter P := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hqn, hP⟩
    cases hlist : (List.range n).filter P with
    | nil => rw [hlist] at hmem; simp at hmem
    | cons a t =>
        rw [hlist] at h
        simp [List.headD] at h
        have ha : a ∈ (List.range n).filter P := by
          rw [hlist]
          exact List.mem_cons_self ..
        have hlt := (List.mem_filter.mp ha).1
        rw [List.mem_range] at hlt
        omega
  · cases hv : P q <;> simp_all

private theorem headD_filter_range_le {P : Nat → Bool} {n : Nat} :
    ((List.range n).filter P).headD n ≤ n := by
  cases hf : (List.range n).filter P with
  | nil => simp [List.headD]
  | cons a t =>
      have ha : a ∈ (List.range n).filter P := by
        rw [hf]
        exact List.mem_cons_self ..
      have hlt := (List.mem_filter.mp ha).1
      rw [List.mem_range] at hlt
      simp [List.headD]
      omega

private theorem headD_filter_range_spec_or {P : Nat → Bool} {n m : Nat}
    (hm : m = ((List.range n).filter P).headD n) :
    (m = n ∨ (m < n ∧ P m = true)) ∧ ∀ q, q < m → P q = false := by
  subst hm
  by_cases h : ((List.range n).filter P).headD n = n
  · exact ⟨Or.inl h, fun q hq =>
      headD_filter_range_length_spec (P := P) (n := n) h q (by omega)⟩
  · have hlt : ((List.range n).filter P).headD n < n := by
      have := headD_filter_range_le (P := P) (n := n)
      omega
    obtain ⟨hP, hnone⟩ := headD_filter_range_spec (P := P) (n := n) rfl hlt
    exact ⟨Or.inr ⟨hlt, hP⟩, hnone⟩

private theorem headD_filter_range_zero {P : Nat → Bool} {m : Nat} (hm : 0 < m)
    (hP : P 0 = true) : ((List.range m).filter P).headD m = 0 := by
  have hmem0 : 0 ∈ (List.range m).filter P := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hm, hP⟩
  cases hf : (List.range m).filter P with
  | nil => rw [hf] at hmem0; simp at hmem0
  | cons a t =>
      have hhead : (a :: t).headD m = a := rfl
      rw [hhead]
      have hpw : (a :: t).Pairwise (· < ·) := by
        rw [← hf]
        exact List.Pairwise.filter P (range_pairwise_lt m)
      have h0 : 0 ∈ a :: t := by
        rw [← hf]
        exact hmem0
      rcases List.mem_cons.mp h0 with h | h
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw).1 0 h
        omega

private theorem drop_succ_filter_gt : ∀ (l : List Nat),
    List.Pairwise (fun x y => x < y) l →
    ∀ k p, l[k]? = some p →
      l.drop (k + 1) = l.filter (fun x => decide (p < x))
  | [], hpw, k, p, hp => by simp at hp
  | a :: t, hpw, k, p, hp => by
      obtain ⟨halt, hpwt⟩ := List.pairwise_cons.mp hpw
      cases k with
      | zero =>
          have hap : a = p := by simpa using hp
          subst p
          show t = (a :: t).filter (fun x => decide (a < x))
          rw [List.filter_cons_of_neg (by simp)]
          exact (List.filter_eq_self.mpr (fun x hx => decide_eq_true (halt x hx))).symm
      | succ j =>
          have htj : t[j]? = some p := by simpa using hp
          have hat : a < p := by
            have hmem : p ∈ t := List.mem_of_getElem? htj
            exact halt p hmem
          show t.drop (j + 1) = (a :: t).filter (fun x => decide (p < x))
          rw [List.filter_cons_of_neg (p := fun x => decide (p < x)) (a := a)]
          · exact drop_succ_filter_gt t hpwt j p htj
          · rw [decide_eq_false (show ¬ p < a from by omega)]
            simp

private theorem getD_headD_drop (l : List Nat) (k d : Nat) :
    l.getD k d = (l.drop k).headD d := by
  rw [List.getD_eq_getElem?_getD]
  have hget : l[k]? = (l.drop k)[0]? := by
    rw [List.getElem?_drop]
    congr 1
  rw [hget]
  cases h : l.drop k with
  | nil => rfl
  | cons a t => rfl

private theorem filter_first_of_lt {P : Nat → Bool} {p j n : Nat}
    (_hpj : p < j) (hjn : j < n) (hP : P j = true)
    (hnone : ∀ q, p < q → q < j → P q = false)
    (hpfalse : ∀ q, q ≤ p → P q = false) :
    ((List.range n).filter P).headD n = j := by
  have hsplit : List.range n =
      List.range (j + 1) ++ List.map (fun t => (j + 1) + t) (List.range (n - (j + 1))) := by
    rw [← List.range_add]
    congr 1
    omega
  rw [hsplit, List.filter_append]
  have hleft : (List.range (j + 1)).filter P = [j] := by
    rw [List.range_succ, List.filter_append]
    have hz : (List.range j).filter P = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hPq
      rw [List.mem_range] at hq
      by_cases hqp : q ≤ p
      · have hf := hpfalse q hqp; rw [hf] at hPq; simp at hPq
      · have hf := hnone q (by omega) hq; rw [hf] at hPq; simp at hPq
    rw [hz, List.nil_append, List.filter_cons_of_pos hP]
    simp
  rw [hleft]
  simp [List.headD]

private theorem filter_first_none {P : Nat → Bool} {p n : Nat}
    (hnone : ∀ q, p < q → q < n → P q = false)
    (hpfalse : ∀ q, q ≤ p → P q = false) :
    ((List.range n).filter P).headD n = n := by
  have hnil : (List.range n).filter P = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq hPq
    rw [List.mem_range] at hq
    by_cases hqp : q ≤ p
    · have hf := hpfalse q hqp; rw [hf] at hPq; simp at hPq
    · have hf := hnone q (by omega) hq; rw [hf] at hPq; simp at hPq
  rw [hnil]
  rfl

/-! ### The first entry from a position, as a generic search -/

private def firstFrom (P : Nat → Bool) (n i : Nat) : Nat :=
  i + ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)

private theorem firstFrom_ge (P : Nat → Bool) (n i : Nat) : i ≤ firstFrom P n i := by
  unfold firstFrom
  omega

private theorem firstFrom_le (P : Nat → Bool) (n i : Nat) (hi : i ≤ n) :
    firstFrom P n i ≤ n := by
  unfold firstFrom
  have h := headD_filter_range_le (P := fun t => P (i + t)) (n := n - i)
  omega

private theorem firstFrom_none_before (P : Nat → Bool) (n i : Nat) (_hi : i ≤ n)
    {j : Nat} (hij : i ≤ j) (hjl : j < firstFrom P n i) : P j = false := by
  unfold firstFrom at hjl
  have hspec := headD_filter_range_spec_or (P := fun t => P (i + t)) (n := n - i)
    (m := ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)) rfl
  have hidx : j - i <
      ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i) := by omega
  have h := hspec.2 (j - i) hidx
  rwa [show i + (j - i) = j from by omega] at h

private theorem firstFrom_stop (P : Nat → Bool) (n i : Nat) (hi : i ≤ n) :
    firstFrom P n i = n ∨ P (firstFrom P n i) = true := by
  unfold firstFrom
  have hspec := headD_filter_range_spec_or (P := fun t => P (i + t)) (n := n - i)
    (m := ((List.range (n - i)).filter (fun t => P (i + t))).headD (n - i)) rfl
  rcases hspec.1 with h | ⟨_, hP⟩
  · left
    rw [h]
    omega
  · right
    exact hP

private theorem firstFrom_eq_of (P : Nat → Bool) (n i t : Nat)
    (hin : i ≤ t) (htn : t ≤ n)
    (hnone : ∀ q, i ≤ q → q < t → P q = false)
    (hstop : t = n ∨ P t = true) : firstFrom P n i = t := by
  unfold firstFrom
  by_cases hti : t = i
  · subst t
    by_cases hin_eq : i = n
    · subst i
      rw [Nat.sub_self]
      simp
    · have hP : P i = true := by
        rcases hstop with h | h
        · omega
        · exact h
      have hm0 : 0 < n - i := by omega
      have hz := headD_filter_range_zero (P := fun s => P (i + s)) hm0
        (by simpa using hP)
      rw [hz]
      omega
  · have hit : i < t := by omega
    have hP0 : P (i + 0) = false := by
      simpa using hnone i (by omega) hit
    by_cases htn' : t = n
    · have hnil : (List.range (n - i)).filter (fun s => P (i + s)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro s hs
        rw [List.mem_range] at hs
        rw [hnone (i + s) (by omega) (by omega)]
        simp
      rw [hnil]
      simp [List.headD]
      omega
    · have htlt : t < n := by omega
      have hjt : t - i < n - i := by omega
      have hj0 : 0 < t - i := by omega
      have hPt : P (i + (t - i)) = true := by
        rcases hstop with h | h
        · omega
        · rwa [show i + (t - i) = t from by omega]
      have hfalse : ∀ q, 0 < q → q < t - i → P (i + q) = false := by
        intro q _ hq
        exact hnone (i + q) (by omega) (by omega)
      have hres := filter_first_of_lt (P := fun s => P (i + s)) (p := 0)
        (j := t - i) (n := n - i) hj0 hjt hPt hfalse (fun q hq => by
          have hq0 : q = 0 := by omega
          subst hq0
          exact hP0)
      rw [hres]
      omega

private theorem firstEntryFrom_ge (bs : List UInt8) (i : Nat) :
    i ≤ firstEntryFrom bs i := firstFrom_ge (entryAt bs) bs.length i

private theorem firstEntryFrom_le (bs : List UInt8) (i : Nat) (hi : i ≤ bs.length) :
    firstEntryFrom bs i ≤ bs.length := firstFrom_le (entryAt bs) bs.length i hi

private theorem firstEntryFrom_none_before (bs : List UInt8) (i : Nat) (hi : i ≤ bs.length)
    {j : Nat} (hij : i ≤ j) (hjl : j < firstEntryFrom bs i) : entryAt bs j = false :=
  firstFrom_none_before (entryAt bs) bs.length i hi hij hjl

private theorem firstEntryFrom_stop (bs : List UInt8) (i : Nat) (hi : i ≤ bs.length) :
    firstEntryFrom bs i = bs.length ∨ entryAt bs (firstEntryFrom bs i) = true :=
  firstFrom_stop (entryAt bs) bs.length i hi

private theorem firstEntryFrom_eq_of (bs : List UInt8) {i t : Nat}
    (hit : i ≤ t) (htn : t ≤ bs.length)
    (hnone : ∀ j, i ≤ j → j < t → entryAt bs j = false)
    (hstop : t = bs.length ∨ entryAt bs t = true) : firstEntryFrom bs i = t :=
  firstFrom_eq_of (entryAt bs) bs.length i t hit htn hnone hstop

private theorem firstEntryFrom_length (bs : List UInt8) :
    firstEntryFrom bs bs.length = bs.length :=
  firstEntryFrom_eq_of bs (i := bs.length) (t := bs.length) (by omega) (by omega)
    (fun j hj hlt => by omega) (Or.inl rfl)

private theorem scalarRunEnd_ge (bs : List UInt8) (p : Nat) :
    p ≤ scalarRunEnd bs p := firstFrom_ge (fun j => !scalarAt bs j) bs.length p

private theorem scalarRunEnd_le (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length) :
    scalarRunEnd bs p ≤ bs.length := firstFrom_le (fun j => !scalarAt bs j) bs.length p hp

private theorem scalarRunEnd_scalar_before (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length)
    {j : Nat} (hpj : p ≤ j) (hj : j < scalarRunEnd bs p) : scalarAt bs j = true := by
  have h := firstFrom_none_before (fun j => !scalarAt bs j) bs.length p hp hpj hj
  simpa using h

private theorem scalarRunEnd_stop (bs : List UInt8) {p : Nat} (hp : p ≤ bs.length) :
    scalarRunEnd bs p = bs.length ∨ scalarAt bs (scalarRunEnd bs p) = false := by
  have heq : scalarRunEnd bs p = firstFrom (fun j => !scalarAt bs j) bs.length p := rfl
  rw [heq]
  simpa using firstFrom_stop (fun j => !scalarAt bs j) bs.length p hp

private theorem scalarRunEnd_length (bs : List UInt8) :
    scalarRunEnd bs bs.length = bs.length :=
  firstFrom_eq_of (fun j => !scalarAt bs j) bs.length bs.length bs.length
    (by omega) (by omega) (fun j hj hlt => by omega) (Or.inl rfl)

/-! ### The byte past the document -/

private theorem alignByte_zero_of_ge {bs : List UInt8} {j : Nat} (hj : bs.length ≤ j) :
    alignByte bs j = 0 := by
  unfold alignByte padded
  rw [List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_right (by omega : ¬ j < bs.length), List.getElem?_replicate]
  by_cases h : j - bs.length < 64 * blocksOf bs.length - bs.length <;> simp [h]

/-! ### Entry and scalar at one position -/

private theorem scalarAt_eq_false_of_space {bs : List UInt8} {j : Nat}
    (h : IsSpaceB ((padded bs).getD j 0) = true) :
    scalarAt bs j = false := by
  have h' : IsSpaceB ((padded bs)[j]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using h
  have hq := isQuoteB_false_of_space h'
  have hd := isDelimB_false_of_space h'
  simp [scalarAt, alignByte, isUnescapedQuote, inStringAfter, hq, hd, h']

private theorem entryAt_eq_false_of_space {bs : List UInt8} {j : Nat}
    (h : IsSpaceB ((padded bs).getD j 0) = true) :
    entryAt bs j = false := by
  have h' : IsSpaceB ((padded bs)[j]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using h
  have hq := isQuoteB_false_of_space h'
  have hd := isDelimB_false_of_space h'
  have hsc := scalarAt_eq_false_of_space h
  simp [entryAt, alignByte, isUnescapedQuote, inStringAfter, hq, hd, hsc]

private theorem entryAt_of_initial {bs : List UInt8} {j : Nat} (hpos : 0 < j)
    (hstate : alignCarry bs j = ⟨false, false⟩)
    (hns : IsSpaceB ((padded bs).getD j 0) = false)
    (hprev : scalarAt bs (j - 1) = false) :
    entryAt bs j = true := by
  have hns' : IsSpaceB ((padded bs)[j]?.getD 0) = false := by
    simpa [List.getD_eq_getElem?_getD] using hns
  by_cases hq : IsQuoteB ((padded bs)[j]?.getD 0) = true
  · have huch : isUnescapedQuote (⟨false, false⟩ : ClassState) ((padded bs)[j]?.getD 0) = true := by
      simp [isUnescapedQuote, hq]
    simp [entryAt, alignByte, hstate, huch]
  · have hqf : IsQuoteB ((padded bs)[j]?.getD 0) = false := by
      cases hv : IsQuoteB ((padded bs)[j]?.getD 0) <;> simp_all
    by_cases hd : IsDelimB ((padded bs)[j]?.getD 0) = true
    · have hinsa : inStringAfter (⟨false, false⟩ : ClassState) ((padded bs)[j]?.getD 0) = false := by
        simp [inStringAfter, isUnescapedQuote, hqf]
      simp [entryAt, alignByte, hstate, isUnescapedQuote, hqf, hd, hinsa]
    · have hdf : IsDelimB ((padded bs)[j]?.getD 0) = false := by
        cases hv : IsDelimB ((padded bs)[j]?.getD 0) <;> simp_all
      have hsc : scalarAt bs j = true := by
        simp [scalarAt, alignByte, isUnescapedQuote, inStringAfter, hstate, hqf, hdf, hns']
      have hif : (if j = 0 then false else scalarAt bs (j - 1)) = false := by
        simp [show j ≠ 0 from by omega, hprev]
      simp [entryAt, alignByte, hstate, isUnescapedQuote, hqf, hdf, hsc, hif]

private theorem entryAt_of_scalarEnd {bs : List UInt8} {r : Nat}
    (hins : (alignCarry bs r).inside = false)
    (hns : IsSpaceB ((padded bs).getD r 0) = false)
    (hsc : scalarAt bs r = false) :
    entryAt bs r = true := by
  have hns' : IsSpaceB ((padded bs)[r]?.getD 0) = false := by
    simpa [List.getD_eq_getElem?_getD] using hns
  by_cases hA : isUnescapedQuote (alignCarry bs r) ((padded bs)[r]?.getD 0) = true
  · simp [entryAt, alignByte, hA]
  · have hAf : isUnescapedQuote (alignCarry bs r) ((padded bs)[r]?.getD 0) = false := by
      cases h : isUnescapedQuote (alignCarry bs r) ((padded bs)[r]?.getD 0) <;> simp_all
    have hinsa : inStringAfter (alignCarry bs r) ((padded bs)[r]?.getD 0) = false := by
      simp [inStringAfter, hAf, hins]
    have hB : IsDelimB ((padded bs)[r]?.getD 0) = true := by
      cases hb : IsDelimB ((padded bs)[r]?.getD 0) with
      | true => rfl
      | false =>
          have hstrue : scalarAt bs r = true := by
            simp [scalarAt, alignByte, hAf, hb, hinsa, hns']
          rw [hstrue] at hsc
          simp at hsc
    simp [entryAt, alignByte, hAf, hB, hinsa, hsc]

private theorem classStep_oddRun_eq_false_of_not_backslash {st : ClassState} {b : UInt8}
    (h : IsBackslashB b = false) :
    (classStep st b).oddRun = false := by
  simp [classStep, h]

private theorem classStep_oddRun_true_imp_backslash {st : ClassState} {b : UInt8}
    (h : (classStep st b).oddRun = true) :
    IsBackslashB b = true := by
  by_cases hb : IsBackslashB b = true
  · exact hb
  · have hbf : IsBackslashB b = false := by
      cases hv : IsBackslashB b with
      | true => exact absurd hv hb
      | false => rfl
    have hf : (classStep st b).oddRun = false :=
      classStep_oddRun_eq_false_of_not_backslash hbf
    rw [hf] at h
    simp at h

private theorem classStep_delim_initial {st : ClassState} {b : UInt8}
    (hd : IsDelimB b = true) (hins : inStringAfter st b = false) :
    classStep st b = ⟨false, false⟩ := by
  have hbs := isBackslashB_false_of_delim hd
  simp [classStep, hins, hbs]

private theorem classStep_quoteClose_initial {st : ClassState} {b : UInt8}
    (hq : IsQuoteB b = true) (hins : st.inside = true)
    (huch : isUnescapedQuote st b = true) :
    classStep st b = ⟨false, false⟩ := by
  have hbs := isBackslashB_false_of_quote hq
  have hodd : st.oddRun = false := by
    cases hh : st.oddRun with
    | false => rfl
    | true =>
        have := huch
        simp [isUnescapedQuote, hq, hh] at this
  have hinsa : inStringAfter st b = false := by
    simp [inStringAfter, isUnescapedQuote, hq, hins, hodd]
  simp [classStep, hinsa, hbs]

private theorem classStep_quoteOpen_state {st : ClassState} {b : UInt8}
    (hq : IsQuoteB b = true) (hins : st.inside = false)
    (huch : isUnescapedQuote st b = true) :
    classStep st b = ⟨true, false⟩ := by
  have hbs := isBackslashB_false_of_quote hq
  have hodd : st.oddRun = false := by
    cases hh : st.oddRun with
    | false => rfl
    | true =>
        have := huch
        simp [isUnescapedQuote, hq, hh] at this
  simp [classStep, inStringAfter, isUnescapedQuote, hq, hins, hodd, hbs]

private theorem alignCarry_inside_true_of_no_entry_go (bs : List UInt8) :
    ∀ (q d : Nat), q + d ≤ bs.length →
      (alignCarry bs q).inside = true →
      (∀ r, q ≤ r → r < q + d → entryAt bs r = false) →
      (alignCarry bs (q + d)).inside = true := by
  intro q d
  induction d with
  | zero => intro _ h _; simpa using h
  | succ d ih =>
      intro hlen hq hnone
      have hprev : (alignCarry bs (q + d)).inside = true :=
        ih (by omega) hq (fun r hr hrd => hnone r hr (by omega))
      have hlt : q + d < bs.length := by omega
      have hstep := alignCarry_succ bs (j := q + d) hlt
      have hentry := hnone (q + d) (by omega) (by omega)
      have hA : isUnescapedQuote (alignCarry bs (q + d)) ((padded bs)[q + d]?.getD 0) = false := by
        by_cases hh : isUnescapedQuote (alignCarry bs (q + d)) ((padded bs)[q + d]?.getD 0) = true
        · have hent : entryAt bs (q + d) = true := by simp [entryAt, alignByte, hh]
          rw [hent] at hentry
          simp at hentry
        · cases hv : isUnescapedQuote (alignCarry bs (q + d)) ((padded bs)[q + d]?.getD 0) <;>
            simp_all
      have hinsa : (classStep (alignCarry bs (q + d)) ((padded bs).getD (q + d) 0)).inside = true := by
        simp [classStep, inStringAfter, hA, hprev]
      rw [show q + (d + 1) = q + d + 1 from by omega, hstep]
      exact hinsa

private theorem alignCarry_inside_true_of_no_entry {bs : List UInt8} {q j : Nat}
    (hqj : q ≤ j) (hjn : j ≤ bs.length)
    (hq : (alignCarry bs q).inside = true)
    (hnone : ∀ r, q ≤ r → r < j → entryAt bs r = false) :
    (alignCarry bs j).inside = true := by
  have h := alignCarry_inside_true_of_no_entry_go bs q (j - q) (by omega) hq
    (fun r hr hrd => hnone r hr (by omega))
  rwa [show q + (j - q) = j from by omega] at h

private theorem entryAt_inside_true_implies_quote {bs : List UInt8} {j : Nat}
    (hins : (alignCarry bs j).inside = true) (h : entryAt bs j = true) :
    isUnescapedQuote (alignCarry bs j) ((padded bs).getD j 0) = true := by
  have hgoal : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = true →
      isUnescapedQuote (alignCarry bs j) ((padded bs).getD j 0) = true := by
    intro hh
    simpa [List.getD_eq_getElem?_getD] using hh
  apply hgoal
  by_cases hA : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = true
  · exact hA
  · exfalso
    have hAf : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = false := by
      cases hv : isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) <;> simp_all
    have hinsa : inStringAfter (alignCarry bs j) ((padded bs)[j]?.getD 0) = true := by
      simp [inStringAfter, hAf, hins]
    have hsc : scalarAt bs j = false := by
      simp [scalarAt, alignByte, hAf, hinsa]
    have hfalse : entryAt bs j = false := by
      simp [entryAt, alignByte, hAf, hinsa, hsc]
    rw [hfalse] at h
    simp at h

/-! ### Entryhood from the stream, and the boundary targets -/

private theorem entryAt_quote_inside_unescaped {bs : List UInt8} {p : Nat}
    (hq : IsQuoteB ((padded bs).getD p 0) = true)
    (hins : (alignCarry bs p).inside = true) (hentry : entryAt bs p = true) :
    isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
  have hq' : IsQuoteB ((padded bs)[p]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using hq
  have hgoal : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true →
      isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
    intro hh
    simpa [List.getD_eq_getElem?_getD] using hh
  apply hgoal
  by_cases hA : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true
  · exact hA
  · exfalso
    have hAf : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
      cases hv : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) <;> simp_all
    have hinsa : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) = true := by
      simp [inStringAfter, hAf, hins]
    have hsc : scalarAt bs p = false := by
      simp [scalarAt, alignByte, hAf, hinsa]
    have hd : IsDelimB ((padded bs)[p]?.getD 0) = false := isDelimB_false_of_quote hq'
    have hfalse : entryAt bs p = false := by
      simp [entryAt, alignByte, hAf, hd, hinsa, hsc]
    rw [hfalse] at hentry
    simp at hentry

private theorem eq_quote_of_isQuoteB {b : UInt8} (h : IsQuoteB b = true) : b = 0x22 := by
  rw [IsQuoteB] at h
  exact of_decide_eq_true h

private theorem classStep_space_initial {st : ClassState} {b : UInt8}
    (h : IsSpaceB b = true) (hins : st.inside = false) :
    classStep st b = ⟨false, false⟩ := by
  have hq := isQuoteB_false_of_space h
  have hbs := isBackslashB_false_of_space h
  have hinsa : inStringAfter st b = false := by
    simp [inStringAfter, isUnescapedQuote, hq, hins]
  simp [classStep, hinsa, hbs]

private theorem entryAt_quote_outside_unescaped {bs : List UInt8} {p : Nat} (hpos : 0 < p)
    (hpn : p < bs.length)
    (hq : IsQuoteB ((padded bs).getD p 0) = true)
    (hins : (alignCarry bs p).inside = false)
    (hentry : entryAt bs p = true) :
    isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
  have hq' : IsQuoteB ((padded bs)[p]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using hq
  have hgoal : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true →
      isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
    intro hh
    simpa [List.getD_eq_getElem?_getD] using hh
  apply hgoal
  by_cases hA : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true
  · exact hA
  · exfalso
    have hAf : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
      cases hv : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) <;> simp_all
    have hd : IsDelimB ((padded bs)[p]?.getD 0) = false := isDelimB_false_of_quote hq'
    have hsp : IsSpaceB ((padded bs)[p]?.getD 0) = false := isSpaceB_false_of_quote hq'
    have hinsa : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
      simp [inStringAfter, hAf, hins]
    have hoddp : (alignCarry bs p).oddRun = true := by
      cases hh : (alignCarry bs p).oddRun with
      | false =>
          have htrue : isUnescapedQuote (alignCarry bs p) ((padded bs)[p]?.getD 0) = true := by
            simp [isUnescapedQuote, hq', hh]
          rw [htrue] at hAf
          simp at hAf
      | true => rfl
    have hsc : scalarAt bs p = true := by
      simp [scalarAt, alignByte, isUnescapedQuote, inStringAfter, hq', hoddp, hins, hd, hsp]
    have hval : entryAt bs p =
        !(if p = 0 then false else scalarAt bs (p - 1)) := by
      simp [entryAt, alignByte, isUnescapedQuote, hq', hoddp, hd, hinsa, hsc]
    rw [hval] at hentry
    have hE : (if p = 0 then false else scalarAt bs (p - 1)) = false := by
      cases hv : (if p = 0 then false else scalarAt bs (p - 1)) with
      | false => rfl
      | true => rw [hv] at hentry; simp at hentry
    have hspfalse : scalarAt bs (p - 1) = false := by
      simpa [show ¬ p = 0 from by omega] using hE
    have hstep : alignCarry bs p =
        classStep (alignCarry bs (p - 1)) ((padded bs).getD (p - 1) 0) := by
      rw [← show p - 1 + 1 = p from by omega]
      exact alignCarry_succ bs (j := p - 1) (by omega)
    rw [hstep] at hoddp
    have hbs_prev : IsBackslashB ((padded bs).getD (p - 1) 0) = true := by
      by_cases hb : IsBackslashB ((padded bs).getD (p - 1) 0) = true
      · exact hb
      · have hbf : IsBackslashB ((padded bs).getD (p - 1) 0) = false := by
          cases hv : IsBackslashB ((padded bs).getD (p - 1) 0) <;> simp_all
        have hoddclass :
            (classStep (alignCarry bs (p - 1)) ((padded bs).getD (p - 1) 0)).oddRun = false :=
          classStep_oddRun_eq_false_of_not_backslash hbf
        rw [hoddclass] at hoddp
        simp at hoddp
    have hbs_prev' : IsBackslashB ((padded bs)[p - 1]?.getD 0) = true := by
      simpa [List.getD_eq_getElem?_getD] using hbs_prev
    have hinside_prev : (alignCarry bs (p - 1)).inside = false := by
      have hthis := hins
      rw [hstep] at hthis
      simpa [classStep, inStringAfter, isUnescapedQuote,
        isQuoteB_false_of_backslash hbs_prev'] using hthis
    have hqprev : IsQuoteB ((padded bs)[p - 1]?.getD 0) = false :=
      isQuoteB_false_of_backslash hbs_prev'
    have hdprev : IsDelimB ((padded bs)[p - 1]?.getD 0) = false :=
      isDelimB_false_of_backslash hbs_prev'
    have hsdprev : IsSpaceB ((padded bs)[p - 1]?.getD 0) = false :=
      isSpaceB_false_of_backslash hbs_prev'
    have hinsa_prev : inStringAfter (alignCarry bs (p - 1)) ((padded bs)[p - 1]?.getD 0) = false := by
      simp [inStringAfter, isUnescapedQuote, hqprev, hinside_prev]
    have hsc_prev : scalarAt bs (p - 1) = true := by
      simp [scalarAt, alignByte, isUnescapedQuote, hqprev, hdprev, hinsa_prev, hsdprev]
    rw [hsc_prev] at hspfalse
    simp at hspfalse

private theorem scalarAt_true_components {bs : List UInt8} {j : Nat} (h : scalarAt bs j = true) :
    isUnescapedQuote (alignCarry bs j) ((padded bs)[j]?.getD 0) = false ∧
    IsDelimB ((padded bs)[j]?.getD 0) = false ∧
    inStringAfter (alignCarry bs j) ((padded bs)[j]?.getD 0) = false ∧
    IsSpaceB ((padded bs)[j]?.getD 0) = false := by
  have hh := h
  simp [scalarAt, alignByte] at hh
  exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩

private theorem entryAt_false_of_scalarAt_true {bs : List UInt8} {q : Nat} (hpos : 0 < q)
    (hsc : scalarAt bs q = true) (hprev : scalarAt bs (q - 1) = true) :
    entryAt bs q = false := by
  obtain ⟨hA, hB, hC, hD⟩ := scalarAt_true_components hsc
  have hif : (if q = 0 then false else scalarAt bs (q - 1)) = true := by
    simp [show q ≠ 0 from by omega, hprev]
  simp [entryAt, alignByte, hA, hB, hC, hif]

private theorem scalarAt_false_of_delim {bs : List UInt8} {p : Nat}
    (hd : IsDelimB ((padded bs).getD p 0) = true) :
    scalarAt bs p = false := by
  have hd' : IsDelimB ((padded bs)[p]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using hd
  simp [scalarAt, alignByte, isUnescapedQuote, inStringAfter, hd']

private theorem inStringAfter_false_of_delim_entry {bs : List UInt8} {p : Nat}
    (hd : IsDelimB ((padded bs).getD p 0) = true)
    (hentry : entryAt bs p = true) :
    inStringAfter (alignCarry bs p) ((padded bs).getD p 0) = false := by
  have hd' : IsDelimB ((padded bs)[p]?.getD 0) = true := by
    simpa [List.getD_eq_getElem?_getD] using hd
  have hq : IsQuoteB ((padded bs)[p]?.getD 0) = false := isQuoteB_false_of_delim hd'
  have hsc : scalarAt bs p = false := scalarAt_false_of_delim hd
  have hinsa' : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) = false := by
    have hval : entryAt bs p =
        !(inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0)) := by
      simp [entryAt, alignByte, isUnescapedQuote, hq, hd', hsc]
    rw [hval] at hentry
    cases hin : inStringAfter (alignCarry bs p) ((padded bs)[p]?.getD 0) with
    | false => rfl
    | true => rw [hin] at hentry; simp at hentry
  simpa [List.getD_eq_getElem?_getD] using hinsa'

private theorem alignCarry_inside_false_of_scalarAt_prev {bs : List UInt8} {r : Nat}
    (hrpos : 0 < r) (hrn : r < bs.length) (hsc : scalarAt bs (r - 1) = true) :
    (alignCarry bs r).inside = false := by
  obtain ⟨_, _, hC, _⟩ := scalarAt_true_components hsc
  have hstep : alignCarry bs r =
      classStep (alignCarry bs (r - 1)) ((padded bs).getD (r - 1) 0) := by
    rw [← show r - 1 + 1 = r from by omega]
    exact alignCarry_succ bs (j := r - 1) (by omega)
  rw [hstep]
  simpa [classStep] using hC

/-! ### The entry stream's default and membership -/

private theorem epAt_eq_default_iff {ep : List Nat} {n k : Nat}
    (hall : ∀ x ∈ ep, x < n) : epAt ep n k = n ↔ ep.length ≤ k := by
  unfold epAt
  constructor
  · intro h
    by_cases hk : ep.length ≤ k
    · exact hk
    · exfalso
      have hlt : k < ep.length := by omega
      have hsome : ep[k]? = some ep[k] := List.getElem?_eq_getElem hlt
      rw [List.getD_eq_getElem?_getD, hsome] at h
      simp at h
      have hmem : ep[k] ∈ ep := List.getElem_mem hlt
      have hlt' := hall (ep[k]) hmem
      omega
  · intro hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    rfl

private theorem entryPositions_lt (bs : List UInt8) :
    ∀ x ∈ entryPositions bs, x < bs.length := by
  intro x hx
  rw [entryPositions_eq_filter, List.mem_filter, List.mem_range] at hx
  exact hx.1

private theorem index_lt_of_epAt_lt {bs : List UInt8} {k p : Nat}
    (hp : epAt (entryPositions bs) bs.length k = p) (hpn : p < bs.length) :
    k < (entryPositions bs).length := by
  by_cases hk : k < (entryPositions bs).length
  · exact hk
  · exfalso
    have hge : (entryPositions bs).length ≤ k := by omega
    unfold epAt at hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hp
    simp at hp
    omega

private theorem entryAt_of_epAt {bs : List UInt8} {k p : Nat}
    (hp : epAt (entryPositions bs) bs.length k = p) (hpn : p < bs.length) :
    entryAt bs p = true := by
  have hk := index_lt_of_epAt_lt hp hpn
  have hval : (entryPositions bs)[k]'hk = p := by
    rw [← epAt_of_lt_length bs hk]
    exact hp
  have hmem : p ∈ entryPositions bs := by
    rw [← hval]
    exact List.getElem_mem hk
  exact ((mem_entryPositions_iff bs p).mp hmem).2

/-! ### The successor of an entry -/

private theorem epAt_succ_eq_filter_after {ep : List Nat} {P : Nat → Bool} {n k p : Nat}
    (hf : ep = (List.range n).filter P) (hp : epAt ep n k = p) (hpn : p < n) :
    epAt ep n (k + 1) =
      ((List.range n).filter (fun j => decide (p < j) && P j)).headD n := by
  unfold epAt at hp ⊢
  have hklt : k < ep.length := by
    by_cases h : k < ep.length
    · exact h
    · have hle : ep.length ≤ k := by omega
      have hd : ep.getD k n = n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
        rfl
      rw [hd] at hp
      omega
  have hsome : ep[k]? = some p := by
    rw [List.getD_eq_getElem?_getD] at hp
    cases h : ep[k]? with
    | none =>
        rw [h] at hp
        simp at hp
        omega
    | some x =>
        rw [h] at hp
        simp at hp
        exact congrArg some hp
  have hpw : List.Pairwise (fun x y => x < y) ep := by
    rw [hf]
    exact List.Pairwise.filter P (range_pairwise_lt n)
  have hdrop : ep.drop (k + 1) = ep.filter (fun x => decide (p < x)) :=
    drop_succ_filter_gt ep hpw k p hsome
  have hff : ep.filter (fun x => decide (p < x)) =
      (List.range n).filter (fun j => decide (p < j) && P j) := by
    rw [hf, List.filter_filter]
  rw [getD_headD_drop, hdrop, hff]

theorem epAt_succ_eq_nextEntryAfter (bs : List UInt8) (k : Nat)
    (hk : k < (entryPositions bs).length) :
    epAt (entryPositions bs) bs.length (k + 1) =
      nextEntryAfter bs (epAt (entryPositions bs) bs.length k) := by
  have hpval := epAt_of_lt_length bs hk
  have hmem : (entryPositions bs)[k]'hk ∈ entryPositions bs := List.getElem_mem hk
  have hpn : epAt (entryPositions bs) bs.length k < bs.length := by
    rw [hpval]
    exact entryPositions_lt bs _ hmem
  have hbridge := epAt_succ_eq_filter_after (ep := entryPositions bs) (P := entryAt bs)
    (n := bs.length) (k := k) (p := epAt (entryPositions bs) bs.length k)
    (entryPositions_eq_filter bs) rfl hpn
  rw [hbridge]
  unfold nextEntryAfter
  generalize hq : ((List.range bs.length).filter
    (fun j => decide (epAt (entryPositions bs) bs.length k < j) && entryAt bs j)).headD
      bs.length = q
  have hspec := headD_filter_range_spec_or
    (P := fun j => decide (epAt (entryPositions bs) bs.length k < j) && entryAt bs j)
    (n := bs.length) (m := q) hq.symm
  have hfe : firstEntryFrom bs (epAt (entryPositions bs) bs.length k + 1) = q := by
    refine firstEntryFrom_eq_of bs (i := epAt (entryPositions bs) bs.length k + 1) (t := q)
      ?_ ?_ ?_ ?_
    · rcases hspec.1 with h | ⟨hlt, hP⟩
      · rw [h]; omega
      · have hdec : decide (epAt (entryPositions bs) bs.length k < q) = true :=
          (Bool.and_eq_true_iff.mp hP).1
        have hlt' : epAt (entryPositions bs) bs.length k < q := of_decide_eq_true hdec
        omega
    · rcases hspec.1 with h | ⟨hlt, _⟩
      · rw [h]; omega
      · omega
    · intro j hij hjq
      have hfalse := hspec.2 j hjq
      have hdec : decide (epAt (entryPositions bs) bs.length k < j) = true :=
        decide_eq_true (by omega)
      rw [hdec] at hfalse
      simpa using hfalse
    · rcases hspec.1 with h | ⟨_, hP⟩
      · exact Or.inl h
      · exact Or.inr (Bool.and_eq_true_iff.mp hP).2
  exact hfe.symm

/-! ### The first entry after an initial-state boundary -/

private theorem firstEntryFrom_of_initial_after {bs : List UInt8} {p : Nat}
    (hpn : p < bs.length)
    (hstate : alignCarry bs (p + 1) = ⟨false, false⟩)
    (hprevscalar : scalarAt bs p = false) :
    firstEntryFrom bs (p + 1) = skipFromL bs (p + 1) := by
  have ht_le : p + 1 ≤ bs.length := by omega
  have ht_ge : p + 1 ≤ skipFromL bs (p + 1) := skipFromL_ge bs (p + 1)
  have ht_le_n : skipFromL bs (p + 1) ≤ bs.length := skipFromL_le ht_le
  have hstate_t : alignCarry bs (skipFromL bs (p + 1)) = ⟨false, false⟩ := by
    apply alignCarry_initial_of_spaces (by omega) ht_le_n hstate
    intro q hq hqt
    exact skipFromL_spaces (bs := bs) (i := p + 1) hq hqt
  have hnone : ∀ q, p + 1 ≤ q → q < skipFromL bs (p + 1) → entryAt bs q = false := by
    intro q hpq hqt
    have hqlt : q < bs.length := by omega
    have hsp := skipFromL_spaces hpq hqt
    have hsp' : IsSpaceB ((padded bs).getD q 0) = true := by
      rw [padded_getD_eq hqlt]; exact hsp
    exact entryAt_eq_false_of_space hsp'
  refine firstEntryFrom_eq_of bs (i := p + 1) (t := skipFromL bs (p + 1))
    ht_ge ht_le_n hnone ?_
  rcases skipFromL_stop_or ht_le with htn | ⟨htlt, hstop⟩
  · exact Or.inl htn
  · have hprev : scalarAt bs (skipFromL bs (p + 1) - 1) = false := by
      by_cases ht1 : skipFromL bs (p + 1) = p + 1
      · have hpt : skipFromL bs (p + 1) - 1 = p := by omega
        rwa [hpt]
      · have hge : p + 1 ≤ skipFromL bs (p + 1) - 1 := by omega
        have hlt' : skipFromL bs (p + 1) - 1 < skipFromL bs (p + 1) := by omega
        have hsp := skipFromL_spaces hge hlt'
        have hsp' : IsSpaceB ((padded bs).getD (skipFromL bs (p + 1) - 1) 0) = true := by
          rw [padded_getD_eq (by omega)]; exact hsp
        exact scalarAt_eq_false_of_space hsp'
    have htentry : entryAt bs (skipFromL bs (p + 1)) = true := by
      have hpos : 0 < skipFromL bs (p + 1) := by omega
      have hns : IsSpaceB ((padded bs).getD (skipFromL bs (p + 1)) 0) = false := by
        rw [padded_getD_eq (by omega)]; exact hstop
      exact entryAt_of_initial hpos hstate_t hns hprev
    exact Or.inr htentry

private theorem skipFromL_gt_of_space {bs : List UInt8} {i : Nat} (hi : i < bs.length)
    (h : IsSpaceB (bs.getD i 0) = true) : i < skipFromL bs i := by
  by_cases hlt : i < skipFromL bs i
  · exact hlt
  · exfalso
    have heq : skipFromL bs i = i := by
      have := skipFromL_ge bs i
      omega
    have hstop := skipFromL_stop (bs := bs) (i := i) (by omega) (by rw [heq]; exact hi)
    rw [heq] at hstop
    rw [h] at hstop
    simp at hstop

/-! ### The scalar run's entry successor -/

private theorem firstEntryFrom_after_eq_scalarRunEnd {bs : List UInt8} {p : Nat}
    (hpn : p < bs.length) (hscalar : scalarAt bs p = true) :
    firstEntryFrom bs (p + 1) = firstEntryFrom bs (scalarRunEnd bs p) := by
  have hp_le_n : p ≤ bs.length := by omega
  have hr_ge : p ≤ scalarRunEnd bs p := scalarRunEnd_ge bs p
  have hr_le : scalarRunEnd bs p ≤ bs.length := scalarRunEnd_le bs hp_le_n
  have hr_gt : p < scalarRunEnd bs p := by
    by_cases hlt : p < scalarRunEnd bs p
    · exact hlt
    · exfalso
      have hpe : scalarRunEnd bs p = p := by omega
      have hsc_r : scalarAt bs (scalarRunEnd bs p) = false := by
        rcases scalarRunEnd_stop bs hp_le_n with h | h
        · omega
        · exact h
      rw [hpe] at hsc_r
      rw [hscalar] at hsc_r
      simp at hsc_r
  have hq_ge : p + 1 ≤ firstEntryFrom bs (scalarRunEnd bs p) := by
    have := firstEntryFrom_ge bs (scalarRunEnd bs p)
    omega
  have hq_le : firstEntryFrom bs (scalarRunEnd bs p) ≤ bs.length :=
    firstEntryFrom_le bs _ hr_le
  have hnone : ∀ j, p + 1 ≤ j → j < firstEntryFrom bs (scalarRunEnd bs p) →
      entryAt bs j = false := by
    intro j hj1 hjq
    by_cases hjr : j < scalarRunEnd bs p
    · have hscj : scalarAt bs j = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) hjr
      have hscprev : scalarAt bs (j - 1) = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) (by omega)
      exact entryAt_false_of_scalarAt_true (by omega) hscj hscprev
    · have hjr' : scalarRunEnd bs p ≤ j := by omega
      exact firstEntryFrom_none_before bs _ hr_le hjr' hjq
  exact firstEntryFrom_eq_of bs (i := p + 1) (t := firstEntryFrom bs (scalarRunEnd bs p))
    hq_ge hq_le hnone (firstEntryFrom_stop bs _ hr_le)

private theorem firstEntryFrom_after_eq_skipFrom_scalarRunEnd {bs : List UInt8} {p : Nat}
    (hpn : p < bs.length) (hscalar : scalarAt bs p = true) :
    firstEntryFrom bs (p + 1) = skipFromL bs (scalarRunEnd bs p) := by
  have hp_le_n : p ≤ bs.length := by omega
  have hr_ge : p ≤ scalarRunEnd bs p := scalarRunEnd_ge bs p
  have hr_le : scalarRunEnd bs p ≤ bs.length := scalarRunEnd_le bs hp_le_n
  have hr_gt : p < scalarRunEnd bs p := by
    by_cases hlt : p < scalarRunEnd bs p
    · exact hlt
    · exfalso
      have hpe : scalarRunEnd bs p = p := by omega
      have hsc_r : scalarAt bs (scalarRunEnd bs p) = false := by
        rcases scalarRunEnd_stop bs hp_le_n with h | h
        · omega
        · exact h
      rw [hpe] at hsc_r
      rw [hscalar] at hsc_r
      simp at hsc_r
  have ht_ge : p + 1 ≤ skipFromL bs (scalarRunEnd bs p) := by
    have := skipFromL_ge bs (scalarRunEnd bs p)
    omega
  have ht_le : skipFromL bs (scalarRunEnd bs p) ≤ bs.length := skipFromL_le hr_le
  have hnone : ∀ j, p + 1 ≤ j → j < skipFromL bs (scalarRunEnd bs p) →
      entryAt bs j = false := by
    intro j hj1 hjt
    by_cases hjr : j < scalarRunEnd bs p
    · have hscj : scalarAt bs j = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) hjr
      have hscprev : scalarAt bs (j - 1) = true :=
        scalarRunEnd_scalar_before bs hp_le_n (by omega) (by omega)
      exact entryAt_false_of_scalarAt_true (by omega) hscj hscprev
    · have hjr' : scalarRunEnd bs p ≤ j := by omega
      have hsp := skipFromL_spaces hjr' hjt
      have hsp' : IsSpaceB ((padded bs).getD j 0) = true := by
        rw [padded_getD_eq (by omega)]; exact hsp
      exact entryAt_eq_false_of_space hsp'
  refine firstEntryFrom_eq_of bs (i := p + 1) (t := skipFromL bs (scalarRunEnd bs p))
    ht_ge ht_le hnone ?_
  by_cases hrn : scalarRunEnd bs p = bs.length
  · have ht_eq : skipFromL bs (scalarRunEnd bs p) = bs.length := by
      rw [hrn]
      exact skipFromL_eq_self_of_ge (Nat.le_refl bs.length)
    exact Or.inl ht_eq
  · have hrlt : scalarRunEnd bs p < bs.length := by omega
    have hsc_r : scalarAt bs (scalarRunEnd bs p) = false := by
      rcases scalarRunEnd_stop bs hp_le_n with h | h
      · exact absurd h hrn
      · exact h
    have hrpos : 0 < scalarRunEnd bs p := by omega
    have hsc_prev : scalarAt bs (scalarRunEnd bs p - 1) = true :=
      scalarRunEnd_scalar_before bs hp_le_n (by omega) (by omega)
    have hinside : (alignCarry bs (scalarRunEnd bs p)).inside = false :=
      alignCarry_inside_false_of_scalarAt_prev hrpos hrlt hsc_prev
    by_cases hspace : IsSpaceB ((padded bs).getD (scalarRunEnd bs p) 0) = true
    · have hspace_bs : IsSpaceB (bs.getD (scalarRunEnd bs p) 0) = true := by
        rw [← padded_getD_eq hrlt]
        exact hspace
      have hrlt_t : scalarRunEnd bs p < skipFromL bs (scalarRunEnd bs p) :=
        skipFromL_gt_of_space hrlt hspace_bs
      have hstate_r1 : alignCarry bs (scalarRunEnd bs p + 1) = ⟨false, false⟩ := by
        rw [alignCarry_succ bs hrlt]
        exact classStep_space_initial hspace hinside
      have hstate_t : alignCarry bs (skipFromL bs (scalarRunEnd bs p)) = ⟨false, false⟩ := by
        apply alignCarry_initial_of_spaces (by omega) ht_le hstate_r1
        intro q hq hqt
        exact skipFromL_spaces (bs := bs) (i := scalarRunEnd bs p) (by omega) hqt
      have hprev : scalarAt bs (skipFromL bs (scalarRunEnd bs p) - 1) = false := by
        have hge : scalarRunEnd bs p ≤ skipFromL bs (scalarRunEnd bs p) - 1 := by omega
        have hlt' : skipFromL bs (scalarRunEnd bs p) - 1 <
            skipFromL bs (scalarRunEnd bs p) := by omega
        have hsp := skipFromL_spaces hge hlt'
        have hsp' : IsSpaceB ((padded bs).getD (skipFromL bs (scalarRunEnd bs p) - 1) 0)
            = true := by
          rw [padded_getD_eq (by omega)]; exact hsp
        exact scalarAt_eq_false_of_space hsp'
      rcases skipFromL_stop_or hr_le with htn | ⟨htlt, hstop⟩
      · exact Or.inl htn
      · have hns : IsSpaceB ((padded bs).getD (skipFromL bs (scalarRunEnd bs p)) 0)
            = false := by
          rw [padded_getD_eq (by omega)]; exact hstop
        exact Or.inr (entryAt_of_initial (by omega) hstate_t hns hprev)
    · have hspace_false : IsSpaceB ((padded bs).getD (scalarRunEnd bs p) 0) = false := by
        cases hv : IsSpaceB ((padded bs).getD (scalarRunEnd bs p) 0) with
        | true => exact absurd hv hspace
        | false => rfl
      have hspace_bs_false : IsSpaceB (bs.getD (scalarRunEnd bs p) 0) = false := by
        rw [← padded_getD_eq hrlt]
        exact hspace_false
      have ht_eq : skipFromL bs (scalarRunEnd bs p) = scalarRunEnd bs p :=
        skipFromL_eq_of (Nat.le_refl _) hr_le (fun k hk hkr => by omega) (Or.inr hspace_bs_false)
      refine Or.inr ?_
      rw [ht_eq]
      exact entryAt_of_scalarEnd hinside hspace_false hsc_r

/-! ### The end of the entry stream -/

theorem epAt_eq_length_iff (bs : List UInt8) (k : Nat) :
    epAt (entryPositions bs) bs.length k = bs.length ↔
      (entryPositions bs).length ≤ k :=
  epAt_eq_default_iff (entryPositions_lt bs)

theorem skipFrom_literal_eq_length_iff (bs : List UInt8) (i : Nat)
    (hi : i ≤ bs.length) :
    skipFrom (ByteString.literal bs) i = bs.length ↔
      SpaceAt (ByteString.literal bs) i bs.length := by
  rw [skipFrom_literal_eq]
  exact skipFromL_eq_length_iff hi

theorem skipFrom_literal_length (bs : List UInt8) :
    skipFrom (ByteString.literal bs) bs.length = bs.length := by
  rw [skipFrom_literal_eq]
  exact skipFromL_eq_self_of_ge (Nat.le_refl bs.length)


/-! ### The semantic companions -/

theorem nextEntryAfter_eq_skipFrom_of_delim (bs : List UInt8) (p : Nat)
    (hp : p < bs.length)
    (hentry : entryAt bs p = true)
    (hdelim : IsDelimB (alignByte bs p) = true) :
    nextEntryAfter bs p = skipFrom (ByteString.literal bs) (p + 1) := by
  have hdelim' : IsDelimB ((padded bs).getD p 0) = true := by
    simpa [alignByte] using hdelim
  have hsc : scalarAt bs p = false := scalarAt_false_of_delim hdelim'
  have hinsa : inStringAfter (alignCarry bs p) ((padded bs).getD p 0) = false :=
    inStringAfter_false_of_delim_entry hdelim' hentry
  have hstate : alignCarry bs (p + 1) = ⟨false, false⟩ := by
    rw [alignCarry_succ bs hp]
    exact classStep_delim_initial hdelim' hinsa
  unfold nextEntryAfter
  rw [firstEntryFrom_of_initial_after hp hstate hsc, skipFrom_literal_eq]

theorem nextEntryAfter_eq_skipFrom_of_quoteClose (bs : List UInt8) (p : Nat)
    (hp : p < bs.length)
    (hentry : entryAt bs p = true)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (hinside : (alignCarry bs p).inside = true) :
    nextEntryAfter bs p = skipFrom (ByteString.literal bs) (p + 1) := by
  have hquote' : IsQuoteB ((padded bs).getD p 0) = true := by
    simpa [alignByte] using hquote
  have huch := entryAt_quote_inside_unescaped hquote' hinside hentry
  have huch' : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true := by
    simpa [alignByte] using huch
  have hsc : scalarAt bs p = false := by
    simp [scalarAt, huch']
  have hstate : alignCarry bs (p + 1) = ⟨false, false⟩ := by
    rw [alignCarry_succ bs hp]
    exact classStep_quoteClose_initial hquote' hinside huch
  unfold nextEntryAfter
  rw [firstEntryFrom_of_initial_after hp hstate hsc, skipFrom_literal_eq]

theorem nextEntryAfter_eq_firstEntryFrom_of_scalar (bs : List UInt8) (p : Nat)
    (hp : p < bs.length) (hscalar : scalarAt bs p = true) :
    nextEntryAfter bs p = firstEntryFrom bs (scalarRunEnd bs p) := by
  unfold nextEntryAfter
  exact firstEntryFrom_after_eq_scalarRunEnd hp hscalar

private theorem nextEntryAfter_eq_skipFrom_of_scalar (bs : List UInt8) (p : Nat)
    (hp : p < bs.length) (hscalar : scalarAt bs p = true) :
    nextEntryAfter bs p = skipFrom (ByteString.literal bs) (scalarRunEnd bs p) := by
  unfold nextEntryAfter
  rw [firstEntryFrom_after_eq_skipFrom_scalarRunEnd hp hscalar, skipFrom_literal_eq]

theorem nextEntryAfter_eq_of_quoteOpen (bs : List UInt8) (p : Nat)
    (hp : p < bs.length)
    (hentry : entryAt bs p = true)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    let q := nextEntryAfter bs p;
    p < q ∧
      (∀ j, p < j → j < q → entryAt bs j = false) ∧
      (q = bs.length ∨
        (IsQuoteB (alignByte bs q) = true ∧ entryAt bs q = true ∧
          (alignCarry bs q).inside = true)) := by
  have hquote' : IsQuoteB ((padded bs).getD p 0) = true := by
    simpa [alignByte] using hquote
  have huch : isUnescapedQuote (alignCarry bs p) ((padded bs).getD p 0) = true := by
    by_cases hp0 : p = 0
    · subst hp0
      have hstate0 : alignCarry bs 0 = (⟨false, false⟩ : ClassState) := rfl
      rw [hstate0]
      simpa only [isUnescapedQuote, Bool.not_false, Bool.and_true] using hquote'
    · exact entryAt_quote_outside_unescaped (by omega) hp hquote' houtside hentry
  have hstate : alignCarry bs (p + 1) = ⟨true, false⟩ := by
    rw [alignCarry_succ bs hp]
    exact classStep_quoteOpen_state hquote' houtside huch
  have hnext : nextEntryAfter bs p = firstEntryFrom bs (p + 1) := rfl
  rw [hnext]
  refine ⟨?_, ?_, ?_⟩
  · have := firstEntryFrom_ge bs (p + 1)
    omega
  · intro j hpj hjq
    exact firstEntryFrom_none_before bs (p + 1) (by omega) (by omega) hjq
  · by_cases hq : firstEntryFrom bs (p + 1) = bs.length
    · exact Or.inl hq
    · have hstop : entryAt bs (firstEntryFrom bs (p + 1)) = true := by
        rcases firstEntryFrom_stop bs (p + 1) (by omega) with h | h
        · exact absurd h hq
        · exact h
      have hins_p1 : (alignCarry bs (p + 1)).inside = true := by
        rw [hstate]
      have hinsq : (alignCarry bs (firstEntryFrom bs (p + 1))).inside = true := by
        apply alignCarry_inside_true_of_no_entry (q := p + 1) (j := firstEntryFrom bs (p + 1))
          (by have := firstEntryFrom_ge bs (p + 1); omega)
          (firstEntryFrom_le bs (p + 1) (by omega)) hins_p1
        intro r hr hrj
        exact firstEntryFrom_none_before bs (p + 1) (by omega) hr hrj
      have huchar := entryAt_inside_true_implies_quote hinsq hstop
      have hqb : IsQuoteB ((padded bs).getD (firstEntryFrom bs (p + 1)) 0) = true := by
        have hh := huchar
        rw [isUnescapedQuote, Bool.and_eq_true_iff] at hh
        exact hh.1
      exact Or.inr ⟨by simpa [alignByte] using hqb, hstop, hinsq⟩

/-! ### The boundary theorems -/

theorem epAt_succ_of_delim (bs : List UInt8) (k p : Nat)
    (hp : p = epAt (entryPositions bs) bs.length k)
    (hdelim : IsDelimB (alignByte bs p) = true) :
    epAt (entryPositions bs) bs.length (k + 1) =
      skipFrom (ByteString.literal bs) (p + 1) := by
  have hpn : p < bs.length := by
    by_cases hlt : p < bs.length
    · exact hlt
    · exfalso
      have hzero : alignByte bs p = 0 := alignByte_zero_of_ge (by omega)
      have hfalse : IsDelimB (alignByte bs p) = false := by
        rw [hzero]; decide
      rw [hfalse] at hdelim
      simp at hdelim
  have hp' : epAt (entryPositions bs) bs.length k = p := hp.symm
  have hk := index_lt_of_epAt_lt hp' hpn
  have hentry := entryAt_of_epAt hp' hpn
  rw [epAt_succ_eq_nextEntryAfter bs k hk]
  rw [show epAt (entryPositions bs) bs.length k = p from hp']
  exact nextEntryAfter_eq_skipFrom_of_delim bs p hpn hentry hdelim

theorem epAt_succ_of_quoteClose (bs : List UInt8) (k p : Nat)
    (hp : p = epAt (entryPositions bs) bs.length k)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (hinside : (alignCarry bs p).inside = true) :
    epAt (entryPositions bs) bs.length (k + 1) =
      skipFrom (ByteString.literal bs) (p + 1) := by
  have hpn : p < bs.length := by
    by_cases hlt : p < bs.length
    · exact hlt
    · exfalso
      have hzero : alignByte bs p = 0 := alignByte_zero_of_ge (by omega)
      have hfalse : IsQuoteB (alignByte bs p) = false := by
        rw [hzero]; decide
      rw [hfalse] at hquote
      simp at hquote
  have hp' : epAt (entryPositions bs) bs.length k = p := hp.symm
  have hk := index_lt_of_epAt_lt hp' hpn
  have hentry := entryAt_of_epAt hp' hpn
  rw [epAt_succ_eq_nextEntryAfter bs k hk]
  rw [show epAt (entryPositions bs) bs.length k = p from hp']
  exact nextEntryAfter_eq_skipFrom_of_quoteClose bs p hpn hentry hquote hinside

theorem epAt_succ_of_scalar (bs : List UInt8) (k p : Nat)
    (hp : p = epAt (entryPositions bs) bs.length k)
    (hscalar : scalarAt bs p = true) :
    epAt (entryPositions bs) bs.length (k + 1) =
      firstEntryFrom bs (scalarRunEnd bs p) := by
  by_cases hk : k < (entryPositions bs).length
  · have hp' : epAt (entryPositions bs) bs.length k = p := hp.symm
    have hmem : (entryPositions bs)[k]'hk ∈ entryPositions bs := List.getElem_mem hk
    have hpn : p < bs.length := by
      rw [← hp', epAt_of_lt_length bs hk]
      exact ((mem_entryPositions_iff bs _).mp hmem).1
    rw [epAt_succ_eq_nextEntryAfter bs k hk]
    rw [show epAt (entryPositions bs) bs.length k = p from hp']
    exact nextEntryAfter_eq_firstEntryFrom_of_scalar bs p hpn hscalar
  · have hge : (entryPositions bs).length ≤ k := by omega
    have hp_eq : p = bs.length := by
      rw [hp]
      exact (epAt_eq_default_iff (entryPositions_lt bs)).mpr hge
    have hsucc : epAt (entryPositions bs) bs.length (k + 1) = bs.length :=
      (epAt_eq_default_iff (entryPositions_lt bs)).mpr (by omega)
    rw [hsucc, hp_eq, scalarRunEnd_length, firstEntryFrom_length]

theorem epAt_succ_of_scalar_skipFrom (bs : List UInt8) (k p : Nat)
    (hp : p = epAt (entryPositions bs) bs.length k)
    (hscalar : scalarAt bs p = true) :
    epAt (entryPositions bs) bs.length (k + 1) =
      skipFrom (ByteString.literal bs) (scalarRunEnd bs p) := by
  by_cases hk : k < (entryPositions bs).length
  · have hp' : epAt (entryPositions bs) bs.length k = p := hp.symm
    have hmem : (entryPositions bs)[k]'hk ∈ entryPositions bs := List.getElem_mem hk
    have hpn : p < bs.length := by
      rw [← hp', epAt_of_lt_length bs hk]
      exact ((mem_entryPositions_iff bs _).mp hmem).1
    rw [epAt_succ_eq_nextEntryAfter bs k hk]
    rw [show epAt (entryPositions bs) bs.length k = p from hp']
    exact nextEntryAfter_eq_skipFrom_of_scalar bs p hpn hscalar
  · have hge : (entryPositions bs).length ≤ k := by omega
    have hp_eq : p = bs.length := by
      rw [hp]
      exact (epAt_eq_default_iff (entryPositions_lt bs)).mpr hge
    have hsucc : epAt (entryPositions bs) bs.length (k + 1) = bs.length :=
      (epAt_eq_default_iff (entryPositions_lt bs)).mpr (by omega)
    rw [hsucc, hp_eq, scalarRunEnd_length]
    exact (skipFrom_literal_length bs).symm

theorem epAt_succ_of_quoteOpen (bs : List UInt8) (k p : Nat)
    (hp : p = epAt (entryPositions bs) bs.length k)
    (hquote : IsQuoteB (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    let q := epAt (entryPositions bs) bs.length (k + 1);
    p < q ∧
      (∀ j, p < j → j < q → entryAt bs j = false) ∧
      (q = bs.length ∨
        (IsQuoteB (alignByte bs q) = true ∧ entryAt bs q = true ∧
          (alignCarry bs q).inside = true)) := by
  have hpn : p < bs.length := by
    by_cases hlt : p < bs.length
    · exact hlt
    · exfalso
      have hzero : alignByte bs p = 0 := alignByte_zero_of_ge (by omega)
      have hfalse : IsQuoteB (alignByte bs p) = false := by
        rw [hzero]; decide
      rw [hfalse] at hquote
      simp at hquote
  have hp' : epAt (entryPositions bs) bs.length k = p := hp.symm
  have hk := index_lt_of_epAt_lt hp' hpn
  have hentry := entryAt_of_epAt hp' hpn
  have hnext := epAt_succ_eq_nextEntryAfter bs k hk
  have hq : epAt (entryPositions bs) bs.length (k + 1) = nextEntryAfter bs p := by
    rw [hnext, show epAt (entryPositions bs) bs.length k = p from hp']
  rw [hq]
  exact nextEntryAfter_eq_of_quoteOpen bs p hpn hentry hquote houtside


/-! ### The start of the input -/

private theorem entryAt_zero_of_initial_nonspace (bs : List UInt8)
    (hstate : alignCarry bs 0 = ⟨false, false⟩)
    (hns : IsSpaceB ((padded bs).getD 0 0) = false) : entryAt bs 0 = true := by
  have hns' : IsSpaceB ((padded bs)[0]?.getD 0) = false := by
    simpa [List.getD_eq_getElem?_getD] using hns
  by_cases hq : IsQuoteB ((padded bs)[0]?.getD 0) = true
  · have huch : isUnescapedQuote (⟨false, false⟩ : ClassState)
        ((padded bs)[0]?.getD 0) = true := by
      simp [isUnescapedQuote, hq]
    simp [entryAt, alignByte, hstate, huch]
  · have hqf : IsQuoteB ((padded bs)[0]?.getD 0) = false := by
      cases hv : IsQuoteB ((padded bs)[0]?.getD 0) <;> simp_all
    by_cases hd : IsDelimB ((padded bs)[0]?.getD 0) = true
    · have hinsa : inStringAfter (⟨false, false⟩ : ClassState)
          ((padded bs)[0]?.getD 0) = false := by
        simp [inStringAfter, isUnescapedQuote, hqf]
      simp [entryAt, alignByte, hstate, isUnescapedQuote, hqf, hd, hinsa]
    · have hdf : IsDelimB ((padded bs)[0]?.getD 0) = false := by
        cases hv : IsDelimB ((padded bs)[0]?.getD 0) <;> simp_all
      have hsc : scalarAt bs 0 = true := by
        simp [scalarAt, alignByte, isUnescapedQuote, inStringAfter, hstate, hqf, hdf, hns']
      simp [entryAt, alignByte, hstate, isUnescapedQuote, hqf, hdf, hsc]

private theorem firstEntryFrom_zero_eq_skipFromL (bs : List UInt8) :
    firstEntryFrom bs 0 = skipFromL bs 0 := by
  have hs_le : skipFromL bs 0 ≤ bs.length := skipFromL_le (by omega)
  refine firstEntryFrom_eq_of bs (i := 0) (t := skipFromL bs 0) (by omega) hs_le ?_ ?_
  · intro j _ hj
    have hjn : j < bs.length := by omega
    have hsp := skipFromL_spaces (bs := bs) (i := 0) (k := j) (by omega) hj
    have hsp' : IsSpaceB ((padded bs).getD j 0) = true := by
      rw [padded_getD_eq hjn]
      exact hsp
    exact entryAt_eq_false_of_space hsp'
  · by_cases hsn : skipFromL bs 0 = bs.length
    · exact Or.inl hsn
    · have hslt : skipFromL bs 0 < bs.length := by omega
      have hns : IsSpaceB ((padded bs).getD (skipFromL bs 0) 0) = false := by
        rw [padded_getD_eq hslt]
        exact skipFromL_stop (by omega) hslt
      have hstate0 : alignCarry bs 0 = (⟨false, false⟩ : ClassState) := rfl
      have hstate : alignCarry bs (skipFromL bs 0) = ⟨false, false⟩ := by
        apply alignCarry_initial_of_spaces (i := 0) (j := skipFromL bs 0) (by omega) hs_le
          hstate0
        intro k _ hks
        exact skipFromL_spaces (bs := bs) (i := 0) (k := k) (by omega) hks
      by_cases hs0 : skipFromL bs 0 = 0
      · rw [hs0] at hns ⊢
        exact Or.inr (entryAt_zero_of_initial_nonspace bs hstate0 hns)
      · have hpos : 0 < skipFromL bs 0 := by omega
        have hprev : scalarAt bs (skipFromL bs 0 - 1) = false := by
          have hge : 0 ≤ skipFromL bs 0 - 1 := by omega
          have hlt' : skipFromL bs 0 - 1 < skipFromL bs 0 := by omega
          have hsp := skipFromL_spaces (bs := bs) (i := 0) (k := skipFromL bs 0 - 1)
            (by omega) hlt'
          have hsp' : IsSpaceB ((padded bs).getD (skipFromL bs 0 - 1) 0) = true := by
            rw [padded_getD_eq (by omega)]
            exact hsp
          exact scalarAt_eq_false_of_space hsp'
        exact Or.inr (entryAt_of_initial hpos hstate hns hprev)

private theorem epAt_zero_eq_firstEntryFrom (bs : List UInt8) :
    epAt (entryPositions bs) bs.length 0 = firstEntryFrom bs 0 := by
  unfold epAt
  rw [entryPositions_eq_filter, ← List.headD_eq_getD]
  generalize hq : ((List.range bs.length).filter (entryAt bs)).headD bs.length = q
  have hspec := headD_filter_range_spec_or (P := entryAt bs) (n := bs.length) (m := q) hq.symm
  refine (firstEntryFrom_eq_of bs (i := 0) (t := q) (by omega) ?_ ?_ ?_).symm
  · rcases hspec.1 with h | ⟨hlt, _⟩ <;> omega
  · intro j _ hjq
    exact hspec.2 j hjq
  · rcases hspec.1 with h | ⟨_, hP⟩
    · exact Or.inl h
    · exact Or.inr hP

/-- The walk's first cursor is the reference's first non-whitespace byte. -/
theorem epAt_zero_eq_skipFrom_zero (bs : List UInt8) :
    epAt (entryPositions bs) bs.length 0 = skipFrom (ByteString.literal bs) 0 := by
  rw [epAt_zero_eq_firstEntryFrom, firstEntryFrom_zero_eq_skipFromL, ← skipFrom_literal_eq]

end LeanLLVM.Refinement
