/-
The whitespace skip the mask kernel supports, at an arbitrary cursor.

`LeanLLVM.JSON.Bytes` defines the reference skip, `skipFrom`, as an index scan
over the carrier.  The stage-1 mask unit classifies a sixty-four-byte block and
writes a whitespace bitset whose set lanes are the RFC 8259 §2 whitespace bytes
of that block; `JsonScanSpec` names that word `specSpace64`, and
`JsonS1MasksSteps`' `s1_masks_refines` proves the emitted body writes exactly
it.  This module turns that word into a skip and proves the result is
`skipFrom`'s for every byte string and every cursor.

The operation is stated over `Bytes`, so no document and no memory region is
named: `spaceWordAt` reads the sixty-four bytes at the cursor as the kernel's
two thirty-two-byte halves, `firstNonSpace` is the first lane the word clears,
and the scan advances a whole block only when every lane is set.  Bytes past the
end, a partial tail and a cursor already at or past the end take the reference
path, which is `skipFrom` itself rather than a second reading of it.

The arithmetic the proof rests on is the reference's own; only the block
boundary is new:

* `spaceRun_drop_eq_of_prefix` — the run at a cursor stops at the first
  non-whitespace byte, so its length is that byte's offset;
* `spaceRun_drop_eq_add` — a fully whitespace block prefixes the run, so the
  run from the cursor is one block plus the run from the next cursor;
* `spaceWordAt_getLsbD` — bit `k` of the kernel's word is `IsSpaceB` of the byte
  at the cursor plus `k`, which is what `firstNonSpace`'s lane reads.

Nothing here is stated at a particular input: the theorems quantify over
`bs : Bytes` and `i : Nat`, and the only hypotheses are the ones the definitions
themselves carry.
-/
import LeanLLVM.JSON.Refinement.JsonScanSpec

namespace LeanLLVM.Refinement.JsonSkipMask

open LeanLLVM
open LeanLLVM.JSON (Bytes Block32 IsSpaceB skipFrom skipFrom_def spaceRun spaceRun_cons)
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The kernel's block at a cursor -/

/-- The low thirty-two bytes of the block at `i`: the `%0` load's first half.
The cursor is arbitrary and the block is only demanded while it is readable. -/
def blockLo (bs : Bytes) (i : Nat) (h : i + 64 ≤ bs.size) : Block32 :=
  fun k => bs[i + k.val]'(by omega)

/-- The high thirty-two bytes of the block at `i`: the `%add.ptr` load's half. -/
def blockHi (bs : Bytes) (i : Nat) (h : i + 64 ≤ bs.size) : Block32 :=
  fun k => bs[i + 32 + k.val]'(by omega)

/-- The kernel's whitespace word for the block at `i`, at the specification's
own vocabulary.  `specSpace64` writes the `%o + 24` slot the emitted body
fills; `spaceMask` reads no carry, so the word is `specMask64 IsSpaceB` on the
block's two halves. -/
def spaceWordAt (bs : Bytes) (i : Nat) (h : i + 64 ≤ bs.size) : BitVec 64 :=
  specMask64 IsSpaceB (blockLo bs i h) (blockHi bs i h)

/-- The word is the kernel's `specSpace64` at the same block: the whitespace
mask is carry-free, so the classifier's join is the packing's join. -/
theorem spaceWordAt_eq_specSpace64 (bs : Bytes) (i : Nat) (h : i + 64 ≤ bs.size)
    (st : ClassState) :
    spaceWordAt bs i h = specSpace64 (blockLo bs i h) (blockHi bs i h) st := rfl

/-- Bit `k` of the kernel's word decides the byte at the cursor plus `k`.  The
two halves are read at their own lane, which is how the join's two sets of
thirty-two lanes meet the carrier. -/
theorem spaceWordAt_getLsbD (bs : Bytes) (i : Nat) (h : i + 64 ≤ bs.size)
    {k : Nat} (hk : k < 64) :
    (spaceWordAt bs i h).getLsbD k = IsSpaceB (bs[i + k]'(by omega)) := by
  unfold spaceWordAt
  by_cases hk32 : k < 32
  · rw [specMask64_getLsbD_lo _ _ _ hk32]
    show IsSpaceB (bs[i + k]'(by omega)) = IsSpaceB (bs[i + k]'(by omega))
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 32 := ⟨k - 32, by omega⟩
    rw [specMask64_getLsbD_hi _ _ _ (by omega : j < 32)]
    show IsSpaceB (bs[i + 32 + j]'(by omega))
      = IsSpaceB (bs[i + (j + 32)]'(by omega))
    congr 1
    simp only [Nat.add_comm, Nat.add_left_comm]

/-! ### The first clear lane -/

/-- Scan the whitespace word from lane `k`, stopping at the first clear lane or
at the end of the block.  The fuel is the number of lanes left, so the scan is
structural on it and reads the word at an index. -/
def firstNonSpaceGo (w : BitVec 64) : Nat → Nat → Nat
  | 0, _ => 64
  | fuel + 1, k =>
      if w.getLsbD k then firstNonSpaceGo w fuel (k + 1) else k

/-- The first lane the whitespace word clears, or `64` when every lane is set. -/
def firstNonSpace (w : BitVec 64) : Nat :=
  firstNonSpaceGo w 64 0

theorem firstNonSpaceGo_le (w : BitVec 64) :
    ∀ (fuel k : Nat), k + fuel ≤ 64 → firstNonSpaceGo w fuel k ≤ 64 := by
  intro fuel
  induction fuel with
  | zero => intro k _; simp [firstNonSpaceGo]
  | succ fuel ih =>
      intro k hk
      simp only [firstNonSpaceGo]
      by_cases hb : w.getLsbD k = true
      · rw [ite_eq_left hb]
        exact ih (k + 1) (by omega)
      · rw [ite_eq_right hb]
        omega

/-- A lane below a scanned-clear position is set, when the scan's remaining fuel
ends exactly at lane `64`: the scan never passes the block's last lane. -/
theorem firstNonSpaceGo_true_below (w : BitVec 64) :
    ∀ (fuel k j : Nat), k + fuel = 64 → k ≤ j →
      j < firstNonSpaceGo w fuel k → w.getLsbD j = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro k j hk _ hlt
      simp [firstNonSpaceGo] at hlt
      omega
  | succ fuel ih =>
      intro k j hk hj hlt
      simp only [firstNonSpaceGo] at hlt
      by_cases hb : w.getLsbD k = true
      · rw [ite_eq_left hb] at hlt
        by_cases hjk : j = k
        · rw [hjk]; exact hb
        · exact ih (k + 1) j (by omega) (by omega) hlt
      · rw [ite_eq_right hb] at hlt
        omega

/-- A scan that stops below lane `64` stops on a clear lane. -/
theorem firstNonSpaceGo_getLsbD_false (w : BitVec 64) :
    ∀ (fuel k : Nat), firstNonSpaceGo w fuel k < 64 →
      w.getLsbD (firstNonSpaceGo w fuel k) = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro k h
      simp [firstNonSpaceGo] at h
  | succ fuel ih =>
      intro k h
      simp only [firstNonSpaceGo] at h ⊢
      by_cases hb : w.getLsbD k = true
      · rw [ite_eq_left hb] at h ⊢
        exact ih (k + 1) h
      · rw [ite_eq_right hb] at h ⊢
        simpa using hb

theorem firstNonSpace_le (w : BitVec 64) : firstNonSpace w ≤ 64 := by
  unfold firstNonSpace
  exact firstNonSpaceGo_le w 64 0 (by omega)

theorem firstNonSpace_getLsbD_true {w : BitVec 64} {k : Nat}
    (hk : k < firstNonSpace w) : w.getLsbD k = true := by
  unfold firstNonSpace at hk
  exact firstNonSpaceGo_true_below w 64 0 k (by omega) (by omega) hk

theorem firstNonSpace_getLsbD_false {w : BitVec 64}
    (h : firstNonSpace w < 64) : w.getLsbD (firstNonSpace w) = false := by
  unfold firstNonSpace at h ⊢
  exact firstNonSpaceGo_getLsbD_false w 64 0 h

/-! ### The reference run at a block boundary -/

/-- A cursor at or past the end skips nowhere. -/
theorem skipFrom_eq_self_of_le {bs : Bytes} {i : Nat} (h : bs.size ≤ i) :
    skipFrom bs i = i := by
  rw [skipFrom, Nat.sub_eq_zero_of_le h]
  rfl

/-- The reference run stops at the first non-whitespace byte: if the `m` bytes
from `i` are whitespace and the byte at `i + m` is not, the run there has
length `m`.  The statement reads the carrier at an index at each step, so the
proof is an induction on `m` and not on a dropped suffix. -/
theorem spaceRun_drop_eq_of_prefix {bs : Bytes} {i m : Nat}
    (hm : i + m < bs.size)
    (hall : ∀ (k : Nat) (b : UInt8), k < m → bs[i + k]? = some b → IsSpaceB b = true)
    (hstop : ∀ b, bs[i + m]? = some b → IsSpaceB b = false) :
    spaceRun (bs.drop i) = m := by
  induction m generalizing i with
  | zero =>
      have hi : i < bs.length := by simpa using (by omega : i < bs.size)
      have hb : bs[i]? = some (bs[i]'hi) := getElem?_eq_getElem hi
      have hns : IsSpaceB (bs[i]'hi) = false := hstop _ hb
      rw [drop_eq_getElem_cons hb, spaceRun_cons, hns]
      rfl
  | succ m ih =>
      have hi : i < bs.length := by simpa using (by omega : i < bs.size)
      have hb : bs[i]? = some (bs[i]'hi) := getElem?_eq_getElem hi
      have hsp : IsSpaceB (bs[i]'hi) = true := hall 0 _ (by omega) hb
      rw [drop_eq_getElem_cons hb, spaceRun_cons, hsp]
      have hall' : ∀ (k : Nat) (b : UInt8), k < m → bs[(i + 1) + k]? = some b →
          IsSpaceB b = true := by
        intro k b hk hb'
        exact hall (k + 1) b (by omega) (by
          rwa [show (i + 1) + k = i + (k + 1) from by omega] at hb')
      have hstop' : ∀ b, bs[(i + 1) + m]? = some b → IsSpaceB b = false := by
        intro b hb'
        exact hstop b (by
          rwa [show (i + 1) + m = i + (m + 1) from by omega] at hb')
      rw [ih (i := i + 1) (by omega) hall' hstop']
      rfl

/-- A fully whitespace block prefixes the run: the run from `i` is the `n` bytes
of the block plus the run from `i + n`, and the tail is the reference's. -/
theorem spaceRun_drop_eq_add {bs : Bytes} {i n : Nat}
    (hn : i + n ≤ bs.size)
    (hall : ∀ (k : Nat) (b : UInt8), k < n → bs[i + k]? = some b → IsSpaceB b = true) :
    spaceRun (bs.drop i) = n + spaceRun (bs.drop (i + n)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
      have hi : i < bs.length := by simpa using (by omega : i < bs.size)
      have hb : bs[i]? = some (bs[i]'hi) := getElem?_eq_getElem hi
      have hsp : IsSpaceB (bs[i]'hi) = true := hall 0 _ (by omega) hb
      rw [drop_eq_getElem_cons hb, spaceRun_cons, hsp]
      have hall' : ∀ (k : Nat) (b : UInt8), k < n → bs[(i + 1) + k]? = some b →
          IsSpaceB b = true := by
        intro k b hk hb'
        exact hall (k + 1) b (by omega) (by
          rwa [show (i + 1) + k = i + (k + 1) from by omega] at hb')
      rw [ih (i := i + 1) (by omega) hall']
      rw [show (i + 1) + n = i + (n + 1) from by omega]
      show n + spaceRun (bs.drop (i + (n + 1))) + 1
        = (n + 1) + spaceRun (bs.drop (i + (n + 1)))
      omega

/-! ### The skip -/

/-- One block step, with `fuel` bounding the block count: a full readable block
takes the whitespace word's first clear lane; an all-whitespace block advances
one block; anything else is `skipFrom`'s own result. -/
def maskSkipAux (bs : Bytes) (i fuel : Nat) : Nat :=
  match fuel with
  | 0 => skipFrom bs i
  | fuel + 1 =>
      if h : i + 64 ≤ bs.size then
        let z := firstNonSpace (spaceWordAt bs i h)
        if z < 64 then i + z else maskSkipAux bs (i + 64) fuel
      else skipFrom bs i

/-- The mask kernel's whitespace skip.  The fuel is `bs.size - i + 1`: a block
step consumes sixty-four bytes and one unit, so the bound covers every full
block a cursor can take before the scan reaches the tail or the end. -/
def maskSkip (bs : Bytes) (i : Nat) : Nat :=
  maskSkipAux bs i (bs.size - i + 1)

/-- The block scan is the reference skip at every cursor.  The fuel hypothesis
is what makes the block count finite; the initial fuel satisfies it for every
`i`. -/
theorem maskSkipAux_eq (bs : Bytes) (i fuel : Nat) (hfuel : bs.size ≤ i + fuel) :
    maskSkipAux bs i fuel = skipFrom bs i := by
  induction fuel generalizing i with
  | zero => unfold maskSkipAux; rfl
  | succ fuel ih =>
      unfold maskSkipAux
      by_cases h : i + 64 ≤ bs.size
      · rw [dite_eq_left h]
        dsimp only
        by_cases hz : firstNonSpace (spaceWordAt bs i h) < 64
        · rw [ite_eq_left hz]
          have hzf : (spaceWordAt bs i h).getLsbD (firstNonSpace (spaceWordAt bs i h))
              = false := firstNonSpace_getLsbD_false hz
          have hbit := spaceWordAt_getLsbD bs i h (k := firstNonSpace (spaceWordAt bs i h)) hz
          have hstop : ∀ b, bs[i + firstNonSpace (spaceWordAt bs i h)]? = some b →
              IsSpaceB b = false := by
            intro b hb
            have hget : bs[i + firstNonSpace (spaceWordAt bs i h)] = b :=
              (LeanLLVM.JSON.ByteString.getElem?_eq_some_iff.mp hb).2
            have hsp : IsSpaceB (bs[i + firstNonSpace (spaceWordAt bs i h)]'(by omega))
                = false := by
              rw [← hbit]
              exact hzf
            rwa [hget] at hsp
          have hall : ∀ (k : Nat) (b : UInt8), k < firstNonSpace (spaceWordAt bs i h) →
              bs[i + k]? = some b → IsSpaceB b = true := by
            intro k b hk hb
            have hmask := firstNonSpace_getLsbD_true (w := spaceWordAt bs i h) hk
            have hbitk := spaceWordAt_getLsbD bs i h (k := k) (by omega)
            have hsp : IsSpaceB (bs[i + k]'(by omega)) = true := by
              rw [← hbitk]
              exact hmask
            have hget : bs[i + k] = b := (LeanLLVM.JSON.ByteString.getElem?_eq_some_iff.mp hb).2
            rwa [hget] at hsp
          have hrun := spaceRun_drop_eq_of_prefix (bs := bs) (i := i)
            (m := firstNonSpace (spaceWordAt bs i h)) (by omega) hall hstop
          rw [skipFrom_def bs i, hrun]
        · rw [ite_eq_right hz]
          have hz64 : firstNonSpace (spaceWordAt bs i h) = 64 := by
            have := firstNonSpace_le (spaceWordAt bs i h)
            omega
          rw [ih (i := i + 64) (by omega)]
          have hall : ∀ (k : Nat) (b : UInt8), k < 64 → bs[i + k]? = some b →
              IsSpaceB b = true := by
            intro k b hk hb
            have hmask := firstNonSpace_getLsbD_true (w := spaceWordAt bs i h) (by
              rw [hz64]; exact hk)
            have hbitk := spaceWordAt_getLsbD bs i h (k := k) hk
            have hsp : IsSpaceB (bs[i + k]'(by omega)) = true := by
              rw [← hbitk]
              exact hmask
            have hget : bs[i + k] = b := (LeanLLVM.JSON.ByteString.getElem?_eq_some_iff.mp hb).2
            rwa [hget] at hsp
          have hrun := spaceRun_drop_eq_add (bs := bs) (i := i) (n := 64) h hall
          rw [skipFrom_def bs i, hrun, skipFrom_def bs (i + 64)]
          omega
      · rw [dite_eq_right h]

/-- The mask kernel's skip is the reference's law, for every byte string and
every cursor: no document, no alignment, no read position is assumed. -/
theorem maskSkip_eq (bs : Bytes) (i : Nat) : maskSkip bs i = skipFrom bs i := by
  unfold maskSkip
  exact maskSkipAux_eq bs i (bs.size - i + 1) (by omega)

end LeanLLVM.Refinement.JsonSkipMask
