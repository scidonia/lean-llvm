/-
The shipped fold's implementation agrees with its specification.

`StructuralSummary.summaryOfTape` is stated as `summaryLoop` and replaced at
code generation with `summaryOfTapeFast`.  That replacement is sound because
this module proves, for every `NativeTape`,

    summaryOfTapeFast t = summaryOfTape t

and `summaryOfTape` is the specification by definition.  Nothing here is
`unsafe`: the implementation's cursor reads carry the tape's
`16 + 8 * count` bound as erased proofs, and the theorem names the same term
the compiler substitutes.

The proof has two layers.  `stepRecord_eq` proves the fast tag decision is
`stepRecord`'s decision for one record; `foldWordLoop_eq` carries it through the
loop, with the count as a `UInt64` scalar and the bound `c.toNat ≤ i` that keeps
the increment from wrapping.  `summaryOfTapeFast_eq` discharges the initial
state: the tape ABI's `count = (size - 16) / 8` gives `16 + 8 * count ≤ size`,
and `size < USize.size` gives the no-overflow fact.
-/
import LeanLLVM.JSON.StructuralSummary

namespace LeanLLVM.JSON.StructuralFoldCorrect

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary

/-! ### Reading the tape with `uget` -/

theorem byteAt_eq (b : ByteArray) (p : USize) (h : p.toNat < b.size) :
    byteAt b p h = b.get! p.toNat := by
  cases b with
  | mk bs =>
    simp only [byteAt, ByteArray.uget, ByteArray.get!]
    have h' : p.toNat < bs.size := h
    rw [getElem!_pos bs p.toNat h']
    simp

theorem byteAtOffset_eq (b : ByteArray) (p k : USize)
    (h : p.toNat + k.toNat < b.size) (hu : b.size < USize.size) :
    byteAt b (p + k) (by
        rw [usize_add_toNat_of_lt (by omega)]
        exact h) = b.get! (p.toNat + k.toNat) := by
  rw [byteAt_eq]
  congr 1
  exact usize_add_toNat_of_lt (by omega)

theorem byteAtOffset_eq' (b : ByteArray) (p k : USize)
    (h : p.toNat + k.toNat < b.size) (hu : b.size < USize.size) :
    byteAtOffset b p k h hu = b.get! (p.toNat + k.toNat) :=
  byteAtOffset_eq b p k h hu

theorem wordAt_eq (b : ByteArray) (p : USize)
    (hp : p.toNat + 7 < b.size) (hu : b.size < USize.size) :
    wordAt b p hp hu = readWord b p.toNat := by
  unfold wordAt readWord
  simp only [byteAtOffset_eq']
  have h1 : p.toNat + (1:USize).toNat = p.toNat + 1 := by rw [usize_one_toNat]
  have h2 : p.toNat + (2:USize).toNat = p.toNat + 2 := by rw [usize_two_toNat]
  have h3 : p.toNat + (3:USize).toNat = p.toNat + 3 := by rw [usize_three_toNat]
  have h4 : p.toNat + (4:USize).toNat = p.toNat + 4 := by rw [usize_four_toNat]
  have h5 : p.toNat + (5:USize).toNat = p.toNat + 5 := by rw [usize_five_toNat]
  have h6 : p.toNat + (6:USize).toNat = p.toNat + 6 := by rw [usize_six_toNat]
  have h7 : p.toNat + (7:USize).toNat = p.toNat + 7 := by rw [usize_seven_toNat]
  rw [usize_zero_toNat, h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.add_zero]

/-! ### The tag decision -/

theorem uint64_five_toNat : (5:UInt64).toNat = 5 :=
  UInt64.toNat_ofNat_of_lt (by decide)

theorem kind_lt_sixteen (w : UInt64) : (w &&& 0xF).toNat < 16 := by
  rw [UInt64.toNat_and, UInt64.toNat_ofNat_of_lt (by decide : (15:Nat) < UInt64.size)]
  exact Nat.and_lt_two_pow w.toNat (by decide : (15:Nat) < 2^4)

theorem tagOf_spec (k : UInt64) (hk : k.toNat < 16) :
    tagOf k =
      (match k.toNat with
       | 0 => tagArrOpen | 1 => tagArrClose | 2 => tagObjOpen | 3 => tagObjClose
       | 4 => 0 | 5 => 0 | 6 => tagNull | 7 => tagTrue | 8 => tagFalse
       | 9 => tagNumber | 10 => tagString | _ => tagNull) := by
  generalize hn : k.toNat = n at hk ⊢
  have hklt : n < UInt64.size := Nat.lt_of_lt_of_le hk (by decide : 16 ≤ UInt64.size)
  have hk' : k = (OfNat.ofNat n : UInt64) :=
    UInt64.toNat_inj.mp (by rw [hn, UInt64.toNat_ofNat_of_lt hklt])
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨
      n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    (rw [h] at hk' ⊢
     simp only [tagOf, hk']
     decide)

theorem stepRecord_eq (t : NativeTape) (i : Nat) (s : Summary) :
    stepRecord t i s =
      (let w := t.word i
       let next := if i + 1 < t.count then some (t.word (i + 1)) else none
       let tag := tagOfRecord w next
       if tag != 0 then push s tag else s) := by
  unfold stepRecord tagOfRecord recKind
  dsimp only
  rw [tagOf_spec (t.word i &&& 0xF) (kind_lt_sixteen (t.word i))]
  have hcases : (t.word i &&& 0xF).toNat = 0 ∨ (t.word i &&& 0xF).toNat = 1 ∨
      (t.word i &&& 0xF).toNat = 2 ∨ (t.word i &&& 0xF).toNat = 3 ∨
      (t.word i &&& 0xF).toNat = 4 ∨ (t.word i &&& 0xF).toNat = 5 ∨
      (t.word i &&& 0xF).toNat = 6 ∨ (t.word i &&& 0xF).toNat = 7 ∨
      (t.word i &&& 0xF).toNat = 8 ∨ (t.word i &&& 0xF).toNat = 9 ∨
      (t.word i &&& 0xF).toNat = 10 ∨ (t.word i &&& 0xF).toNat = 11 ∨
      (t.word i &&& 0xF).toNat = 12 ∨ (t.word i &&& 0xF).toNat = 13 ∨
      (t.word i &&& 0xF).toNat = 14 ∨ (t.word i &&& 0xF).toNat = 15 := by
    have hlt := kind_lt_sixteen (t.word i)
    omega
  have hb : ∀ n : Nat, (t.word i &&& 0xF).toNat = n →
      ((t.word i &&& 0xF) == 10) = ((OfNat.ofNat n : UInt64) == 10) := by
    intro n hn
    congr 1
    exact UInt64.toNat_inj.mp (by
      rw [hn, UInt64.toNat_ofNat_of_lt]
      exact Nat.lt_of_lt_of_le (by omega) (by decide : 16 ≤ UInt64.size))
  rcases hcases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    (have hbn := hb _ h
     rw [h] at *
     rw [hbn]
     simp only [stringTag]
     by_cases hi : i + 1 < t.count <;> (simp only [hi]; split <;> simp_all +decide [recKind]))

/-! ### The loop -/

/-- The loop's result as a pair, with the count widened to `UInt64`. -/
def loopPair (s : Summary) : UInt64 × UInt64 := (s.digest, s.count.toUInt64)

theorem uint64_toUInt64_toNat (c : UInt64) : c.toNat.toUInt64 = c := by
  apply UInt64.toNat_inj.mp
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' c.toNat_lt_size]

theorem uint64_add_one_toNat (c : UInt64) (h : c.toNat + 1 < UInt64.size) :
    (c + 1).toNat = c.toNat + 1 := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  · rwa [UInt64.toNat_ofNat_of_lt (by decide : (1:Nat) < UInt64.size)]

/-- One step of the loop's `(hash, count)` update is `push`, when the count
does not wrap. -/
theorem loopSummary_push (tag : UInt8) (hash c : UInt64)
    (h : c.toNat + 1 < UInt64.size) :
    ({ count := (if hh : (tag != 0) = true then c + 1 else c).toNat,
       digest := (if hh : (tag != 0) = true then fnv hash tag else hash) } : Summary) =
    (if hh : (tag != 0) = true then push ⟨c.toNat, hash⟩ tag else ⟨c.toNat, hash⟩) := by
  by_cases ht : (tag != 0) = true
  · simp [ht, push, fnv, uint64_add_one_toNat c h]
  · simp [ht]

theorem foldWordLoop_eq (t : NativeTape) (hu : t.buffer.size < USize.size)
    (hcnt : t.count < UInt64.size) :
    ∀ (p remaining : USize)
      (hp : p.toNat + 8 * remaining.toNat ≤ t.buffer.size)
      (hash c : UInt64) (i : Nat),
      p.toNat = 16 + 8 * i → remaining.toNat = t.count - i → i ≤ t.count →
      c.toNat ≤ i →
      foldWordLoop t.buffer p remaining hp hu hash c =
        loopPair (summaryLoop t i (t.count - i) { count := c.toNat, digest := hash }) := by
  intro p remaining hp hash c i hp16 hrem hi hc
  revert i
  induction p, remaining, hp, hash, c using foldWordLoop.induct (hu := hu) with
  | case1 p hash c hp =>
      intro i hp16 hrem hi hc
      have hrem' : (0:Nat) = t.count - i := by simpa using hrem
      have hiz : i = t.count := by omega
      subst i
      simp [foldWordLoop.eq_def, summaryLoop, loopPair, uint64_toUInt64_toNat]
  | case2 p remaining hp hash c hr h1 hbyte w k tag h' c' ih =>
      intro i hp16 hrem hi hc
      have hpos : 0 < remaining.toNat := by
        have hz : (0:USize) < remaining := USize.pos_iff_ne_zero.mpr hr
        simpa using (USize.lt_iff_toNat_lt).mp hz
      have hne : t.count - i ≠ 0 := by omega
      have hi' : i + 1 ≤ t.count := by omega
      rw [foldWordLoop.eq_def]
      simp only [dif_neg hr]
      change foldWordLoop t.buffer (p + 8) (remaining - 1) _ hu h' c' =
        loopPair (summaryLoop t i (t.count - i) { count := c.toNat, digest := hash })
      have h8 : (p + 8).toNat = p.toNat + 8 := by
        rw [usize_add_toNat_of_lt (by rw [usize_eight_toNat]; omega), usize_eight_toNat]
      have hp16' : (p + 8).toNat = 16 + 8 * (i + 1) := by omega
      have hsub : (remaining - 1).toNat = remaining.toNat - 1 := by
        rw [USize.toNat_sub_of_le (a := remaining) (b := 1) (by
          rw [USize.le_iff_toNat_le, usize_one_toNat]; exact h1), usize_one_toNat]
      have hrem' : (remaining - 1).toNat = t.count - (i + 1) := by omega
      have hlt : c.toNat + 1 < UInt64.size := by
        have : c.toNat + 1 ≤ t.count := by omega
        exact Nat.lt_of_le_of_lt this hcnt
      have hcadd : (c + 1).toNat = c.toNat + 1 := uint64_add_one_toNat c hlt
      have hc' : c'.toNat ≤ i + 1 := by
        by_cases htag : (tag != 0) = true
        · simp [c', htag, hcadd]; omega
        · simp [c', htag]; omega
      rw [ih (i + 1) hp16' hrem' hi' hc']
      rw [show t.count - i = (t.count - (i + 1)) + 1 from by omega]
      rw [show summaryLoop t i ((t.count - (i + 1)) + 1) { count := c.toNat, digest := hash }
            = summaryLoop t (i + 1) (t.count - (i + 1)) (stepRecord t i { count := c.toNat, digest := hash }) from rfl]
      have hcond : (1 : USize) < remaining ↔ i + 1 < t.count := by
        rw [USize.lt_iff_toNat_lt, usize_one_toNat]
        omega
      have htag : tag =
          tagOfRecord (t.word i)
            (if i + 1 < t.count then some (t.word (i + 1)) else none) := by
        simp only [tag, k, w, tagOfRecord, stringTag, wordAt_eq, hp16, h8,
          NativeTape.word, recordOffset, hcond,
          show 16 + 8 * i + 8 = 16 + 8 * (i + 1) from by omega]
        by_cases hic : i + 1 < t.count <;> simp [hic]
      have hrec : ({ count := c'.toNat, digest := h' } : Summary) =
          stepRecord t i { count := c.toNat, digest := hash } := by
        rw [stepRecord_eq t i]
        simp only [c', h']
        rw [htag]
        rw [loopSummary_push _ hash c hlt]
        rfl
      rw [hrec]

/-! ### The initial state -/

theorem nat_toUInt64_toNat {n : Nat} (h : n < UInt64.size) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' h]

theorem usize_size_le_uint64_size : USize.size ≤ UInt64.size := by
  rcases USize.size_eq with h | h <;> rw [h] <;> decide

/-- The specification's count is at most the initial count plus the fuel. -/
theorem summaryLoop_count_le (t : NativeTape) (i fuel : Nat) (s : Summary) :
    (summaryLoop t i fuel s).count ≤ s.count + fuel := by
  induction fuel generalizing i s with
  | zero => simp [summaryLoop]
  | succ f ih =>
      rw [show summaryLoop t i (f + 1) s = summaryLoop t (i + 1) f (stepRecord t i s) from rfl]
      have h1 := ih (i + 1) (stepRecord t i s)
      have h2 : (stepRecord t i s).count ≤ s.count + 1 := by
        unfold stepRecord
        split <;> (dsimp only; split <;> simp [push])
      omega

/-- **The replacement theorem.**  The implementation code generation uses for
`summaryOfTape` returns the specification's summary on every tape. -/
theorem summaryOfTapeFast_eq (t : NativeTape) :
    summaryOfTapeFast t = summaryOfTape t := by
  unfold summaryOfTapeFast summaryOfTape
  by_cases h : 16 + 8 * t.count ≤ t.buffer.size
  · by_cases hu : t.buffer.size < USize.size
    · rw [dite_eq_left h, dite_eq_left hu]
      have hcount : t.count < USize.size := by omega
      have hrem : t.count.toUSize.toNat = t.count := by
        rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' hcount]
      have hp : (16 : USize).toNat + 8 * t.count.toUSize.toNat ≤ t.buffer.size := by
        rw [usize_sixteen_toNat, hrem]
        exact h
      have hcnt64 : t.count < UInt64.size := Nat.lt_of_lt_of_le hcount usize_size_le_uint64_size
      have hp16' : (16 : USize).toNat = 16 + 8 * 0 := by rw [usize_sixteen_toNat]
      have hrem' : t.count.toUSize.toNat = t.count - 0 := by simpa using hrem
      have hi0 : 0 ≤ t.count := by omega
      have hc0 : (0 : UInt64).toNat ≤ 0 := by decide
      have hloop := foldWordLoop_eq t hu hcnt64 (p := 16) (remaining := t.count.toUSize)
        hp seed 0 0 hp16' hrem' hi0 hc0
      change ({ count := (foldWordLoop t.buffer 16 t.count.toUSize hp hu seed 0).2.toNat,
                digest := (foldWordLoop t.buffer 16 t.count.toUSize hp hu seed 0).1 } : Summary)
          = summaryLoop t 0 t.count { count := 0, digest := seed }
      have hbound : (summaryLoop t 0 t.count { count := 0, digest := seed }).count < UInt64.size := by
        have hle := summaryLoop_count_le t 0 t.count { count := 0, digest := seed }
        have h0 : ({ count := 0, digest := seed } : Summary).count = 0 := rfl
        rw [h0] at hle
        omega
      rw [hloop]
      have hz : (0 : UInt64).toNat = 0 := UInt64.toNat_ofNat_of_lt' (by decide : (0:Nat) < UInt64.size)
      simp only [Nat.sub_zero, hz, loopPair]
      rw [nat_toUInt64_toNat hbound]
    · simp [hu, empty]
  · simp [h, empty]

end LeanLLVM.JSON.StructuralFoldCorrect
