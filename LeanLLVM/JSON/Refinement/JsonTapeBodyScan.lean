/-
The source-body scan, and its refinement to the policy reading.

`kernel/json/tape_bodyscan.h` makes one pass over a body's bytes and reports the
two policies the walk applies: a lone surrogate (`ED A0..BF`, the shape the
expander writes for an unpaired escape) and a noncharacter (U+FDD0..U+FDEF and
every U+nFFFE/U+nFFFF).  This module transcribes that scan and proves it against
the body's code-point reading (`escapeCodePoints`, `JsonEscapeSpec`).

The transcription is the kernel's loop shape: a candidate is the first byte at
or above `0xED`; a candidate at `0xED` is the three-byte surrogate check, one at
`0xEE..0xEF` the three-byte noncharacter check, one at `0xF0..0xF4` the
four-byte check, and `0xF5..0xFF` — which a validated body never holds — steps
one byte.  Every branch advances by the lead's RFC 3629 length, so a three-byte
lead is never read as four; that was the defect the refinement refutes.

The policy statement is the reading's, not a byte pattern's.  A surrogate ends
the kernel's scan, so a noncharacter *after* the first surrogate is not reported
(the walk refuses the surrogate first); a noncharacter before it is.  The two
commands are `twBodyScan_nonchar_iff` and `twBodyScan_surrogate_iff`; the
reported offsets are pinned by the `#guard`s on the counterexample and
surrogate bodies below.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidate

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

set_option autoImplicit false
set_option maxRecDepth 8000

/-! ### The transcription -/

/-- What `tw_body_scan` returns: the two policy bits and the byte index of the
first noncharacter and first surrogate when the corresponding bit is set. -/
structure BodyScan where
  /-- A noncharacter was found before the first surrogate. -/
  nonchar : Bool
  /-- A surrogate was found. -/
  surrogate : Bool
  /-- The first noncharacter's lead byte (meaningful only when `nonchar`). -/
  nc : Nat
  /-- The first surrogate's lead byte (meaningful only when `surrogate`). -/
  sur : Nat
deriving DecidableEq, Repr

/-- The four-byte branch's code point, `(c & 0x07) << 18 | ...`. -/
def cp4 (b0 b1 b2 b3 : UInt8) : Nat :=
  ((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
    ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)

/-- The three-byte branch's code point, `(c & 0x0F) << 12 | ...`. -/
def cp3 (b0 b1 b2 : UInt8) : Nat :=
  ((b0.toNat &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) |||
    (b2.toNat &&& 0x3F)

/-- The kernel loop, with the list it is reading and the absolute index of that
list's first byte.  The C entry point runs it with `base = 0`, `found = 0` and a
sentinel `nc`; the index is the only difference from the byte pointer, and it is
what the reported offsets are in. -/
def scanFrom : List UInt8 → Nat → Bool → Nat → BodyScan
  | [], _, found, nc => ⟨found, false, nc, 0⟩
  | b0 :: t, base, found, nc =>
      if b0 < (0xED : UInt8) then
        scanFrom t (base + 1) found nc
      else if b0 = (0xED : UInt8) then
        match ht : t with
        | b1 :: _ =>
            if (0xA0 : UInt8) ≤ b1 && b1 ≤ (0xBF : UInt8) then
              ⟨found, true, nc, base⟩
            else scanFrom (t.drop 2) (base + 3) found nc
        | [] => scanFrom (t.drop 2) (base + 3) found nc
      else if b0 < (0xF0 : UInt8) then
        match ht : t with
        | b1 :: b2 :: _ =>
            let cp := cp3 b0 b1 b2
            if IsNoncharacter cp then
              if found then scanFrom (t.drop 2) (base + 3) found nc
              else scanFrom (t.drop 2) (base + 3) true base
            else scanFrom (t.drop 2) (base + 3) found nc
        | _ => scanFrom (t.drop 2) (base + 3) found nc
      else if b0 < (0xF5 : UInt8) then
        match ht : t with
        | b1 :: b2 :: b3 :: _ =>
            let cp := cp4 b0 b1 b2 b3
            if IsSurrogateCp cp then
              ⟨found, true, nc, base⟩
            else if IsNoncharacter cp then
              if found then scanFrom (t.drop 3) (base + 4) found nc
              else scanFrom (t.drop 3) (base + 4) true base
            else scanFrom (t.drop 3) (base + 4) found nc
        | _ => scanFrom (t.drop 3) (base + 4) found nc
      else
        scanFrom t (base + 1) found nc
termination_by bs => bs.length
decreasing_by
  all_goals
    try rw [ht] at *
    simp only [List.length_cons, List.length_drop] at *
    omega

/-- `tw_body_scan` at the body's first byte. -/
def twBodyScan (bs : List UInt8) : BodyScan := scanFrom bs 0 false 0

/-! ### The counterexample bodies

The two bodies the refuted refinement used.  `EE 8F BF 7E` is U+E3FF followed
by `~`: clean, and the fixed scan says so.  `EE 80 80 EF BF BE` is U+E000 then
U+FFFE: the noncharacter is at byte 3, and the fixed scan reports it. -/

#guard (twBodyScan [0xEE, 0x8F, 0xBF, 0x7E]).nonchar = false
#guard (twBodyScan [0xEE, 0x8F, 0xBF, 0x7E]).surrogate = false
#guard (twBodyScan [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE]).nonchar = true
#guard (twBodyScan [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE]).nc = 3
#guard (twBodyScan [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE]).surrogate = false

/-! ### The reading's head

A nonempty successful reading has a head: `decodeHead` reads one code point and
the rest's reading is the reading of the remaining bytes.  The fuel is not part
of the fact, because a successful step always consumes at least one byte. -/

theorem escapeCodePoints_cons_some {b : UInt8} {bs : List UInt8} {cps : List Nat}
    (h : escapeCodePoints (b :: bs) = some cps) :
    ∃ c rest cps', decodeHead (b :: bs) = some (c, rest) ∧
      escapeCodePoints rest = some cps' ∧ cps = c :: cps' := by
  unfold escapeCodePoints at h
  rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 from by simp] at h
  rw [escapeCodePointsGo_cons] at h
  cases hd : decodeHead (b :: bs) with
  | none =>
      rw [hd] at h
      simp at h
  | some p =>
      obtain ⟨c, rest⟩ := p
      rw [hd] at h
      dsimp only at h
      rw [escapeCodePointsGo_seed] at h
      obtain ⟨cps', hgo, hmap⟩ := Option.map_eq_some_iff.mp h
      have hlt : rest.length < bs.length + 1 := by
        have := decodeHead_length_lt hd
        simpa using this
      have hread : escapeCodePoints rest = some cps' := by
        unfold escapeCodePoints
        have hk : rest.length + 1 ≤ bs.length + 1 := by omega
        have hmono := escapeCodePointsGo_mono_ge (bs := rest) (acc := [])
          (k := rest.length + 1) (by omega : rest.length + 1 ≤ rest.length + 1)
          (bs.length - rest.length)
        have heq : rest.length + 1 + (bs.length - rest.length) = bs.length + 1 := by omega
        rw [heq, hgo] at hmono
        exact hmono.symm
      exact ⟨c, rest, cps', rfl, hread, by rw [← hmap]; simp⟩

/-- A successful reading of the empty list is the empty reading. -/
theorem escapeCodePoints_eq_some_nil {bs : List UInt8} (h : escapeCodePoints bs = some []) :
    bs = [] := by
  cases bs with
  | nil => rfl
  | cons b bs =>
      obtain ⟨c, rest, cps', _, _, hcps⟩ := escapeCodePoints_cons_some h
      simp at hcps

/-! ### Unfolding the loop

The equations the semantic proof uses, one per branch the kernel can take.  The
list argument is a cons here, so each is the kernel's own conditional on the
already-read bytes. -/

theorem scanFrom_skip {b : UInt8} {t : List UInt8} {base : Nat} {found : Bool}
    {nc : Nat} (hb : b < (0xED : UInt8)) :
    scanFrom (b :: t) base found nc = scanFrom t (base + 1) found nc := by
  conv => lhs; rw [scanFrom.eq_def]
  simp [hb]

theorem scanFrom_ed_sur {b1 : UInt8} {t : List UInt8} {base : Nat} {found : Bool}
    {nc : Nat} (h1 : (0xA0 : UInt8) ≤ b1) (h2 : b1 ≤ (0xBF : UInt8)) :
    scanFrom ((0xED : UInt8) :: b1 :: t) base found nc = ⟨found, true, nc, base⟩ := by
  conv => lhs; rw [scanFrom.eq_def]
  simp [h1, h2]

theorem scanFrom_ed_nosur {b1 : UInt8} {t : List UInt8} {base : Nat} {found : Bool}
    {nc : Nat} (h1 : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8))) :
    scanFrom ((0xED : UInt8) :: b1 :: t) base found nc =
      scanFrom (t.drop 1) (base + 3) found nc := by
  have hb : ¬ ((0xA0 : UInt8) ≤ b1 && b1 ≤ (0xBF : UInt8)) = true := by
    intro hh
    exact h1 (by simpa using hh)
  conv => lhs; rw [scanFrom.eq_def]
  simp [hb]

theorem scanFrom_three {b0 b1 b2 : UInt8} {t : List UInt8} {base : Nat}
    {found : Bool} {nc : Nat}
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ 0xED) (hlt : b0 < (0xF0 : UInt8)) :
    scanFrom (b0 :: b1 :: b2 :: t) base found nc =
      (if IsNoncharacter (cp3 b0 b1 b2) then
        (if found then scanFrom t (base + 3) found nc
         else scanFrom t (base + 3) true base)
      else scanFrom t (base + 3) found nc) := by
  have h1 : ¬ b0 < (0xED : UInt8) := UInt8.not_lt.mpr hge
  conv => lhs; rw [scanFrom.eq_def]
  simp [h1, hne, hlt]

theorem scanFrom_four {b0 b1 b2 b3 : UInt8} {t : List UInt8} {base : Nat}
    {found : Bool} {nc : Nat}
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ 0xED) (hge3 : ¬ b0 < (0xF0 : UInt8))
    (hlt : b0 < (0xF5 : UInt8)) :
    scanFrom (b0 :: b1 :: b2 :: b3 :: t) base found nc =
      (if IsSurrogateCp (cp4 b0 b1 b2 b3) then ⟨found, true, nc, base⟩
       else if IsNoncharacter (cp4 b0 b1 b2 b3) then
        (if found then scanFrom t (base + 4) found nc
         else scanFrom t (base + 4) true base)
       else scanFrom t (base + 4) found nc) := by
  have h1 : ¬ b0 < (0xED : UInt8) := UInt8.not_lt.mpr hge
  have h2 : ¬ b0 < (0xF0 : UInt8) := hge3
  conv => lhs; rw [scanFrom.eq_def]
  simp [h1, hne, h2, hlt]

theorem scanFrom_five {b0 : UInt8} {t : List UInt8} {base : Nat} {found : Bool}
    {nc : Nat} (hge : (0xF5 : UInt8) ≤ b0) :
    scanFrom (b0 :: t) base found nc = scanFrom t (base + 1) found nc := by
  have h1 : ¬ b0 < (0xED : UInt8) :=
    UInt8.not_lt.mpr (UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xF5) hge)
  have h2 : b0 ≠ (0xED : UInt8) := by
    intro h; rw [h] at hge; exact absurd hge (by decide)
  have h3 : ¬ b0 < (0xF0 : UInt8) :=
    UInt8.not_lt.mpr (UInt8.le_trans (by decide : (0xF0 : UInt8) ≤ 0xF5) hge)
  have h4 : ¬ b0 < (0xF5 : UInt8) := UInt8.not_lt.mpr hge
  conv => lhs; rw [scanFrom.eq_def]
  simp [h1, h2, h3, h4]


/-! ### The code-point arithmetic

The kernel's masked shifts are the decoder's place values when the bytes are
continuation bytes.  `or_shift_add` is the disjoint-fields identity, and
`cp3_eq`/`cp4_eq` are the branch forms of it. -/

theorem and_0f_eq (n : Nat) (h1 : 0xE0 ≤ n) (h2 : n ≤ 0xEF) : n &&& 0x0F = n - 0xE0 := by
  have h : n &&& 0x0F = n % 16 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 4
  rw [h]
  omega

theorem and_3f_eq (n : Nat) (h1 : 0x80 ≤ n) (h2 : n ≤ 0xBF) : n &&& 0x3F = n - 0x80 := by
  have h : n &&& 0x3F = n % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 6
  rw [h]
  omega

theorem and_07_eq (n : Nat) (h1 : 0xF0 ≤ n) (h2 : n ≤ 0xF4) : n &&& 0x07 = n - 0xF0 := by
  have h : n &&& 0x07 = n % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 3
  rw [h]
  omega

theorem or_shift_add (x y z : Nat) (hx : x < 0x10) (hy : y < 0x40) (hz : z < 0x40) :
    (x <<< 12) ||| (y <<< 6) ||| z = x * 0x1000 + y * 0x40 + z := by
  have hyz : y * 0x40 + z < 0x1000 := by
    have : y * 0x40 ≤ 0x3F * 0x40 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hy)
    omega
  have h1 : (y <<< 6) ||| z = y * 0x40 + z := by
    have := Nat.two_pow_add_eq_or_of_lt (b := z) (i := 6) (a := y) hz
    rw [Nat.shiftLeft_eq]
    simp only [show (2 : Nat) ^ 6 = 0x40 from by decide] at this ⊢
    simpa [Nat.mul_comm] using this.symm
  have h2 : (x <<< 12) ||| (y * 0x40 + z) = x * 0x1000 + (y * 0x40 + z) := by
    have := Nat.two_pow_add_eq_or_of_lt (b := y * 0x40 + z) (i := 12) (a := x) hyz
    rw [Nat.shiftLeft_eq]
    simp only [show (2 : Nat) ^ 12 = 0x1000 from by decide] at this ⊢
    simpa [Nat.mul_comm] using this.symm
  rw [Nat.or_assoc, h1, h2]
  omega

theorem or_shift_add4 (x y z w : Nat) (hx : x < 0x08) (hy : y < 0x40)
    (hz : z < 0x40) (hw : w < 0x40) :
    (x <<< 18) ||| (y <<< 12) ||| (z <<< 6) ||| w =
      x * 0x40000 + y * 0x1000 + z * 0x40 + w := by
  have hzw : z * 0x40 + w < 0x1000 := by
    have : z * 0x40 ≤ 0x3F * 0x40 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hz)
    omega
  have hyzw : y * 0x1000 + (z * 0x40 + w) < 0x40000 := by
    have : y * 0x1000 ≤ 0x3F * 0x1000 := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hy)
    omega
  have h1 : (z <<< 6) ||| w = z * 0x40 + w := by
    have := Nat.two_pow_add_eq_or_of_lt (b := w) (i := 6) (a := z) hw
    rw [Nat.shiftLeft_eq]
    simp only [show (2 : Nat) ^ 6 = 0x40 from by decide] at this ⊢
    simpa [Nat.mul_comm] using this.symm
  have h2 : (y <<< 12) ||| (z * 0x40 + w) = y * 0x1000 + (z * 0x40 + w) := by
    have := Nat.two_pow_add_eq_or_of_lt (b := z * 0x40 + w) (i := 12) (a := y) hzw
    rw [Nat.shiftLeft_eq]
    simp only [show (2 : Nat) ^ 12 = 0x1000 from by decide] at this ⊢
    simpa [Nat.mul_comm] using this.symm
  have h3 : (x <<< 18) ||| (y * 0x1000 + (z * 0x40 + w)) =
      x * 0x40000 + (y * 0x1000 + (z * 0x40 + w)) := by
    have := Nat.two_pow_add_eq_or_of_lt (b := y * 0x1000 + (z * 0x40 + w))
      (i := 18) (a := x) hyzw
    rw [Nat.shiftLeft_eq]
    simp only [show (2 : Nat) ^ 18 = 0x40000 from by decide] at this ⊢
    simpa [Nat.mul_comm] using this.symm
  rw [Nat.or_assoc, Nat.or_assoc, h1, h2, h3]
  omega

theorem cp3_eq (b0 b1 b2 : UInt8) (h0 : 0xE0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xEF)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF) :
    cp3 b0 b1 b2 = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
      (b2.toNat - 0x80) := by
  unfold cp3
  rw [and_0f_eq b0.toNat h0 h0', and_3f_eq b1.toNat h1 h1',
    and_3f_eq b2.toNat h2 h2']
  have hx : b0.toNat - 0xE0 < 0x10 := by omega
  have hy : b1.toNat - 0x80 < 0x40 := by omega
  have hz : b2.toNat - 0x80 < 0x40 := by omega
  exact or_shift_add _ _ _ hx hy hz

theorem cp4_eq (b0 b1 b2 b3 : UInt8) (h0 : 0xF0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xF4)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat) (h3' : b3.toNat ≤ 0xBF) :
    cp4 b0 b1 b2 b3 = (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
  unfold cp4
  rw [and_07_eq b0.toNat h0 h0', and_3f_eq b1.toNat h1 h1',
    and_3f_eq b2.toNat h2 h2', and_3f_eq b3.toNat h3 h3']
  have hx : b0.toNat - 0xF0 < 0x08 := by omega
  have hy : b1.toNat - 0x80 < 0x40 := by omega
  have hz : b2.toNat - 0x80 < 0x40 := by omega
  have hw : b3.toNat - 0x80 < 0x40 := by omega
  exact or_shift_add4 _ _ _ _ hx hy hz hw


/-! ### Policy predicates and the clean-prefix form -/

/-- The reading holds a noncharacter. -/
def HasNonchar (cps : List Nat) : Prop := ∃ c ∈ cps, IsNoncharacter c = true

/-- The reading holds a surrogate. -/
def HasSurrogate (cps : List Nat) : Prop := ∃ c ∈ cps, IsSurrogateCp c = true

/-- The take-while predicate: keep code points up to the first surrogate. -/
def NotSurrogate (c : Nat) : Bool := !IsSurrogateCp c

theorem hasNonchar_append {a b : List Nat} :
    HasNonchar (a ++ b) ↔ HasNonchar a ∨ HasNonchar b := by
  unfold HasNonchar
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append.mpr (Or.inl hc), h⟩
    · exact ⟨c, List.mem_append.mpr (Or.inr hc), h⟩

theorem hasSurrogate_append {a b : List Nat} :
    HasSurrogate (a ++ b) ↔ HasSurrogate a ∨ HasSurrogate b := by
  unfold HasSurrogate
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append.mpr (Or.inl hc), h⟩
    · exact ⟨c, List.mem_append.mpr (Or.inr hc), h⟩

theorem hasNonchar_singleton {c : Nat} : HasNonchar [c] ↔ IsNoncharacter c = true := by
  unfold HasNonchar
  constructor
  · rintro ⟨d, hd, h⟩
    simp at hd
    subst hd
    exact h
  · intro h
    exact ⟨c, by simp, h⟩

theorem hasSurrogate_singleton {c : Nat} : HasSurrogate [c] ↔ IsSurrogateCp c = true := by
  unfold HasSurrogate
  constructor
  · rintro ⟨d, hd, h⟩
    simp at hd
    subst hd
    exact h
  · intro h
    exact ⟨c, by simp, h⟩

theorem not_hasNonchar_of_forall {l : List Nat}
    (h : ∀ c ∈ l, IsNoncharacter c = false) : ¬ HasNonchar l := by
  rintro ⟨c, hc, hn⟩
  have := h c hc
  rw [this] at hn
  exact Bool.noConfusion hn

theorem not_hasSurrogate_of_forall {l : List Nat}
    (h : ∀ c ∈ l, IsSurrogateCp c = false) : ¬ HasSurrogate l := by
  rintro ⟨c, hc, hs⟩
  have := h c hc
  rw [this] at hs
  exact Bool.noConfusion hs

theorem takeWhile_NotSur_cons_pos {c : Nat} {l : List Nat} (h : IsSurrogateCp c = false) :
    (c :: l).takeWhile NotSurrogate = c :: l.takeWhile NotSurrogate := by
  apply List.takeWhile_cons_of_pos
  simp [NotSurrogate, h]

theorem takeWhile_NotSur_cons_neg {c : Nat} {l : List Nat} (h : IsSurrogateCp c = true) :
    (c :: l).takeWhile NotSurrogate = [] := by
  apply List.takeWhile_cons_of_neg
  simp [NotSurrogate, h]

theorem takeWhile_NotSur_append_of_clean {a b : List Nat}
    (h : ∀ c ∈ a, IsSurrogateCp c = false) :
    (a ++ b).takeWhile NotSurrogate = a ++ b.takeWhile NotSurrogate := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      have hx : IsSurrogateCp x = false := h x (by simp)
      have hxs : ∀ c ∈ xs, IsSurrogateCp c = false := fun c hc => h c (by simp [hc])
      rw [List.cons_append, takeWhile_NotSur_cons_pos hx,
        ih hxs, List.cons_append]

/-- The arithmetic content of `IsNoncharacter`, as propositions.  The `decide`
terms are read out explicitly so elimination never has to reduce the modulo. -/
theorem isNoncharacter_true_imp {c : Nat} (h : IsNoncharacter c = true) :
    (0xFDD0 ≤ c ∧ c ≤ 0xFDEF) ∨ c % 0x10000 = 0xFFFE ∨ c % 0x10000 = 0xFFFF := by
  unfold IsNoncharacter at h
  have h' : (decide (0xFDD0 ≤ c) && decide (c ≤ 0xFDEF) || decide (c % 0x10000 = 0xFFFE) ||
      decide (c % 0x10000 = 0xFFFF)) = true := h
  rw [Bool.or_eq_true] at h'
  rcases h' with hA | hD
  · rw [Bool.or_eq_true, Bool.and_eq_true] at hA
    rcases hA with ⟨ha, hb⟩ | hc
    · exact Or.inl ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩
    · exact Or.inr (Or.inl (of_decide_eq_true hc))
  · exact Or.inr (Or.inr (of_decide_eq_true hD))

/-- A noncharacter is never a surrogate: the ranges are disjoint (the nearest
noncharacter is U+FDD0, above `0xDFFF`). -/
theorem isNoncharacter_not_surrogate {c : Nat} (h : IsNoncharacter c = true) :
    ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF) := by
  rintro ⟨h1, h2⟩
  rcases isNoncharacter_true_imp h with ⟨h3, _⟩ | h3 | h3
  · omega
  · have hc : c % 0x10000 = c := Nat.mod_eq_of_lt (by omega)
    rw [hc] at h3
    omega
  · have hc : c % 0x10000 = c := Nat.mod_eq_of_lt (by omega)
    rw [hc] at h3
    omega

theorem isSurrogateCp_false_of_isNoncharacter {c : Nat} (h : IsNoncharacter c = true) :
    IsSurrogateCp c = false := by
  have hnot := isNoncharacter_not_surrogate h
  unfold IsSurrogateCp
  cases hb : (decide (0xD800 ≤ c) && decide (c ≤ 0xDFFF)) with
  | false => rfl
  | true => exact absurd (by simpa using hb) hnot

theorem isNoncharacter_false_of_lt_fdd0 {c : Nat} (h : c < 0xFDD0) :
    IsNoncharacter c = false := by
  cases hb : IsNoncharacter c with
  | false => rfl
  | true =>
      rcases isNoncharacter_true_imp hb with ⟨h2, _⟩ | h2 | h2
      · omega
      · have hc : c % 0x10000 = c := Nat.mod_eq_of_lt (by omega)
        rw [hc] at h2
        omega
      · have hc : c % 0x10000 = c := Nat.mod_eq_of_lt (by omega)
        rw [hc] at h2
        omega

theorem isNoncharacter_false_of_lt_800 {c : Nat} (h : c < 0x800) :
    IsNoncharacter c = false :=
  isNoncharacter_false_of_lt_fdd0 (by omega)

theorem isSurrogateCp_false_of_lt_d800 {c : Nat} (h : c < 0xD800) :
    IsSurrogateCp c = false := by
  cases hb : IsSurrogateCp c with
  | false => rfl
  | true =>
      unfold IsSurrogateCp at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      omega

theorem isSurrogateCp_false_of_ge_e000 {c : Nat} (h : 0xE000 ≤ c) :
    IsSurrogateCp c = false := by
  cases hb : IsSurrogateCp c with
  | false => rfl
  | true =>
      unfold IsSurrogateCp at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      omega


/-! ### The refinement

The scan's verdicts are the reading's.  A surrogate ends the scan, so the
noncharacter verdict is about the reading up to the first surrogate — which is
exactly `takeWhile NotSurrogate` — and the surrogate verdict is about the whole
reading. -/

theorem hasNonchar_cons {c : Nat} {l : List Nat} :
    HasNonchar (c :: l) ↔ IsNoncharacter c = true ∨ HasNonchar l := by
  rw [show c :: l = [c] ++ l from rfl, hasNonchar_append, hasNonchar_singleton]

theorem hasSurrogate_cons {c : Nat} {l : List Nat} :
    HasSurrogate (c :: l) ↔ IsSurrogateCp c = true ∨ HasSurrogate l := by
  rw [show c :: l = [c] ++ l from rfl, hasSurrogate_append, hasSurrogate_singleton]

theorem clean_prefix_nonchar {cpsPre : List Nat} {c : Nat} {found : Bool}
    (hnc : found = true ↔ HasNonchar cpsPre) (hc_nc : IsNoncharacter c = false) :
    found = true ↔ HasNonchar (cpsPre ++ [c]) := by
  rw [hasNonchar_append, hasNonchar_singleton]
  constructor
  · intro hf; exact Or.inl (hnc.mp hf)
  · rintro (h | h)
    · exact hnc.mpr h
    · rw [hc_nc] at h; exact Bool.noConfusion h

theorem clean_prefix_sur {cpsPre : List Nat} {c : Nat}
    (hns : ¬ HasSurrogate cpsPre) (hc_sur : IsSurrogateCp c = false) :
    ¬ HasSurrogate (cpsPre ++ [c]) := by
  rw [hasSurrogate_append, hasSurrogate_singleton]
  rintro (h | h)
  · exact hns h
  · rw [hc_sur] at h; exact Bool.noConfusion h

theorem clean_nonchar_rhs {cpsPre cps' : List Nat} {c : Nat}
    (hc_sur : IsSurrogateCp c = false) :
    HasNonchar (cpsPre ++ (c :: cps').takeWhile NotSurrogate) ↔
      HasNonchar (cpsPre ++ [c] ++ cps'.takeWhile NotSurrogate) := by
  have hsingle : cpsPre ++ [c] ++ cps'.takeWhile NotSurrogate =
      cpsPre ++ (c :: cps'.takeWhile NotSurrogate) := by
    rw [List.append_assoc]; rfl
  rw [takeWhile_NotSur_cons_pos hc_sur, hsingle]

theorem clean_sur_rhs {cps' : List Nat} {c : Nat} (hc_sur : IsSurrogateCp c = false) :
    HasSurrogate (c :: cps') ↔ HasSurrogate cps' := by
  rw [hasSurrogate_cons]
  simp [hc_sur]

theorem nonchar_prefix {cpsPre : List Nat} {c : Nat} (hc : IsNoncharacter c = true) :
    HasNonchar (cpsPre ++ [c]) := by
  rw [hasNonchar_append, hasNonchar_singleton]
  exact Or.inr hc

theorem nonchar_not_sur {c : Nat} (hc : IsNoncharacter c = true) :
    IsSurrogateCp c = false := isSurrogateCp_false_of_isNoncharacter hc

theorem surrogate_has {c : Nat} {cps' : List Nat} (hc : IsSurrogateCp c = true) :
    HasSurrogate (c :: cps') := by
  rw [hasSurrogate_cons]; exact Or.inl hc

theorem surrogate_takeWhile {cpsPre : List Nat} {c : Nat} {cps' : List Nat}
    (hc : IsSurrogateCp c = true) :
    (cpsPre ++ (c :: cps').takeWhile NotSurrogate) = cpsPre := by
  rw [takeWhile_NotSur_cons_neg hc, List.append_nil]


/-- **The loop's verdicts are the reading's.**  `base` is the absolute index of
the list's first byte and `cpsPre` the code points already accepted before it;
`found` says whether one of them is a noncharacter.  The noncharacter verdict is
about the reading up to the first surrogate (the scan stops there), and the
surrogate verdict is about the whole reading. -/
theorem scanFrom_spec (bs : List UInt8) (base : Nat) (found : Bool) (nc : Nat)
    (cpsPre cpsSuf : List Nat)
    (hread : escapeCodePoints (bs.drop base) = some cpsSuf)
    (hns : ¬ HasSurrogate cpsPre)
    (hnc : found = true ↔ HasNonchar cpsPre) :
    ((scanFrom (bs.drop base) base found nc).nonchar = true ↔
        HasNonchar (cpsPre ++ cpsSuf.takeWhile NotSurrogate)) ∧
    ((scanFrom (bs.drop base) base found nc).surrogate = true ↔ HasSurrogate cpsSuf) := by
  induction cpsSuf generalizing base found nc cpsPre with
  | nil =>
      have hnil : bs.drop base = [] := escapeCodePoints_eq_some_nil hread
      have hscan : scanFrom (bs.drop base) base found nc = ⟨found, false, nc, 0⟩ := by
        rw [hnil]; simp [scanFrom]
      refine ⟨?_, ?_⟩
      · rw [hscan]
        simpa [HasNonchar] using hnc
      · rw [hscan]
        simp [HasSurrogate]
  | cons c cps' ih =>
      cases hdrop : bs.drop base with
      | nil =>
          rw [hdrop] at hread
          simp [escapeCodePoints, escapeCodePointsGo] at hread
      | cons b0 t =>
          rw [hdrop] at hread
          obtain ⟨c0, rest, cps'', hd, hread', hcps⟩ := escapeCodePoints_cons_some hread
          simp only [List.cons.injEq] at hcps
          obtain ⟨rfl, rfl⟩ := hcps
          by_cases h80 : b0 < (0x80 : UInt8)
          · -- one-byte head
            have hd1 : decodeHead (b0 :: t) = some (b0.toNat, t) := by simp [decodeHead, h80]
            rw [hd1] at hd
            simp only [Option.some.injEq, Prod.mk.injEq] at hd
            obtain ⟨hc, hrest⟩ := hd
            rw [← hrest] at hread'
            have hb : b0 < (0xED : UInt8) := by
              rw [UInt8.lt_iff_toNat_lt] at h80 ⊢
              simp at h80 ⊢
              omega
            have hc_nc : IsNoncharacter c = false := by
              rw [← hc]
              apply isNoncharacter_false_of_lt_800
              rw [UInt8.lt_iff_toNat_lt] at h80
              simp at h80
              omega
            have hc_sur : IsSurrogateCp c = false := by
              rw [← hc]
              apply isSurrogateCp_false_of_lt_d800
              rw [UInt8.lt_iff_toNat_lt] at h80
              simp at h80
              omega
            have hbnd : bs.drop (base + 1) = t := by
              rw [← List.drop_drop, hdrop]; rfl
            have ihres := ih (base + 1) found nc (cpsPre ++ [c]) (by rw [hbnd]; exact hread')
              (clean_prefix_sur hns hc_sur) (clean_prefix_nonchar hnc hc_nc)
            have hscan : scanFrom (b0 :: t) base found nc = scanFrom t (base + 1) found nc :=
              scanFrom_skip hb
            refine ⟨?_, ?_⟩
            · rw [hscan, ← hbnd]
              exact ihres.1.trans (clean_nonchar_rhs hc_sur).symm
            · rw [hscan, ← hbnd]
              exact ihres.2.trans (clean_sur_rhs hc_sur).symm
          · by_cases hc2 : b0 < (0xC2 : UInt8)
            · -- continuation byte at a boundary: not a reading
              exfalso; simpa [decodeHead, h80, hc2] using hd
            · by_cases he0 : b0 < (0xE0 : UInt8)
              · -- two-byte head
                cases t with
                | nil => exfalso; simpa [decodeHead, h80, hc2, he0] using hd
                | cons b1 t1 =>
                    by_cases ht : IsUtf8Tail b1 = true
                    · have hd1 : decodeHead (b0 :: b1 :: t1) =
                          some ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80), t1) := by
                        simp [decodeHead, h80, hc2, he0, ht]
                      rw [hd1] at hd
                      simp only [Option.some.injEq, Prod.mk.injEq] at hd
                      obtain ⟨hc, hrest⟩ := hd
                      rw [← hrest] at hread'
                      have hb0 : b0 < (0xED : UInt8) := by
                        rw [UInt8.lt_iff_toNat_lt] at he0 ⊢; simp at he0 ⊢; omega
                      have hb1 : b1 < (0xED : UInt8) := by
                        have := isUtf8Tail_iff b1 |>.mp ht
                        rw [UInt8.lt_iff_toNat_lt]
                        simp
                        omega
                      have hb1' := isUtf8Tail_iff b1 |>.mp ht
                      have hb0lo : 0xC2 ≤ b0.toNat :=
                        UInt8.le_iff_toNat_le.mp (UInt8.not_lt.mp hc2)
                      have hb0hi : b0.toNat < 0xE0 := UInt8.lt_iff_toNat_lt.mp he0
                      have hc_nc : IsNoncharacter c = false := by
                        rw [← hc]
                        apply isNoncharacter_false_of_lt_800
                        omega
                      have hc_sur : IsSurrogateCp c = false := by
                        rw [← hc]
                        apply isSurrogateCp_false_of_lt_d800
                        omega
                      have hbnd : bs.drop (base + 2) = t1 := by
                        rw [← List.drop_drop, hdrop]; rfl
                      have ihres := ih (base + 2) found nc (cpsPre ++ [c]) (by rw [hbnd]; exact hread')
                        (clean_prefix_sur hns hc_sur) (clean_prefix_nonchar hnc hc_nc)
                      have hscan : scanFrom (b0 :: b1 :: t1) base found nc =
                          scanFrom t1 (base + 2) found nc := by
                        rw [scanFrom_skip hb0, scanFrom_skip hb1]
                      refine ⟨?_, ?_⟩
                      · rw [hscan, ← hbnd]
                        exact ihres.1.trans (clean_nonchar_rhs hc_sur).symm
                      · rw [hscan, ← hbnd]
                        exact ihres.2.trans (clean_sur_rhs hc_sur).symm
                    · exfalso; exact absurd hd (by simp [decodeHead, h80, hc2, he0, ht])
              · by_cases hf0 : b0 < (0xF0 : UInt8)
                · -- three-byte head
                  cases t with
                  | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0] using hd
                  | cons b1 t1 =>
                      cases t1 with
                      | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0] using hd
                      | cons b2 t2 =>
                          by_cases ht1 : IsUtf8Tail b1 = true
                          · by_cases ht2 : IsUtf8Tail b2 = true
                            · have hd1 : decodeHead (b0 :: b1 :: b2 :: t2) =
                                  some ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                                    (b2.toNat - 0x80), t2) := by
                                simp [decodeHead, h80, hc2, he0, hf0, ht1, ht2]
                              rw [hd1] at hd
                              simp only [Option.some.injEq, Prod.mk.injEq] at hd
                              obtain ⟨hc, hrest⟩ := hd
                              rw [← hrest] at hread'
                              have hb1' := isUtf8Tail_iff b1 |>.mp ht1
                              have hb2' := isUtf8Tail_iff b2 |>.mp ht2
                              have hb0le : b0.toNat ≤ 0xEF := by
                                rw [UInt8.lt_iff_toNat_lt] at hf0; simp at hf0; omega
                              have hb0ge : 0xE0 ≤ b0.toNat := by
                                rw [UInt8.lt_iff_toNat_lt] at he0; simp at he0; omega
                              have hcp : c = cp3 b0 b1 b2 := by
                                rw [← hc]
                                exact (cp3_eq b0 b1 b2 hb0ge hb0le hb1'.1 hb1'.2 hb2'.1 hb2'.2).symm
                              have hbnd : bs.drop (base + 3) = t2 := by
                                rw [← List.drop_drop, hdrop]; rfl
                              by_cases hlted : b0 < (0xED : UInt8)
                              · -- three-byte lead below 0xED: skipped byte by byte
                                have hc_nc : IsNoncharacter c = false := by
                                  rw [← hc]
                                  apply isNoncharacter_false_of_lt_fdd0
                                  have hb0 : b0.toNat ≤ 0xEC := by
                                    rw [UInt8.lt_iff_toNat_lt] at hlted; simp at hlted; omega
                                  omega
                                have hc_sur : IsSurrogateCp c = false := by
                                  rw [← hc]
                                  apply isSurrogateCp_false_of_lt_d800
                                  have hb0 : b0.toNat ≤ 0xEC := by
                                    rw [UInt8.lt_iff_toNat_lt] at hlted; simp at hlted; omega
                                  omega
                                have hb1lt : b1 < (0xED : UInt8) := by
                                  rw [UInt8.lt_iff_toNat_lt]; simp; omega
                                have hb2lt : b2 < (0xED : UInt8) := by
                                  rw [UInt8.lt_iff_toNat_lt]; simp; omega
                                have ihres := ih (base + 3) found nc (cpsPre ++ [c])
                                  (by rw [hbnd]; exact hread')
                                  (clean_prefix_sur hns hc_sur) (clean_prefix_nonchar hnc hc_nc)
                                have hscan : scanFrom (b0 :: b1 :: b2 :: t2) base found nc =
                                    scanFrom t2 (base + 3) found nc := by
                                  rw [scanFrom_skip hlted, scanFrom_skip hb1lt, scanFrom_skip hb2lt]
                                refine ⟨?_, ?_⟩
                                · rw [hscan, ← hbnd]
                                  exact ihres.1.trans (clean_nonchar_rhs hc_sur).symm
                                · rw [hscan, ← hbnd]
                                  exact ihres.2.trans (clean_sur_rhs hc_sur).symm
                              · have hgeed : (0xED : UInt8) ≤ b0 := UInt8.not_lt.mp hlted
                                by_cases heq : b0 = (0xED : UInt8)
                                · -- 0xED: the surrogate check
                                  by_cases hs : (0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)
                                  · have hb0ed : b0.toNat = 0xED := by
                                      have := congrArg UInt8.toNat heq
                                      simpa using this
                                    have hs1 : (0xA0 : Nat) ≤ b1.toNat :=
                                      UInt8.le_iff_toNat_le.mp hs.1
                                    have hs2 : b1.toNat ≤ (0xBF : Nat) :=
                                      UInt8.le_iff_toNat_le.mp hs.2
                                    have hc_sur : IsSurrogateCp c = true := by
                                      rw [isSurrogateCp_iff, ← hc]
                                      omega
                                    have hscan : scanFrom (b0 :: b1 :: b2 :: t2) base found nc =
                                        ⟨found, true, nc, base⟩ := by
                                      rw [heq]
                                      exact scanFrom_ed_sur hs.1 hs.2
                                    refine ⟨?_, ?_⟩
                                    · rw [hscan]
                                      rw [surrogate_takeWhile hc_sur]
                                      exact hnc
                                    · rw [hscan]
                                      exact ⟨fun _ => surrogate_has hc_sur, fun _ => rfl⟩
                                  · have hs' : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)) := hs
                                    have hb0ed : b0.toNat = 0xED := by
                                      have := congrArg UInt8.toNat heq
                                      simpa using this
                                    have hltA : ¬ ((0xA0 : UInt8) ≤ b1) := by
                                      intro hle
                                      exact hs' ⟨hle, by
                                        rw [UInt8.le_iff_toNat_le]; simpa using hb1'.2⟩
                                    have hltAn : b1.toNat < 0xA0 := by
                                      rw [UInt8.not_le] at hltA
                                      rw [UInt8.lt_iff_toNat_lt] at hltA
                                      simpa using hltA
                                    have hc_nc : IsNoncharacter c = false := by
                                      rw [← hc]
                                      apply isNoncharacter_false_of_lt_fdd0
                                      omega
                                    have hc_sur : IsSurrogateCp c = false := by
                                      rw [← hc]
                                      apply isSurrogateCp_false_of_lt_d800
                                      omega
                                    have ihres := ih (base + 3) found nc (cpsPre ++ [c])
                                      (by rw [hbnd]; exact hread')
                                      (clean_prefix_sur hns hc_sur) (clean_prefix_nonchar hnc hc_nc)
                                    have hscan : scanFrom (b0 :: b1 :: b2 :: t2) base found nc =
                                        scanFrom t2 (base + 3) found nc := by
                                      rw [heq]
                                      rw [scanFrom_ed_nosur hs']
                                      simp
                                    refine ⟨?_, ?_⟩
                                    · rw [hscan, ← hbnd]
                                      exact ihres.1.trans (clean_nonchar_rhs hc_sur).symm
                                    · rw [hscan, ← hbnd]
                                      exact ihres.2.trans (clean_sur_rhs hc_sur).symm
                                · -- 0xEE..0xEF: the three-byte noncharacter check
                                  have hc_sur : IsSurrogateCp c = false := by
                                    rw [← hc]
                                    apply isSurrogateCp_false_of_ge_e000
                                    have hb0 : 0xEE ≤ b0.toNat := by
                                      rw [UInt8.le_iff_toNat_le] at hgeed; simp at hgeed
                                      have hne : b0.toNat ≠ 0xED := by
                                        intro h; exact heq (by
                                          apply UInt8.toNat_inj.mp; simpa using h)
                                      omega
                                    omega
                                  by_cases hnc_c : IsNoncharacter c = true
                                  · -- new noncharacter
                                    have hnc' : (true : Bool) = true ↔ HasNonchar (cpsPre ++ [c]) :=
                                      ⟨fun _ => nonchar_prefix hnc_c, fun _ => rfl⟩
                                    have hns' : ¬ HasSurrogate (cpsPre ++ [c]) :=
                                      clean_prefix_sur hns (nonchar_not_sur hnc_c)
                                    have ihres := ih (base + 3) true base (cpsPre ++ [c])
                                      (by rw [hbnd]; exact hread') hns' hnc'
                                    have ihres_nc := ih (base + 3) true nc (cpsPre ++ [c])
                                      (by rw [hbnd]; exact hread') hns' hnc'
                                    have hnc_cp : IsNoncharacter (cp3 b0 b1 b2) = true := by
                                      rwa [← hcp]
                                    have hscan : scanFrom (b0 :: b1 :: b2 :: t2) base found nc =
                                        (if found = true then scanFrom t2 (base + 3) true nc
                                         else scanFrom t2 (base + 3) true base) := by
                                      rw [scanFrom_three hgeed heq hf0, if_pos hnc_cp]
                                      cases found <;> simp
                                    have hl : HasNonchar ((cpsPre ++ [c]) ++ cps'.takeWhile NotSurrogate) :=
                                      (hasNonchar_append).mpr (Or.inl (nonchar_prefix hnc_c))
                                    refine ⟨?_, ?_⟩
                                    · by_cases hf : found = true
                                      · rw [hscan, if_pos hf, ← hbnd]
                                        exact ⟨fun _ => (clean_nonchar_rhs hc_sur).mpr hl,
                                          fun _ => ihres_nc.1.mpr hl⟩
                                      · rw [hscan, if_neg hf, ← hbnd]
                                        exact ⟨fun _ => (clean_nonchar_rhs hc_sur).mpr hl,
                                          fun _ => ihres.1.mpr hl⟩
                                    · by_cases hf : found = true
                                      · rw [hscan, if_pos hf, ← hbnd]
                                        exact ihres_nc.2.trans (clean_sur_rhs hc_sur).symm
                                      · rw [hscan, if_neg hf, ← hbnd]
                                        exact ihres.2.trans (clean_sur_rhs hc_sur).symm
                                  · -- clean three-byte head
                                    have hnc_false : IsNoncharacter c = false := by
                                      cases h : IsNoncharacter c with
                                      | false => rfl
                                      | true => exact absurd h hnc_c
                                    have ihres := ih (base + 3) found nc (cpsPre ++ [c])
                                      (by rw [hbnd]; exact hread')
                                      (clean_prefix_sur hns hc_sur)
                                      (clean_prefix_nonchar hnc hnc_false)
                                    have hnc_cp : IsNoncharacter (cp3 b0 b1 b2) = false := by
                                      rwa [← hcp]
                                    have hscan : scanFrom (b0 :: b1 :: b2 :: t2) base found nc =
                                        scanFrom t2 (base + 3) found nc := by
                                      rw [scanFrom_three hgeed heq hf0]
                                      simp [hnc_cp]
                                    refine ⟨?_, ?_⟩
                                    · rw [hscan, ← hbnd]
                                      exact ihres.1.trans (clean_nonchar_rhs hc_sur).symm
                                    · rw [hscan, ← hbnd]
                                      exact ihres.2.trans (clean_sur_rhs hc_sur).symm
                            · exfalso; exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, ht1, ht2])
                          · exfalso; exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, ht1])
                · by_cases hf5 : b0 < (0xF5 : UInt8)
                  · -- four-byte head
                    cases t with
                    | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0, hf5] using hd
                    | cons b1 t1 =>
                        cases t1 with
                        | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0, hf5] using hd
                        | cons b2 t2 =>
                            cases t2 with
                            | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0, hf5] using hd
                            | cons b3 t3 =>
                                by_cases ht1 : IsUtf8Tail b1 = true
                                · by_cases ht2 : IsUtf8Tail b2 = true
                                  · by_cases ht3 : IsUtf8Tail b3 = true
                                    · have hd1 : decodeHead (b0 :: b1 :: b2 :: b3 :: t3) =
                                          some ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                                            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80), t3) := by
                                        simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1, ht2, ht3]
                                      rw [hd1] at hd
                                      simp only [Option.some.injEq, Prod.mk.injEq] at hd
                                      obtain ⟨hc, hrest⟩ := hd
                                      rw [← hrest] at hread'
                                      have hb1' := isUtf8Tail_iff b1 |>.mp ht1
                                      have hb2' := isUtf8Tail_iff b2 |>.mp ht2
                                      have hb3' := isUtf8Tail_iff b3 |>.mp ht3
                                      have hb0le : b0.toNat ≤ 0xF4 := by
                                        rw [UInt8.lt_iff_toNat_lt] at hf5; simp at hf5; omega
                                      have hb0ge : 0xF0 ≤ b0.toNat := by
                                        rw [UInt8.lt_iff_toNat_lt] at hf0; simp at hf0; omega
                                      have hcp : c = cp4 b0 b1 b2 b3 := by
                                        rw [← hc]
                                        exact (cp4_eq b0 b1 b2 b3 hb0ge hb0le hb1'.1 hb1'.2
                                          hb2'.1 hb2'.2 hb3'.1 hb3'.2).symm
                                      have hge4 : (0xED : UInt8) ≤ b0 :=
                                        UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xF0)
                                          (UInt8.not_lt.mp hf0)
                                      have hne4 : b0 ≠ (0xED : UInt8) := by
                                        intro h
                                        rw [h] at hf0
                                        exact absurd (by decide : (0xED : UInt8) < 0xF0) hf0
                                      have hbnd : bs.drop (base + 4) = t3 := by
                                        rw [← List.drop_drop, hdrop]; rfl
                                      by_cases hsur : IsSurrogateCp c = true
                                      · have hsur_cp : IsSurrogateCp (cp4 b0 b1 b2 b3) = true := by
                                          rwa [← hcp]
                                        have hscan : scanFrom (b0 :: b1 :: b2 :: b3 :: t3) base found nc =
                                            ⟨found, true, nc, base⟩ := by
                                          rw [scanFrom_four hge4 hne4 hf0 hf5]
                                          simp only [hsur_cp]
                                          simp
                                        refine ⟨?_, ?_⟩
                                        · rw [hscan]
                                          rw [surrogate_takeWhile hsur]
                                          exact hnc
                                        · rw [hscan]
                                          exact ⟨fun _ => surrogate_has hsur, fun _ => rfl⟩
                                      · have hsur_false : IsSurrogateCp c = false := by
                                          cases h : IsSurrogateCp c with
                                          | false => rfl
                                          | true => exact absurd h hsur
                                        have hsur_cp_false : IsSurrogateCp (cp4 b0 b1 b2 b3) = false := by
                                          rwa [← hcp]
                                        by_cases hnc_c : IsNoncharacter c = true
                                        · have hnc_cp : IsNoncharacter (cp4 b0 b1 b2 b3) = true := by
                                            rwa [← hcp]
                                          have hnc' : (true : Bool) = true ↔ HasNonchar (cpsPre ++ [c]) :=
                                            ⟨fun _ => nonchar_prefix hnc_c, fun _ => rfl⟩
                                          have hns' : ¬ HasSurrogate (cpsPre ++ [c]) :=
                                            clean_prefix_sur hns (nonchar_not_sur hnc_c)
                                          have ihres := ih (base + 4) true base (cpsPre ++ [c])
                                            (by rw [hbnd]; exact hread') hns' hnc'
                                          have ihres_nc := ih (base + 4) true nc (cpsPre ++ [c])
                                            (by rw [hbnd]; exact hread') hns' hnc'
                                          have hscan : scanFrom (b0 :: b1 :: b2 :: b3 :: t3) base found nc =
                                              (if found = true then scanFrom t3 (base + 4) true nc
                                               else scanFrom t3 (base + 4) true base) := by
                                            rw [scanFrom_four hge4 hne4 hf0 hf5]
                                            simp only [hsur_cp_false, hnc_cp]
                                            cases found <;> simp
                                          have hl : HasNonchar ((cpsPre ++ [c]) ++ cps'.takeWhile NotSurrogate) :=
                                            (hasNonchar_append).mpr (Or.inl (nonchar_prefix hnc_c))
                                          refine ⟨?_, ?_⟩
                                          · by_cases hf : found = true
                                            · rw [hscan, if_pos hf, ← hbnd]
                                              exact ⟨fun _ => (clean_nonchar_rhs hsur_false).mpr hl,
                                                fun _ => ihres_nc.1.mpr hl⟩
                                            · rw [hscan, if_neg hf, ← hbnd]
                                              exact ⟨fun _ => (clean_nonchar_rhs hsur_false).mpr hl,
                                                fun _ => ihres.1.mpr hl⟩
                                          · by_cases hf : found = true
                                            · rw [hscan, if_pos hf, ← hbnd]
                                              exact ihres_nc.2.trans (clean_sur_rhs hsur_false).symm
                                            · rw [hscan, if_neg hf, ← hbnd]
                                              exact ihres.2.trans (clean_sur_rhs hsur_false).symm
                                        · have hnc_false : IsNoncharacter c = false := by
                                            cases h : IsNoncharacter c with
                                            | false => rfl
                                            | true => exact absurd h hnc_c
                                          have hnc_cp_false : IsNoncharacter (cp4 b0 b1 b2 b3) = false := by
                                            rwa [← hcp]
                                          have ihres := ih (base + 4) found nc (cpsPre ++ [c])
                                            (by rw [hbnd]; exact hread')
                                            (clean_prefix_sur hns hsur_false)
                                            (clean_prefix_nonchar hnc hnc_false)
                                          have hscan : scanFrom (b0 :: b1 :: b2 :: b3 :: t3) base found nc =
                                              scanFrom t3 (base + 4) found nc := by
                                            rw [scanFrom_four hge4 hne4 hf0 hf5]
                                            simp only [hsur_cp_false, hnc_cp_false]
                                            simp
                                          refine ⟨?_, ?_⟩
                                          · rw [hscan, ← hbnd]
                                            exact ihres.1.trans (clean_nonchar_rhs hsur_false).symm
                                          · rw [hscan, ← hbnd]
                                            exact ihres.2.trans (clean_sur_rhs hsur_false).symm
                                    · exfalso; exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1, ht2, ht3])
                                  · exfalso; exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1, ht2])
                                · exfalso; exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1])
                  · -- 0xF5..0xFF is not a lead under a reading
                    rw [show decodeHead (b0 :: t) = none from by simp [decodeHead, h80, hc2, he0, hf0, hf5]] at hd
                    simp at hd


/-- **The refinement: noncharacters.**  For every body the reading reads, the
scan reports a noncharacter exactly when the reading holds one before its first
surrogate. -/
theorem twBodyScan_nonchar_iff {bs : List UInt8} {cps : List Nat}
    (h : escapeCodePoints bs = some cps) :
    (twBodyScan bs).nonchar = true ↔ HasNonchar (cps.takeWhile NotSurrogate) := by
  have hspec := scanFrom_spec bs 0 false 0 [] cps h
    (by simp [HasSurrogate]) (by simp [HasNonchar])
  simpa [twBodyScan] using hspec.1

/-- **The refinement: surrogates.**  For every body the reading reads, the scan
reports a surrogate exactly when the reading holds one. -/
theorem twBodyScan_surrogate_iff {bs : List UInt8} {cps : List Nat}
    (h : escapeCodePoints bs = some cps) :
    (twBodyScan bs).surrogate = true ↔ HasSurrogate cps := by
  have hspec := scanFrom_spec bs 0 false 0 [] cps h
    (by simp [HasSurrogate]) (by simp [HasNonchar])
  simpa [twBodyScan] using hspec.2

/-! ### The counterexample bodies' readings

The two bodies read as the code points the counterexamples named. -/

#guard escapeCodePoints [0xEE, 0x8F, 0xBF, 0x7E] = some [0xE3FF, 0x7E]
#guard escapeCodePoints [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE] = some [0xE000, 0xFFFE]
#guard IsNoncharacter 0xE3FF = false
#guard IsNoncharacter 0xFFFE = true
#guard IsSurrogateCp 0xE3FF = false
#guard IsSurrogateCp 0xFFFE = false

-- The four-byte surrogate check is reachable in the reading: `decodeHead`
-- admits overlong forms, so `F0 8D A0 80` reads as U+D800.
#guard escapeCodePoints [0xF0, 0x8D, 0xA0, 0x80] = some [0xD800]
#guard (twBodyScan [0xF0, 0x8D, 0xA0, 0x80]).surrogate = true
#guard (twBodyScan [0xF0, 0x8D, 0xA0, 0x80]).sur = 0

-- An overlong four-byte noncharacter, U+FDD0, is the same branch's other check.
#guard escapeCodePoints [0xF0, 0x8F, 0xB7, 0x90] = some [0xFDD0]
#guard (twBodyScan [0xF0, 0x8F, 0xB7, 0x90]).nonchar = true
#guard (twBodyScan [0xF0, 0x8F, 0xB7, 0x90]).nc = 0

-- The surrogate shape, at the body's first byte.
#guard (twBodyScan [0xED, 0xA0, 0x80]).surrogate = true
#guard (twBodyScan [0xED, 0xA0, 0x80]).sur = 0
#guard (twBodyScan [0xED, 0xA0, 0x80]).nonchar = false

-- A surrogate before a noncharacter: the scan stops at the surrogate, so the
-- later noncharacter is not reported (the walk refuses the surrogate first).
#guard (twBodyScan [0xED, 0xA0, 0x80, 0xEF, 0xBF, 0xBE]).surrogate = true
#guard (twBodyScan [0xED, 0xA0, 0x80, 0xEF, 0xBF, 0xBE]).nonchar = false

end LeanLLVM.Refinement


/-- info: 'LeanLLVM.Refinement.twBodyScan_nonchar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.twBodyScan_nonchar_iff

/-- info: 'LeanLLVM.Refinement.twBodyScan_surrogate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.twBodyScan_surrogate_iff
