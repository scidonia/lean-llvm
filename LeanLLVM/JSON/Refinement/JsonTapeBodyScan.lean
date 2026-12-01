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
import LeanLLVM.Refinement.BitLanes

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


/-! ### The compiled scan

`kernel/json/tape_bodyscan.h`'s `tw_body_scan` is the object the transcription
above is a model of.  This section states the loop the C runs, at the
instruction boundary the tree already uses for its other kernels, and proves it
returns the transcription's answer.  The two iff theorems above then speak about
the kernel rather than about a model of it, and `kBodyScan_nonchar_iff` /
`kBodyScan_surrogate_iff` state them directly on the kernel's return.

**The finder's instructions.**  A 32-byte block is reduced by
`_mm256_min_epu8(v, 0xED)`, `_mm256_cmpeq_epi8` with `0xED`, and
`_mm256_movemask_epi8`; the first set bit is `llvm.cttz.i32`.  `BitLanes` reads
the first and last as `umin` and `cttz`, and `umin_ed_eq_iff` proves `umin` with
the constant is the byte test `0xED ≤ b`.  `candWord` is the movemask as
`BitLanes.ofLanes` packs a lane function, and `candWord_getLsbD` /
`tailWord_getLsbD` are its lane readings; `cttz_getLsbD` and
`cttz_getLsbD_of_lt` are the count's meaning.  That is the **named instruction
semantics** the finder's equality rests on: the emission's spellings are read
as these lane words, the reading `BitLanes`' header records for intrinsic
calls, and no axiom is introduced here for them.

**The finder.**  `findGeF` is the two loops — full blocks, then the tail arm
selected by `tail`, which is `TW_BODY_VECTOR_TAIL` — as one fuel recursion.
`findGeF_spec` is its equality to the sequential scan: the cursor bracket, no
byte at or above `0xED` before the answer, and the answer's own byte.  The
phases are named on their own: `block_no_candidate`, `block_candidate_ge`,
`block_before_candidate`, `tail_no_candidate`, `tail_candidate_ge`,
`tail_before_candidate`, with `tail_cttz_lt` bounding the tail's count.

**The loop.**  `kScanFrom` is `tw_body_scan`'s outer loop: cursor, the
noncharacter accumulator, its first lead, and the surrogate out-value, with the
fuel the loop needs.  `kScanFrom_reported` is the state-for-state equality with
`scanFrom`, using `scanFrom_skip_to` for the finder's skips and one
`scanFrom_candidate_*` lemma per branch.  `kBodyScan_reported` is the statement
at the body, and the policy corollaries follow from it.

**What the equalities are over.**  `KernelScan` is the kernel's
`(bits, *nc, *sur)` and `KernelScan.reported` reads `*nc`/`*sur` only under
their bits.  The raw struct equality is **false**: with no surrogate the kernel
leaves `(size_t)-1` in `*sur` and the transcription writes `0`, witnessed by
`kBodyScan_sur_sentinel_witness` and `kBodyScan_raw_ne`.  The C's noncharacter
spelling `(cp & 0xFFFE) == 0xFFFE` and the transcription's `% 0x10000` form are
the same test (`and_fffe_iff`, `nonchar_test_c_iff`), and the surrogate spelling
is the transcription's own (`surrogate_test_c_eq`).  The C's short-circuit `&&`
chains are the model's `∧`: every comparison there is total and free of effects.

**The premises that stay premises.**  The vector tail loads 32 bytes at `i < n`
and masks the lanes at and past `n`; the 31 bytes it reads past the body are
defined only because the caller guarantees them (`tape_bodyscan.h`: the padded
window for a source span, the arena's slack for a decoded one).  The model
evaluates `candWord` over all 32 lanes, the bytes past `n` included, and masks
those lanes afterwards; `bodyAt` makes the read total and the masked lanes
cannot affect the answer, so no readability hypothesis is restated — only the
load's definedness is the caller's guarantee.  `cttz` is applied only to a
nonzero mask (`cttz_lt`, `tail_cttz_lt`), which keeps LLVM's zero-word poison out
of the claim.
-/

/-- The `TW_BODY_NONCHARACTER` bit. -/
def twBodyNoncharacter : Nat := 1

/-- The `TW_BODY_SURROGATE` bit. -/
def twBodySurrogate : Nat := 2

/-- What the kernel leaves in `*sur` when no surrogate was found:
`(size_t)-1` on the 64-bit target. -/
def twBodySurSentinel : Nat := 2 ^ 64 - 1

/-- The `TW_BODY_*` word a return writes: bit 0 for the noncharacter
accumulator, bit 1 on the early surrogate return.  The C's `found` variable
holds bit 0 alone until the return expression ORs in the surrogate bit. -/
def twBodyBits (nonchar sur : Bool) : Nat :=
  (if nonchar then 1 else 0) + (if sur then 2 else 0)

/-- The kernel's three out-values, as `tw_body_scan` writes them. -/
structure KernelScan where
  /-- The returned `TW_BODY_*` word. -/
  bits : Nat
  /-- `*nc`: the byte index of the first noncharacter's lead byte. -/
  nc : Nat
  /-- `*sur`: the byte index of the first surrogate's lead byte, or the sentinel. -/
  sur : Nat
deriving DecidableEq, Repr

/-- The transcription's reading of a kernel return: the two bits, and the
offsets where they say an offset is meaningful. -/
def KernelScan.reported (k : KernelScan) : BodyScan :=
  ⟨k.bits &&& twBodyNoncharacter = twBodyNoncharacter,
   k.bits &&& twBodySurrogate = twBodySurrogate,
   k.nc,
   if k.bits &&& twBodySurrogate = twBodySurrogate then k.sur else 0⟩

/-- The candidate finder's block word: three vector instructions read lane by
lane.  `_mm256_min_epu8(v, 0xED)` is `umin` of the block's bytes with the
constant, `_mm256_cmpeq_epi8` with `0xED` is the lane test `0xED ≤ byte`, and
`_mm256_movemask_epi8` is the packing `ofLanes`. -/
def candWord (p : Nat → UInt8) (i : Nat) : BitVec 32 :=
  BitLanes.ofLanes (fun k => decide ((0xED : UInt8) ≤ p (i + k.val)))

/-- The finder's block word, lane by lane. -/
theorem candWord_getLsbD (p : Nat → UInt8) (i k : Nat) (hk : k < 32) :
    (candWord p i).getLsbD k = decide ((0xED : UInt8) ≤ p (i + k)) :=
  BitLanes.ofLanes_getLsbD _ hk

/-- The first instruction of the finder, lane for lane: `umin` of a byte with
`0xED` is `0xED` exactly for the bytes at or above it, so `_mm256_min_epu8` with
the constant followed by `_mm256_cmpeq_epi8` is the byte test `0xED ≤ b`. -/
theorem umin_ed_eq_iff (b : BitVec 8) :
    BitLanes.umin b (0xED#8) = 0xED#8 ↔ 0xED ≤ b.toNat := by
  have h237 : (0xED#8 : BitVec 8).toNat = 0xED := by decide
  unfold BitLanes.umin
  by_cases h : b.toNat ≤ (0xED#8).toNat
  · rw [ite_eq_left h]
    rw [BitVec.toNat_eq, h237]
    omega
  · rw [h237] at h ⊢
    rw [ite_eq_right h]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- A zero block word says every byte of the block is below the candidate
threshold. -/
theorem candWord_eq_zero_iff (p : Nat → UInt8) (i : Nat) :
    candWord p i = 0 ↔ ∀ k, k < 32 → p (i + k) < (0xED : UInt8) := by
  constructor
  · intro h k hk
    have hl := candWord_getLsbD p i k hk
    rw [h] at hl
    have hz : (0 : BitVec 32).getLsbD k = false := BitVec.getLsbD_zero
    rw [hz] at hl
    have : ¬ ((0xED : UInt8) ≤ p (i + k)) := by
      intro hge
      rw [decide_eq_true hge] at hl
      exact Bool.false_ne_true hl
    exact UInt8.not_le.mp this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [candWord_getLsbD p i k hk]
    have hz : (0 : BitVec 32).getLsbD k = false := BitVec.getLsbD_zero
    rw [hz, decide_eq_false_iff_not]
    exact UInt8.not_le.mpr (h k hk)


/-- The zero word's lanes are clear, at the numeral shape `rw` sees. -/
theorem zero_getLsbD (w i : Nat) : (0 : BitVec w).getLsbD i = false := BitVec.getLsbD_zero

/-! ### The least set lane

`BitLanes.cttz` is the `cttz.i32` the emitted finder applies to the mask.  The
facts the finder needs: a nonzero word's least set lane is set, every lower lane
is clear, and it lies inside the word. -/

theorem setLanes_ne_nil_of_ne_zero {w : Nat} {x : BitVec w} (h : x ≠ 0) :
    BitLanes.setLanes x ≠ [] := by
  intro hnil
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hnot : ¬ i ∈ BitLanes.setLanes x := by
    rw [hnil]
    exact List.not_mem_nil
  rw [BitLanes.mem_setLanes] at hnot
  have hb : x.getLsbD i = false := by
    cases hh : x.getLsbD i with
    | false => rfl
    | true => exact absurd ⟨hi, hh⟩ hnot
  rw [hb, zero_getLsbD]

theorem cttz_eq_of_ne_zero {w : Nat} {x : BitVec w} (h : x ≠ 0) :
    ∃ a as, BitLanes.setLanes x = a :: as ∧ BitLanes.cttz x = a := by
  have hne := setLanes_ne_nil_of_ne_zero h
  cases hs : BitLanes.setLanes x with
  | nil => exact absurd hs hne
  | cons a as =>
      refine ⟨a, as, rfl, ?_⟩
      rw [BitLanes.cttz_eq_head, hs]
      rfl

/-- The finder's `cttz` lands inside the mask. -/
theorem cttz_lt {w : Nat} {x : BitVec w} (h : x ≠ 0) : BitLanes.cttz x < w := by
  obtain ⟨a, as, hs, hc⟩ := cttz_eq_of_ne_zero h
  rw [hc]
  have hm : a ∈ BitLanes.setLanes x := by
    rw [hs]
    exact List.mem_cons_self
  exact (BitLanes.mem_setLanes.mp hm).1

/-- The least set lane is set. -/
theorem cttz_getLsbD {w : Nat} {x : BitVec w} (h : x ≠ 0) :
    x.getLsbD (BitLanes.cttz x) = true := by
  obtain ⟨a, as, hs, hc⟩ := cttz_eq_of_ne_zero h
  rw [hc]
  have hm : a ∈ BitLanes.setLanes x := by
    rw [hs]
    exact List.mem_cons_self
  exact (BitLanes.mem_setLanes.mp hm).2

/-- Every lane below the least set lane is clear. -/
theorem cttz_getLsbD_of_lt {w : Nat} {x : BitVec w} {k : Nat}
    (hk : k < BitLanes.cttz x) : x.getLsbD k = false := by
  by_cases h : x = 0
  · subst h
    exact zero_getLsbD w k
  · obtain ⟨a, as, hs, hc⟩ := cttz_eq_of_ne_zero h
    rw [hc] at hk
    have hm : a ∈ BitLanes.setLanes x := by
      rw [hs]
      exact List.mem_cons_self
    have ha : a < w := (BitLanes.mem_setLanes.mp hm).1
    cases hh : x.getLsbD k with
    | false => rfl
    | true =>
        have hkmem : k ∈ BitLanes.setLanes x :=
          BitLanes.mem_setLanes.mpr ⟨by omega, hh⟩
        rw [hs] at hkmem
        rcases List.mem_cons.mp hkmem with rfl | hmem
        · omega
        · have hpw := (BitLanes.setLanes_pairwise x)
          rw [hs] at hpw
          have := (List.pairwise_cons.mp hpw).1 k hmem
          omega

/-! ### The tail's masked word -/

/-- The partial block's masked word, lane by lane: the block word under the
`(1 << rem) - 1` mask, which is `BitLanes.lowLanes`. -/
theorem tailWord_getLsbD (p : Nat → UInt8) (i n k : Nat) (hk : k < 32) :
    (candWord p i &&& BitLanes.lowLanes 32 (n - i)).getLsbD k =
      (decide ((0xED : UInt8) ≤ p (i + k)) && decide (k < n - i)) := by
  rw [BitVec.getLsbD_and, candWord_getLsbD p i k hk, BitLanes.lowLanes_getLsbD hk]

/-! ### The C's two policy tests

The kernel spells the noncharacter test `(cp >= 0xFDD0 && cp <= 0xFDEF) ||
(cp & 0xFFFE) == 0xFFFE`, with the masked word in place of the transcription's
`cp % 0x10000` disjuncts.  These two lemmas are that spelling read as the
predicate the model uses; the surrogate test is the transcription's own literal
already. -/

/-- Masking with `0xFFFE` sets exactly the low sixteen bits but the lowest, so
the C's test is membership in `0xFFFE`/`0xFFFF` below `0x10000`. -/
theorem and_fffe_iff (n : Nat) :
    n &&& 0xFFFE = 0xFFFE ↔ n % 0x10000 = 0xFFFE ∨ n % 0x10000 = 0xFFFF := by
  have hsplit : n &&& 0xFFFE = (n &&& 0xFFFF) &&& 0xFFFE := by
    have h1 : (0xFFFF : Nat) &&& 0xFFFE = 0xFFFE := by decide
    calc n &&& 0xFFFE = n &&& (0xFFFF &&& 0xFFFE) := by rw [h1]
      _ = (n &&& 0xFFFF) &&& 0xFFFE := by rw [Nat.and_assoc]
  have hmod : n &&& 0xFFFF = n % 0x10000 := by
    simpa using (Nat.and_two_pow_sub_one_eq_mod n 16)
  rw [hsplit, hmod]
  constructor
  · intro h
    have hle : 0xFFFE ≤ n % 0x10000 := by
      rw [← h]
      exact Nat.and_le_left
    have hlt : n % 0x10000 < 0x10000 := Nat.mod_lt _ (by decide)
    omega
  · intro h
    rcases h with h | h <;> rw [h] <;> decide

/-- The C's noncharacter condition is `IsNoncharacter`, pointwise. -/
theorem nonchar_test_c_iff (cp : Nat) :
    ((0xFDD0 ≤ cp ∧ cp ≤ 0xFDEF) ∨ cp &&& 0xFFFE = 0xFFFE) ↔
      IsNoncharacter cp = true := by
  unfold IsNoncharacter
  rw [and_fffe_iff]
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq, or_assoc]

/-- The C's surrogate condition is `IsSurrogateCp`, pointwise. -/
theorem surrogate_test_c_eq (cp : Nat) :
    (decide (0xD800 ≤ cp) && decide (cp ≤ 0xDFFF)) = IsSurrogateCp cp := rfl

/-! ### The finder

The emitted finder is two loops: the full-block loop, then one tail arm.  This
model runs them as one fuel recursion, exactly the C: a block with no candidate
advances 32, a block with one stops at `cttz` of the mask, and the tail is the
scalar skip below `0xED` or the masked partial block. -/

def findGeF (p : Nat → UInt8) (tail : Bool) : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | f + 1, i, n =>
      if i + 32 ≤ n then
        (if candWord p i = 0 then findGeF p tail f (i + 32) n
         else i + BitLanes.cttz (candWord p i))
      else if i < n then
        (if tail = true then
           (let m := candWord p i &&& BitLanes.lowLanes 32 (n - i)
            if m = 0 then n else i + BitLanes.cttz m)
         else if (0xED : UInt8) ≤ p i then i else findGeF p tail f (i + 1) n)
      else n

/-! ### The phases, as their own statements

Each of these is one construct of the emitted finder, and together they are the
finder's equality to the sequential scan: the block is 32 contiguous byte
tests, and the tail is the same predicate under a length mask. -/

/-- A block with no candidate holds no candidate anywhere in it. -/
theorem block_no_candidate (p : Nat → UInt8) (i : Nat)
    (h : candWord p i = 0) :
    ∀ k, i ≤ k → k < i + 32 → p k < (0xED : UInt8) := by
  intro k h1 h2
  have := (candWord_eq_zero_iff p i).mp h (k - i) (by omega)
  rwa [show i + (k - i) = k from by omega] at this

/-- A block's candidate is at the threshold. -/
theorem block_candidate_ge (p : Nat → UInt8) (i : Nat)
    (h : candWord p i ≠ 0) :
    (0xED : UInt8) ≤ p (i + BitLanes.cttz (candWord p i)) := by
  have hl := cttz_getLsbD h
  rw [candWord_getLsbD p i _ (cttz_lt h)] at hl
  exact of_decide_eq_true hl

/-- A block's candidate is the first byte of the block at the threshold. -/
theorem block_before_candidate (p : Nat → UInt8) (i : Nat)
    (h : candWord p i ≠ 0) :
    ∀ k, k < BitLanes.cttz (candWord p i) → p (i + k) < (0xED : UInt8) := by
  intro k hk
  have hl := cttz_getLsbD_of_lt (x := candWord p i) hk
  rw [candWord_getLsbD p i k (by have := cttz_lt h; omega)] at hl
  rw [decide_eq_false_iff_not] at hl
  exact UInt8.not_le.mp hl

/-- A nonzero partial block's candidate lies inside the remaining bytes. -/
theorem tail_cttz_lt (p : Nat → UInt8) (i n : Nat)
    (h : candWord p i &&& BitLanes.lowLanes 32 (n - i) ≠ 0) :
    BitLanes.cttz (candWord p i &&& BitLanes.lowLanes 32 (n - i)) < n - i := by
  have hl := cttz_getLsbD h
  rw [tailWord_getLsbD p i n _ (cttz_lt h)] at hl
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hl).2

/-- A zero partial block holds no candidate in the remaining bytes. -/
theorem tail_no_candidate (p : Nat → UInt8) (i n : Nat)
    (hn : n ≤ i + 32)
    (h : candWord p i &&& BitLanes.lowLanes 32 (n - i) = 0) :
    ∀ k, i ≤ k → k < n → p k < (0xED : UInt8) := by
  intro k h1 h2
  have hki : k - i < 32 := by omega
  have hl := tailWord_getLsbD p i n (k - i) hki
  rw [h] at hl
  have hz : (decide ((0xED : UInt8) ≤ p (i + (k - i))) &&
      decide (k - i < n - i)) = false := by
    rw [← hl]
    exact zero_getLsbD 32 (k - i)
  rw [Bool.and_eq_false_iff] at hz
  rcases hz with hc | hr
  · rw [decide_eq_false_iff_not] at hc
    rw [show i + (k - i) = k from by omega] at hc
    exact UInt8.not_le.mp hc
  · rw [decide_eq_false_iff_not] at hr
    omega

/-- A partial block's candidate is at the threshold. -/
theorem tail_candidate_ge (p : Nat → UInt8) (i n : Nat)
    (h : candWord p i &&& BitLanes.lowLanes 32 (n - i) ≠ 0) :
    (0xED : UInt8) ≤ p (i + BitLanes.cttz (candWord p i &&& BitLanes.lowLanes 32 (n - i))) := by
  have hl := cttz_getLsbD h
  rw [tailWord_getLsbD p i n _ (cttz_lt h)] at hl
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hl).1

/-- A partial block's candidate is the first remaining byte at the threshold. -/
theorem tail_before_candidate (p : Nat → UInt8) (i n : Nat)
    (h : candWord p i &&& BitLanes.lowLanes 32 (n - i) ≠ 0) :
    ∀ k, k < BitLanes.cttz (candWord p i &&& BitLanes.lowLanes 32 (n - i)) →
      p (i + k) < (0xED : UInt8) := by
  intro k hk
  have hlt32 : k < 32 := by have := cttz_lt h; omega
  have hclear := cttz_getLsbD_of_lt (x := candWord p i &&& BitLanes.lowLanes 32 (n - i)) hk
  rw [tailWord_getLsbD p i n k hlt32] at hclear
  rw [Bool.and_eq_false_iff] at hclear
  rcases hclear with hc | hr
  · rw [decide_eq_false_iff_not] at hc
    exact UInt8.not_le.mp hc
  · exfalso
    rw [decide_eq_false_iff_not] at hr
    have := tail_cttz_lt p i n h
    omega

/-! ### One strict advance, one unit of remaining bytes

A loop over a byte string whose cursor advances strictly at every step needs no
more iterations than the bytes that remain.  Both the finder's block step and the
scan's `j + 1` / `j + 3` / `j + 4` advances are this one inequality. -/

/-- A strict advance past the cursor consumes one unit of the remaining-bytes
fuel. -/
theorem fuel_strict_advance {n i next f : Nat}
    (hi : i < n) (hnext : i < next) (hf : n - i ≤ f + 1) :
    n - next ≤ f := by
  omega

/-- The finder returns the first index at or above `0xED`, and `n` when there is
none.  Its four clauses are the sequential scan's: the cursor bracket, no
candidate before the answer, and the answer's own byte. -/
theorem findGeF_spec (p : Nat → UInt8) (tail : Bool) :
    ∀ f i n, i ≤ n → n - i ≤ f →
      i ≤ findGeF p tail f i n ∧ findGeF p tail f i n ≤ n ∧
      (∀ k, i ≤ k → k < findGeF p tail f i n → p k < (0xED : UInt8)) ∧
      (findGeF p tail f i n < n → (0xED : UInt8) ≤ p (findGeF p tail f i n)) := by
  intro f
  induction f with
  | zero =>
      intro i n hi hf
      have hie : i = n := by omega
      subst hie
      simp only [findGeF]
      exact ⟨(by omega), (by omega), (by intro k h1 h2; omega), (by intro h; omega)⟩
  | succ f ih =>
      intro i n hi hf
      by_cases hblk : i + 32 ≤ n
      · by_cases hz : candWord p i = 0
        · have hnext : n - (i + 32) ≤ f := fuel_strict_advance (by omega) (by omega) hf
          obtain ⟨h1, h2, h3, h4⟩ := ih (i + 32) n (by omega) hnext
          have hstep : findGeF p tail (f + 1) i n = findGeF p tail f (i + 32) n := by
            simp only [findGeF]
            rw [ite_eq_left hblk, ite_eq_left hz]
          rw [hstep]
          refine ⟨by omega, h2, ?_, ?_⟩
          · intro k hk1 hk2
            by_cases hkc : k < i + 32
            · exact block_no_candidate p i hz k hk1 hkc
            · exact h3 k (by omega) hk2
          · intro hlt
            exact h4 hlt
        · have hne : candWord p i ≠ 0 := hz
          have hstep : findGeF p tail (f + 1) i n = i + BitLanes.cttz (candWord p i) := by
            simp only [findGeF]
            rw [ite_eq_left hblk, ite_eq_right hz]
          rw [hstep]
          refine ⟨by omega, by have := cttz_lt hne; omega, ?_, ?_⟩
          · intro k hk1 hk2
            have := block_before_candidate p i hne (k - i) (by omega)
            rwa [show i + (k - i) = k from by omega] at this
          · intro hlt
            exact block_candidate_ge p i hne
      · by_cases hin : i < n
        · by_cases ht : tail = true
          · have hrem : n - i < 32 := by omega
            by_cases hm : candWord p i &&& BitLanes.lowLanes 32 (n - i) = 0
            · have hstep : findGeF p tail (f + 1) i n = n := by
                simp only [findGeF]
                rw [ite_eq_right hblk, ite_eq_left hin, ite_eq_left ht, ite_eq_left hm]
              rw [hstep]
              refine ⟨by omega, (by omega), ?_, ?_⟩
              · intro k hk1 hk2
                exact tail_no_candidate p i n (by omega) hm k hk1 hk2
              · intro h
                omega
            · have hne : candWord p i &&& BitLanes.lowLanes 32 (n - i) ≠ 0 := hm
              have hstep : findGeF p tail (f + 1) i n =
                  i + BitLanes.cttz (candWord p i &&& BitLanes.lowLanes 32 (n - i)) := by
                simp only [findGeF]
                rw [ite_eq_right hblk, ite_eq_left hin, ite_eq_left ht, ite_eq_right hm]
              rw [hstep]
              have hlt := cttz_lt hne
              have hge := tail_candidate_ge p i n hne
              have hlen : BitLanes.cttz (candWord p i &&& BitLanes.lowLanes 32 (n - i)) < n - i :=
                tail_cttz_lt p i n hne
              refine ⟨by omega, by omega, ?_, ?_⟩
              · intro k hk1 hk2
                have := tail_before_candidate p i n hne (k - i) (by omega)
                rwa [show i + (k - i) = k from by omega] at this
              · intro hltn
                exact hge
          · by_cases hc : (0xED : UInt8) ≤ p i
            · have hstep : findGeF p tail (f + 1) i n = i := by
                simp only [findGeF]
                rw [ite_eq_right hblk, ite_eq_left hin, ite_eq_right ht, ite_eq_left hc]
              rw [hstep]
              refine ⟨(by omega), by omega, ?_, ?_⟩
              · intro k hk1 hk2
                omega
              · intro h
                exact hc
            · have hstep : findGeF p tail (f + 1) i n = findGeF p tail f (i + 1) n := by
                simp only [findGeF]
                rw [ite_eq_right hblk, ite_eq_left hin, ite_eq_right ht, ite_eq_right hc]
              have hnext : n - (i + 1) ≤ f := fuel_strict_advance hin (by omega) hf
              obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) n (by omega) hnext
              rw [hstep]
              refine ⟨by omega, h2, ?_, ?_⟩
              · intro k hk1 hk2
                by_cases hki : k = i
                · subst hki
                  exact UInt8.not_le.mp hc
                · exact h3 k (by omega) hk2
              · intro h
                exact h4 h
        · have hie : i = n := by omega
          have hstep : findGeF p tail (f + 1) i n = n := by
            simp only [findGeF]
            rw [ite_eq_right hblk, ite_eq_right hin]
          rw [hstep]
          exact ⟨by omega, by omega, (by intro k h1 h2; omega), (by intro h; omega)⟩


/-! ### The body's byte as a function -/

/-- The byte the kernel reads at `i`: the C's `p[i]` on a body of `n` bytes is
this at every `i < n`, and the fallback is never read. -/
def bodyAt (bs : List UInt8) (i : Nat) : UInt8 := bs.getD i 0

theorem bodyAt_eq_getElem {bs : List UInt8} {i : Nat} (h : i < bs.length) :
    bodyAt bs i = bs[i] := by
  unfold bodyAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- The transcription's terminal answer. -/
theorem scanFrom_nil (base : Nat) (found : Bool) (nc : Nat) :
    scanFrom [] base found nc = ⟨found, false, nc, 0⟩ := by
  conv => lhs; rw [scanFrom.eq_def]

/-- Skipping bytes below `0xED` moves the transcription to `i + d` without
changing anything else — the skip the finder performs in one step. -/
theorem scanFrom_skip_to (bs : List UInt8) :
    ∀ (d i : Nat) (found : Bool) (nc : Nat),
      (∀ k, i ≤ k → k < i + d → bodyAt bs k < (0xED : UInt8)) →
      scanFrom (bs.drop i) i found nc = scanFrom (bs.drop (i + d)) (i + d) found nc := by
  intro d
  induction d with
  | zero => intro i found nc h; simp
  | succ d ih =>
      intro i found nc h
      by_cases hlen : i < bs.length
      · rw [List.drop_eq_getElem_cons hlen]
        have hb : bs[i] < (0xED : UInt8) := by
          have hh := h i (by omega) (by omega)
          rwa [bodyAt_eq_getElem hlen] at hh
        rw [scanFrom_skip hb]
        have hrec := ih (i + 1) found nc (fun k hk1 hk2 => h k (by omega) (by omega))
        rwa [show i + 1 + d = i + (d + 1) from by omega] at hrec
      · have hd1 : bs.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hd2 : bs.drop (i + (d + 1)) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hd1, hd2, scanFrom_nil, scanFrom_nil]

/-- A three-byte lead whose continuation is short: the transcription advances
three bytes into an empty tail. -/
theorem scanFrom_three_short (b : UInt8) (t : List UInt8) (base : Nat)
    (found : Bool) (nc : Nat)
    (hge : (0xED : UInt8) ≤ b) (hne : b ≠ 0xED) (hlt : b < 0xF0)
    (hlen : t.length ≤ 1) :
    scanFrom (b :: t) base found nc = scanFrom [] (base + 3) found nc := by
  have h1 : ¬ b < (0xED : UInt8) := UInt8.not_lt.mpr hge
  cases t with
  | nil =>
      conv => lhs; rw [scanFrom.eq_def]
      simp [h1, hne, hlt]
  | cons b1 t1 =>
      cases t1 with
      | nil =>
          conv => lhs; rw [scanFrom.eq_def]
          simp [h1, hne, hlt]
      | cons b2 t2 =>
          simp only [List.length_cons] at hlen
          omega

/-- A four-byte lead whose continuation is short: the transcription advances
four bytes into an empty tail. -/
theorem scanFrom_four_short (b : UInt8) (t : List UInt8) (base : Nat)
    (found : Bool) (nc : Nat)
    (hge : (0xED : UInt8) ≤ b) (hne : b ≠ 0xED) (hge3 : ¬ b < 0xF0)
    (hlt : b < 0xF5) (hlen : t.length ≤ 2) :
    scanFrom (b :: t) base found nc = scanFrom [] (base + 4) found nc := by
  have h1 : ¬ b < (0xED : UInt8) := UInt8.not_lt.mpr hge
  cases t with
  | nil =>
      conv => lhs; rw [scanFrom.eq_def]
      simp [h1, hne, hge3, hlt]
  | cons b1 t1 =>
      cases t1 with
      | nil =>
          conv => lhs; rw [scanFrom.eq_def]
          simp [h1, hne, hge3, hlt]
      | cons b2 t2 =>
          cases t2 with
          | nil =>
              conv => lhs; rw [scanFrom.eq_def]
              simp [h1, hne, hge3, hlt]
          | cons b3 t3 =>
              simp only [List.length_cons] at hlen
              omega

/-- A `0xF5..0xFF` lead. -/
theorem scanFrom_five_short (b : UInt8) (t : List UInt8) (base : Nat)
    (found : Bool) (nc : Nat) (hge : (0xF5 : UInt8) ≤ b) :
    scanFrom (b :: t) base found nc = scanFrom t (base + 1) found nc := by
  have h1 : ¬ b < (0xED : UInt8) :=
    UInt8.not_lt.mpr (UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xF5) hge)
  have h2 : b ≠ (0xED : UInt8) := by
    intro h; rw [h] at hge; exact absurd hge (by decide)
  have h3 : ¬ b < (0xF0 : UInt8) :=
    UInt8.not_lt.mpr (UInt8.le_trans (by decide : (0xF0 : UInt8) ≤ 0xF5) hge)
  have h4 : ¬ b < (0xF5 : UInt8) := UInt8.not_lt.mpr hge
  conv => lhs; rw [scanFrom.eq_def]
  simp [h1, h2, h3, h4]

/-! ### The candidate branches, at byte `j` -/

/-- The `0xED` branch of the transcription at the candidate's byte. -/
theorem scanFrom_candidate_ed (bs : List UInt8) (j : Nat) (found : Bool) (nc : Nat)
    (hj : j < bs.length) (hc : bodyAt bs j = (0xED : UInt8)) :
    scanFrom (bs.drop j) j found nc =
      (if j + 1 < bs.length ∧ (0xA0 : UInt8) ≤ bodyAt bs (j + 1) ∧
          bodyAt bs (j + 1) ≤ 0xBF then
         ⟨found, true, nc, j⟩
       else scanFrom (bs.drop (j + 3)) (j + 3) found nc) := by
  have hb : bs[j] = (0xED : UInt8) := by
    rw [← bodyAt_eq_getElem hj]; exact hc
  rw [List.drop_eq_getElem_cons hj, hb]
  by_cases h1 : j + 1 < bs.length
  · rw [List.drop_eq_getElem_cons h1]
    have hb1 : bs[j + 1] = bodyAt bs (j + 1) := (bodyAt_eq_getElem h1).symm
    rw [show bs.drop (j + 1 + 1) = bs.drop (j + 2) from by
      rw [show j + 1 + 1 = j + 2 from by omega]]
    rw [hb1]
    by_cases hsur : (0xA0 : UInt8) ≤ bodyAt bs (j + 1) ∧ bodyAt bs (j + 1) ≤ 0xBF
    · rw [ite_eq_left ⟨h1, hsur.1, hsur.2⟩]
      exact scanFrom_ed_sur hsur.1 hsur.2
    · rw [ite_eq_right (fun hh => hsur ⟨hh.2.1, hh.2.2⟩)]
      rw [scanFrom_ed_nosur (fun hh => hsur ⟨hh.1, hh.2⟩)]
      rw [List.drop_drop, show j + 2 + 1 = j + 3 from by omega]
  · have hd1 : bs.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hd3 : bs.drop (j + 3) = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hd1, hd3, ite_eq_right (fun hh => h1 hh.1)]
    conv => lhs; rw [scanFrom.eq_def]
    simp

/-- The three-byte branch of the transcription at the candidate's byte. -/
theorem scanFrom_candidate_three (bs : List UInt8) (j : Nat) (found : Bool) (nc : Nat)
    (hj : j < bs.length) (hge : (0xED : UInt8) ≤ bodyAt bs j)
    (hne : bodyAt bs j ≠ 0xED) (hlt : bodyAt bs j < 0xF0) :
    scanFrom (bs.drop j) j found nc =
      (if j + 2 < bs.length then
         (let cp := cp3 (bodyAt bs j) (bodyAt bs (j + 1)) (bodyAt bs (j + 2))
          if IsNoncharacter cp then
            (if found then scanFrom (bs.drop (j + 3)) (j + 3) found nc
             else scanFrom (bs.drop (j + 3)) (j + 3) true j)
          else scanFrom (bs.drop (j + 3)) (j + 3) found nc)
       else scanFrom (bs.drop (j + 3)) (j + 3) found nc) := by
  have hb : bs[j] = bodyAt bs j := (bodyAt_eq_getElem hj).symm
  rw [List.drop_eq_getElem_cons hj, hb]
  by_cases h2 : j + 2 < bs.length
  · rw [List.drop_eq_getElem_cons (by omega : j + 1 < bs.length)]
    rw [show j + 1 + 1 = j + 2 from by omega]
    rw [List.drop_eq_getElem_cons h2]
    rw [show j + 2 + 1 = j + 3 from by omega]
    have hb1 : bs[j + 1] = bodyAt bs (j + 1) :=
      (bodyAt_eq_getElem (by omega : j + 1 < bs.length)).symm
    have hb2 : bs[j + 2] = bodyAt bs (j + 2) := (bodyAt_eq_getElem h2).symm
    rw [hb1, hb2, ite_eq_left h2]
    exact scanFrom_three hge hne hlt
  · have hd3 : bs.drop (j + 3) = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hd3, ite_eq_right h2]
    exact scanFrom_three_short (bodyAt bs j) (bs.drop (j + 1)) j found nc
      hge hne hlt (by rw [List.length_drop]; omega)

/-- The four-byte branch of the transcription at the candidate's byte. -/
theorem scanFrom_candidate_four (bs : List UInt8) (j : Nat) (found : Bool) (nc : Nat)
    (hj : j < bs.length) (hge : (0xED : UInt8) ≤ bodyAt bs j)
    (hne : bodyAt bs j ≠ 0xED) (hge3 : ¬ bodyAt bs j < 0xF0)
    (hlt : bodyAt bs j < 0xF5) :
    scanFrom (bs.drop j) j found nc =
      (if j + 3 < bs.length then
         (let cp := cp4 (bodyAt bs j) (bodyAt bs (j + 1)) (bodyAt bs (j + 2))
              (bodyAt bs (j + 3))
          if IsSurrogateCp cp then ⟨found, true, nc, j⟩
          else if IsNoncharacter cp then
            (if found then scanFrom (bs.drop (j + 4)) (j + 4) found nc
             else scanFrom (bs.drop (j + 4)) (j + 4) true j)
          else scanFrom (bs.drop (j + 4)) (j + 4) found nc)
       else scanFrom (bs.drop (j + 4)) (j + 4) found nc) := by
  have hb : bs[j] = bodyAt bs j := (bodyAt_eq_getElem hj).symm
  rw [List.drop_eq_getElem_cons hj, hb]
  by_cases h3 : j + 3 < bs.length
  · rw [List.drop_eq_getElem_cons (by omega : j + 1 < bs.length)]
    rw [show j + 1 + 1 = j + 2 from by omega]
    rw [List.drop_eq_getElem_cons (by omega : j + 2 < bs.length)]
    rw [show j + 2 + 1 = j + 3 from by omega]
    rw [List.drop_eq_getElem_cons h3]
    rw [show j + 3 + 1 = j + 4 from by omega]
    have hb1 : bs[j + 1] = bodyAt bs (j + 1) :=
      (bodyAt_eq_getElem (by omega : j + 1 < bs.length)).symm
    have hb2 : bs[j + 2] = bodyAt bs (j + 2) :=
      (bodyAt_eq_getElem (by omega : j + 2 < bs.length)).symm
    have hb3 : bs[j + 3] = bodyAt bs (j + 3) := (bodyAt_eq_getElem h3).symm
    rw [hb1, hb2, hb3, ite_eq_left h3]
    exact scanFrom_four hge hne hge3 hlt
  · have hd4 : bs.drop (j + 4) = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hd4, ite_eq_right h3]
    exact scanFrom_four_short (bodyAt bs j) (bs.drop (j + 1)) j found nc
      hge hne hge3 hlt (by rw [List.length_drop]; omega)

/-- The `0xF5..0xFF` branch of the transcription at the candidate's byte. -/
theorem scanFrom_candidate_five (bs : List UInt8) (j : Nat) (found : Bool) (nc : Nat)
    (hj : j < bs.length) (_hge : (0xED : UInt8) ≤ bodyAt bs j)
    (_hne : bodyAt bs j ≠ 0xED) (_hge3 : ¬ bodyAt bs j < 0xF0)
    (hge5 : ¬ bodyAt bs j < 0xF5) :
    scanFrom (bs.drop j) j found nc = scanFrom (bs.drop (j + 1)) (j + 1) found nc := by
  have hb : bs[j] = bodyAt bs j := (bodyAt_eq_getElem hj).symm
  rw [List.drop_eq_getElem_cons hj, hb]
  exact scanFrom_five_short (bodyAt bs j) (bs.drop (j + 1)) j found nc
    (UInt8.not_lt.mp hge5)

/-! ### The kernel's return, read through the bits -/

theorem reported_of_surrogate (nf : Bool) (nc j : Nat) :
    (⟨twBodyBits nf true, nc, j⟩ : KernelScan).reported = ⟨nf, true, nc, j⟩ := by
  unfold KernelScan.reported twBodyBits twBodyNoncharacter twBodySurrogate
  cases nf <;> simp

theorem reported_of_terminal (nf : Bool) (nc : Nat) :
    (⟨twBodyBits nf false, nc, twBodySurSentinel⟩ : KernelScan).reported =
      ⟨nf, false, nc, 0⟩ := by
  unfold KernelScan.reported twBodyBits twBodyNoncharacter twBodySurrogate
  cases nf <;> simp

/-! ### The kernel loop

`tw_body_scan`'s loop, at the finder's index: the cursor `i`, the noncharacter
accumulator `nf` (the C's `found` with bit 0 alone), its first lead `nc`, and
the surrogate out-value.  The fuel is the loop's own bound: every iteration
either terminates or advances the cursor past `i`, so `n - i` iterations cover
the body. -/

def kScanFrom (p : Nat → UInt8) (n : Nat) (tail : Bool) :
    Nat → Nat → Bool → Nat → KernelScan
  | 0, _, nf, nc => ⟨twBodyBits nf false, nc, twBodySurSentinel⟩
  | f + 1, i, nf, nc =>
      if i < n then
        let j := findGeF p tail (f + 1) i n
        if j < n then
          let c := p j
          if c = (0xED : UInt8) then
            if j + 1 < n ∧ (0xA0 : UInt8) ≤ p (j + 1) ∧ p (j + 1) ≤ 0xBF then
              ⟨twBodyBits nf true, nc, j⟩
            else kScanFrom p n tail f (j + 3) nf nc
          else if c < 0xF0 then
            if j + 2 < n then
              let cp := cp3 (p j) (p (j + 1)) (p (j + 2))
              if IsNoncharacter cp then
                if nf then kScanFrom p n tail f (j + 3) nf nc
                else kScanFrom p n tail f (j + 3) true j
              else kScanFrom p n tail f (j + 3) nf nc
            else kScanFrom p n tail f (j + 3) nf nc
          else if c < 0xF5 then
            if j + 3 < n then
              let cp := cp4 (p j) (p (j + 1)) (p (j + 2)) (p (j + 3))
              if IsSurrogateCp cp then ⟨twBodyBits nf true, nc, j⟩
              else if IsNoncharacter cp then
                if nf then kScanFrom p n tail f (j + 4) nf nc
                else kScanFrom p n tail f (j + 4) true j
              else kScanFrom p n tail f (j + 4) nf nc
            else kScanFrom p n tail f (j + 4) nf nc
          else kScanFrom p n tail f (j + 1) nf nc
        else ⟨twBodyBits nf false, nc, twBodySurSentinel⟩
      else ⟨twBodyBits nf false, nc, twBodySurSentinel⟩

/-! ### One loop iteration, branch by branch -/

theorem kScanFrom_ed (p : Nat → UInt8) (n : Nat) (tail : Bool) (f i : Nat)
    (nf : Bool) (nc j : Nat) (hjdef : findGeF p tail (f + 1) i n = j)
    (hin : i < n) (hj : j < n) (hc : p j = (0xED : UInt8)) :
    kScanFrom p n tail (f + 1) i nf nc =
      (if j + 1 < n ∧ (0xA0 : UInt8) ≤ p (j + 1) ∧ p (j + 1) ≤ 0xBF then
         ⟨twBodyBits nf true, nc, j⟩
       else kScanFrom p n tail f (j + 3) nf nc) := by
  simp only [kScanFrom]
  rw [ite_eq_left hin, hjdef, ite_eq_left hj, hc,
    ite_eq_left (show (0xED : UInt8) = 0xED from rfl)]

theorem kScanFrom_three (p : Nat → UInt8) (n : Nat) (tail : Bool) (f i : Nat)
    (nf : Bool) (nc j : Nat) (hjdef : findGeF p tail (f + 1) i n = j)
    (hin : i < n) (hj : j < n) (hne : p j ≠ (0xED : UInt8))
    (hlt : p j < 0xF0) :
    kScanFrom p n tail (f + 1) i nf nc =
      (if j + 2 < n then
         (let cp := cp3 (p j) (p (j + 1)) (p (j + 2))
          if IsNoncharacter cp then
            (if nf then kScanFrom p n tail f (j + 3) nf nc
             else kScanFrom p n tail f (j + 3) true j)
          else kScanFrom p n tail f (j + 3) nf nc)
       else kScanFrom p n tail f (j + 3) nf nc) := by
  simp only [kScanFrom]
  rw [ite_eq_left hin, hjdef, ite_eq_left hj, ite_eq_right hne, ite_eq_left hlt]

theorem kScanFrom_four (p : Nat → UInt8) (n : Nat) (tail : Bool) (f i : Nat)
    (nf : Bool) (nc j : Nat) (hjdef : findGeF p tail (f + 1) i n = j)
    (hin : i < n) (hj : j < n) (hne : p j ≠ (0xED : UInt8))
    (hge3 : ¬ p j < 0xF0) (hlt : p j < 0xF5) :
    kScanFrom p n tail (f + 1) i nf nc =
      (if j + 3 < n then
         (let cp := cp4 (p j) (p (j + 1)) (p (j + 2)) (p (j + 3))
          if IsSurrogateCp cp then ⟨twBodyBits nf true, nc, j⟩
          else if IsNoncharacter cp then
            (if nf then kScanFrom p n tail f (j + 4) nf nc
             else kScanFrom p n tail f (j + 4) true j)
          else kScanFrom p n tail f (j + 4) nf nc)
       else kScanFrom p n tail f (j + 4) nf nc) := by
  simp only [kScanFrom]
  rw [ite_eq_left hin, hjdef, ite_eq_left hj, ite_eq_right hne, ite_eq_right hge3, ite_eq_left hlt]

theorem kScanFrom_five (p : Nat → UInt8) (n : Nat) (tail : Bool) (f i : Nat)
    (nf : Bool) (nc j : Nat) (hjdef : findGeF p tail (f + 1) i n = j)
    (hin : i < n) (hj : j < n) (hne : p j ≠ (0xED : UInt8))
    (hge3 : ¬ p j < 0xF0) (hge5 : ¬ p j < 0xF5) :
    kScanFrom p n tail (f + 1) i nf nc = kScanFrom p n tail f (j + 1) nf nc := by
  simp only [kScanFrom]
  rw [ite_eq_left hin, hjdef, ite_eq_left hj, ite_eq_right hne, ite_eq_right hge3, ite_eq_right hge5]

/-! ### The equality to the transcription -/

/-- The kernel loop's reported answer is the transcription's, state for state:
the finder is the transcription's skip, and each candidate branch advances by
the same length and sets the same out-value. -/
theorem kScanFrom_reported (bs : List UInt8) (tail : Bool) :
    ∀ (f i : Nat) (nf : Bool) (nc : Nat), bs.length - i ≤ f →
      (kScanFrom (bodyAt bs) bs.length tail f i nf nc).reported =
        scanFrom (bs.drop i) i nf nc := by
  intro f
  induction f with
  | zero =>
      intro i nf nc hf
      have hdrop : bs.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      show (⟨twBodyBits nf false, nc, twBodySurSentinel⟩ : KernelScan).reported =
        scanFrom (bs.drop i) i nf nc
      rw [hdrop, reported_of_terminal, scanFrom_nil]
  | succ f ih =>
      intro i nf nc hf
      by_cases hin : i < bs.length
      · obtain ⟨j, hjdef⟩ :
            ∃ j, findGeF (bodyAt bs) tail (f + 1) i bs.length = j := ⟨_, rfl⟩
        have hs := findGeF_spec (bodyAt bs) tail (f + 1) i bs.length (by omega) hf
        rw [hjdef] at hs
        obtain ⟨hji, hjn, hlo, hhi⟩ := hs
        have hskip : scanFrom (bs.drop i) i nf nc = scanFrom (bs.drop j) j nf nc := by
          have h := scanFrom_skip_to bs (j - i) i nf nc
            (fun k hk1 hk2 => hlo k hk1 (by omega))
          simpa [show i + (j - i) = j from by omega] using h
        rw [hskip]
        have hfuel3 : bs.length - (j + 3) ≤ f := fuel_strict_advance hin (by omega) hf
        have hfuel4 : bs.length - (j + 4) ≤ f := fuel_strict_advance hin (by omega) hf
        have hfuel1 : bs.length - (j + 1) ≤ f := fuel_strict_advance hin (by omega) hf
        by_cases hjlt : j < bs.length
        · have hcand : (0xED : UInt8) ≤ bodyAt bs j := hhi hjlt
          by_cases hced : bodyAt bs j = (0xED : UInt8)
          · rw [kScanFrom_ed (bodyAt bs) bs.length tail f i nf nc j hjdef
              hin hjlt hced]
            rw [scanFrom_candidate_ed bs j nf nc hjlt hced]
            by_cases hcond : j + 1 < bs.length ∧ (0xA0 : UInt8) ≤ bodyAt bs (j + 1) ∧
                bodyAt bs (j + 1) ≤ 0xBF
            · simp only [ite_eq_left hcond, reported_of_surrogate]
            · simp only [ite_eq_right hcond]
              exact ih (j + 3) nf nc hfuel3
          · by_cases hlt2 : bodyAt bs j < 0xF0
            · rw [kScanFrom_three (bodyAt bs) bs.length tail f i nf nc j hjdef
                hin hjlt hced hlt2]
              rw [scanFrom_candidate_three bs j nf nc hjlt hcand hced hlt2]
              by_cases h2 : j + 2 < bs.length
              · simp only [ite_eq_left h2]
                by_cases hnc : IsNoncharacter (cp3 (bodyAt bs j) (bodyAt bs (j + 1))
                    (bodyAt bs (j + 2))) = true
                · simp only [ite_eq_left hnc]
                  by_cases hnf : nf = true
                  · simp only [ite_eq_left hnf]
                    exact ih (j + 3) nf nc hfuel3
                  · simp only [ite_eq_right hnf]
                    exact ih (j + 3) true j hfuel3
                · simp only [ite_eq_right hnc]
                  exact ih (j + 3) nf nc hfuel3
              · simp only [ite_eq_right h2]
                exact ih (j + 3) nf nc hfuel3
            · by_cases hlt3 : bodyAt bs j < 0xF5
              · rw [kScanFrom_four (bodyAt bs) bs.length tail f i nf nc j hjdef
                  hin hjlt hced hlt2 hlt3]
                rw [scanFrom_candidate_four bs j nf nc hjlt hcand hced hlt2 hlt3]
                by_cases h3 : j + 3 < bs.length
                · simp only [ite_eq_left h3]
                  by_cases hsur : IsSurrogateCp (cp4 (bodyAt bs j) (bodyAt bs (j + 1))
                      (bodyAt bs (j + 2)) (bodyAt bs (j + 3))) = true
                  · simp only [ite_eq_left hsur, reported_of_surrogate]
                  · simp only [ite_eq_right hsur]
                    by_cases hnc : IsNoncharacter (cp4 (bodyAt bs j) (bodyAt bs (j + 1))
                        (bodyAt bs (j + 2)) (bodyAt bs (j + 3))) = true
                    · simp only [ite_eq_left hnc]
                      by_cases hnf : nf = true
                      · simp only [ite_eq_left hnf]
                        exact ih (j + 4) nf nc hfuel4
                      · simp only [ite_eq_right hnf]
                        exact ih (j + 4) true j hfuel4
                    · simp only [ite_eq_right hnc]
                      exact ih (j + 4) nf nc hfuel4
                · simp only [ite_eq_right h3]
                  exact ih (j + 4) nf nc hfuel4
              · rw [kScanFrom_five (bodyAt bs) bs.length tail f i nf nc j hjdef
                  hin hjlt hced hlt2 hlt3]
                rw [scanFrom_candidate_five bs j nf nc hjlt hcand hced hlt2 hlt3]
                exact ih (j + 1) nf nc hfuel1
        · have hd : bs.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
          rw [hd]
          have hstep : kScanFrom (bodyAt bs) bs.length tail (f + 1) i nf nc =
              ⟨twBodyBits nf false, nc, twBodySurSentinel⟩ := by
            simp only [kScanFrom]
            rw [ite_eq_left hin, hjdef, ite_eq_right hjlt]
          rw [hstep, reported_of_terminal, scanFrom_nil]
      · have hd : bs.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hd]
        have hstep : kScanFrom (bodyAt bs) bs.length tail (f + 1) i nf nc =
            ⟨twBodyBits nf false, nc, twBodySurSentinel⟩ := by
          simp only [kScanFrom]
          rw [ite_eq_right hin]
        rw [hstep, reported_of_terminal, scanFrom_nil]

/-- `tw_body_scan` from the body's first byte, on the compiled finder. -/
def kBodyScan (bs : List UInt8) (tail : Bool) : KernelScan :=
  kScanFrom (bodyAt bs) bs.length tail bs.length 0 false 0

/-- **The compiled body scan returns the transcription's answer.**  The two
policies, and the offsets where they are meaningful, are `twBodyScan`'s. -/
theorem kBodyScan_reported (bs : List UInt8) (tail : Bool) :
    (kBodyScan bs tail).reported = twBodyScan bs := by
  have h := kScanFrom_reported bs tail bs.length 0 false 0 (by omega)
  simpa [kBodyScan, twBodyScan] using h

/-- **The noncharacter policy, on the compiled scan.**  The existing iff
theorem, transported across `kBodyScan_reported`. -/
theorem kBodyScan_nonchar_iff {bs : List UInt8} {cps : List Nat} (tail : Bool)
    (h : escapeCodePoints bs = some cps) :
    (kBodyScan bs tail).reported.nonchar = true ↔
      HasNonchar (cps.takeWhile NotSurrogate) := by
  rw [kBodyScan_reported bs tail]
  exact twBodyScan_nonchar_iff h

/-- **The surrogate policy, on the compiled scan.** -/
theorem kBodyScan_surrogate_iff {bs : List UInt8} {cps : List Nat} (tail : Bool)
    (h : escapeCodePoints bs = some cps) :
    (kBodyScan bs tail).reported.surrogate = true ↔ HasSurrogate cps := by
  rw [kBodyScan_reported bs tail]
  exact twBodyScan_surrogate_iff h

-- The model at the transcription's own pinned bodies, and at the block and tail
-- boundaries the finder is easy to get wrong at.  These are evaluated, not
-- proved: they corroborate the theorem above rather than restate it.
#guard (kBodyScan [0xEE, 0x8F, 0xBF, 0x7E] false).reported =
  twBodyScan [0xEE, 0x8F, 0xBF, 0x7E]
#guard (kBodyScan [0xEE, 0x8F, 0xBF, 0x7E] true).reported =
  twBodyScan [0xEE, 0x8F, 0xBF, 0x7E]
#guard (kBodyScan [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE] true).reported.nc = 3
#guard (kBodyScan [0xED, 0xA0, 0x80] true).reported.surrogate = true
#guard (kBodyScan [0xED, 0xA0, 0x80] true).reported.sur = 0
-- a candidate at lane 31, the block's last byte
#guard (kBodyScan (List.replicate 31 0x41 ++ [0xED, 0xA0, 0x80]) false).reported.sur = 31
#guard (kBodyScan (List.replicate 31 0x41 ++ [0xED, 0xA0, 0x80]) true).reported.sur = 31
-- a candidate at lane 0 of the partial block
#guard (kBodyScan (List.replicate 32 0x41 ++ [0xEF, 0xBF, 0xBE]) true).reported.nc = 32
#guard (kBodyScan (List.replicate 32 0x41 ++ [0xEF, 0xBF, 0xBE]) false).reported.nc = 32
-- a candidate at lane 2 of the partial block
#guard (kBodyScan (List.replicate 34 0x41 ++ [0xEF, 0xBF, 0xBE]) true).reported.nc = 34
-- a three-byte lead whose third byte is past the body is not a noncharacter
#guard (kBodyScan (List.replicate 34 0x41 ++ [0xEF, 0xBF]) true).reported.nonchar = false
-- no candidate at all, both tail arms
#guard (kBodyScan (List.replicate 40 0x41) true).reported =
  twBodyScan (List.replicate 40 0x41)
#guard (kBodyScan (List.replicate 40 0x41) false).reported =
  twBodyScan (List.replicate 40 0x41)

/-- The raw struct equality fails on `sur`: for a body with no escape the kernel
leaves `(size_t)-1` there, while the transcription writes `0`.  This is why the
statement is `KernelScan.reported`, not struct equality. -/
theorem kBodyScan_sur_sentinel_witness :
    (kBodyScan [] false).sur = twBodySurSentinel ∧ (twBodyScan []).sur = 0 := by
  refine ⟨rfl, ?_⟩
  rw [twBodyScan, scanFrom_nil]

/-- The transcription's `sur` is not the sentinel, so the raw structs differ. -/
theorem kBodyScan_raw_ne : (kBodyScan [] false).sur ≠ (twBodyScan []).sur := by
  rw [twBodyScan, scanFrom_nil]
  decide

end LeanLLVM.Refinement


/-- info: 'LeanLLVM.Refinement.twBodyScan_nonchar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.twBodyScan_nonchar_iff

/-- info: 'LeanLLVM.Refinement.twBodyScan_surrogate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.twBodyScan_surrogate_iff

/-- info: 'LeanLLVM.Refinement.fuel_strict_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.fuel_strict_advance

/-- info: 'LeanLLVM.Refinement.findGeF_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.findGeF_spec

/-- info: 'LeanLLVM.Refinement.block_no_candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.block_no_candidate

/-- info: 'LeanLLVM.Refinement.block_candidate_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.block_candidate_ge

/-- info: 'LeanLLVM.Refinement.tail_candidate_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.tail_candidate_ge

/-- info: 'LeanLLVM.Refinement.tail_before_candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.tail_before_candidate

/-- info: 'LeanLLVM.Refinement.scanFrom_candidate_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.scanFrom_candidate_ed

/-- info: 'LeanLLVM.Refinement.scanFrom_candidate_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.scanFrom_candidate_three

/-- info: 'LeanLLVM.Refinement.scanFrom_candidate_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.scanFrom_candidate_four

/-- info: 'LeanLLVM.Refinement.scanFrom_candidate_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.scanFrom_candidate_five

/-- info: 'LeanLLVM.Refinement.kScanFrom_reported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.kScanFrom_reported

/-- info: 'LeanLLVM.Refinement.kBodyScan_reported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.kBodyScan_reported

/-- info: 'LeanLLVM.Refinement.kBodyScan_sur_sentinel_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.kBodyScan_sur_sentinel_witness

/-- info: 'LeanLLVM.Refinement.kBodyScan_raw_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.kBodyScan_raw_ne

/-- info: 'LeanLLVM.Refinement.umin_ed_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.umin_ed_eq_iff

/-- info: 'LeanLLVM.Refinement.and_fffe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.and_fffe_iff

/-- info: 'LeanLLVM.Refinement.nonchar_test_c_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.nonchar_test_c_iff

/-- info: 'LeanLLVM.Refinement.kBodyScan_nonchar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.kBodyScan_nonchar_iff

/-- info: 'LeanLLVM.Refinement.kBodyScan_surrogate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.Refinement.kBodyScan_surrogate_iff
