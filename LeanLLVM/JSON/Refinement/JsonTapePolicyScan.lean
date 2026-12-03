/-
The whole-document noncharacter scan's slice law, and the walk model's body
scan as the kernel scan.

`kernel/json/tape_flat.c` decides the noncharacter policy once per document: it
runs `tw_body_scan` over the whole document and clears `any_hi` when the scan
reports no `TW_BODY_NONCHARACTER` bit, so the walk then skips the per-body
source-span check.  This module proves the premise the dispatch needs:

* a clean whole-document scan, under the document's UTF-8 gate, implies every
  raw slice the walk can expose is free of a raw noncharacter
  (`twBodyScan_slice_nonchar_false`);
* the walk model's `bodyScan` is the kernel's `tw_body_scan` on every list, so
  that fact reaches the walk's own scan (`bodyScan_nc_none_iff_twBodyScan_clean`,
  `bodyScan_slice_nc_none`).

The UTF-8 gate is what rules out the scanner's early exit on a raw surrogate
(`twBodyScan_sur_false_of_utf8Chars`): a valid RFC 3629 text holds no encoded
surrogate, so a clean document scan reports no noncharacter anywhere in the
document's reading, not merely before a surrogate.

The slice law is stated for every `(bs.drop i).take k`, not only for spans
between quotes.  That is what makes it usable at the walk model's
`walkBody quote close`, whose arguments are not constrained by a parse witness;
and it is true only under the gate — `[0xF0,0xF0,0x9F,0xBF,0xBE]` is clean as
the transcription reads it, but its suffix from byte 1 spells U+1FFFE's
noncharacter.  The gate excludes that document, and the character induction
below is over `Utf8Chars`, one complete character at a time.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStringPhase
import LeanLLVM.JSON.Refinement.JsonTapeBodyScan

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxErrors 300

/-! ### Offsets and the found bit

The scan's noncharacter bit depends on the bytes and the accumulated `found`
bit; the recorded base and the `nc` sentinel only label it. -/

/-- Strong-induction form of the base/`nc` independence: a shorter list is a
recursive call's argument, so the induction is on the length. -/
theorem scanFrom_nonchar_base_irrel_aux : ∀ (n : Nat) (p : List UInt8),
    p.length ≤ n →
    ∀ (b1 b2 : Nat) (f : Bool) (n1 n2 : Nat),
      (scanFrom p b1 f n1).nonchar = (scanFrom p b2 f n2).nonchar := by
  intro n
  induction n with
  | zero =>
      intro p hp b1 b2 f n1 n2
      have hnil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [scanFrom_nil]
  | succ n ih =>
      intro p hp b1 b2 f n1 n2
      cases p with
      | nil => simp [scanFrom_nil]
      | cons b0 t =>
          have ht : t.length ≤ n := by
            simp only [List.length_cons] at hp
            omega
          by_cases hlt : b0 < (0xED : UInt8)
          · rw [scanFrom_skip hlt, scanFrom_skip hlt]
            exact ih t ht (b1 + 1) (b2 + 1) f n1 n2
          · by_cases hed : b0 = (0xED : UInt8)
            · subst hed
              cases t with
              | nil =>
                  have e1 : scanFrom [(0xED : UInt8)] b1 f n1 =
                      scanFrom [] (b1 + 3) f n1 := by
                    conv => lhs; rw [scanFrom.eq_def]
                    simp
                  have e2 : scanFrom [(0xED : UInt8)] b2 f n2 =
                      scanFrom [] (b2 + 3) f n2 := by
                    conv => lhs; rw [scanFrom.eq_def]
                    simp
                  simp only [e1, e2, scanFrom_nil]
              | cons b1' t' =>
                  by_cases hsur : (0xA0 : UInt8) ≤ b1' ∧ b1' ≤ (0xBF : UInt8)
                  · simp only [scanFrom_ed_sur hsur.1 hsur.2]
                  · rw [scanFrom_ed_nosur (fun hh => hsur hh),
                        scanFrom_ed_nosur (fun hh => hsur hh)]
                    have ht' : (t'.drop 1).length ≤ n := by
                      have h := ht
                      simp only [List.length_cons] at h
                      simp only [List.length_drop]
                      omega
                    exact ih (t'.drop 1) ht' (b1 + 3) (b2 + 3) f n1 n2
            · have hge : (0xED : UInt8) ≤ b0 := UInt8.not_lt.mp hlt
              by_cases h3 : b0 < (0xF0 : UInt8)
              · by_cases hlen : t.length ≤ 1
                · simp only [scanFrom_three_short b0 t b1 f n1 hge hed h3 hlen,
                    scanFrom_three_short b0 t b2 f n2 hge hed h3 hlen, scanFrom_nil]
                · have hlen2 : 1 < t.length := Nat.lt_of_not_le hlen
                  cases t with
                  | nil => simp at hlen2
                  | cons b1' t1 =>
                      cases t1 with
                      | nil => simp at hlen2
                      | cons b2' t2 =>
                          rw [scanFrom_three (t := t2) hge hed h3,
                            scanFrom_three (t := t2) hge hed h3]
                          have ht2 : t2.length ≤ n := by
                            simp only [List.length_cons] at hp
                            omega
                          by_cases hnc : IsNoncharacter (cp3 b0 b1' b2') = true
                          · simp only [if_pos hnc]
                            by_cases hf : f = true
                            · simp only [if_pos hf]
                              rw [hf]
                              exact ih t2 ht2 (b1 + 3) (b2 + 3) true n1 n2
                            · simp only [if_neg hf]
                              exact ih t2 ht2 (b1 + 3) (b2 + 3) true b1 b2
                          · simp only [if_neg hnc]
                            exact ih t2 ht2 (b1 + 3) (b2 + 3) f n1 n2
              · by_cases h4 : b0 < (0xF5 : UInt8)
                · by_cases hlen : t.length ≤ 2
                  · simp only [scanFrom_four_short b0 t b1 f n1 hge hed h3 h4 hlen,
                      scanFrom_four_short b0 t b2 f n2 hge hed h3 h4 hlen, scanFrom_nil]
                  · have hlen2 : 2 < t.length := Nat.lt_of_not_le hlen
                    cases t with
                    | nil => simp at hlen2
                    | cons b1' t1 =>
                        cases t1 with
                        | nil => simp at hlen2
                        | cons b2' t2 =>
                            cases t2 with
                            | nil => simp at hlen2
                            | cons b3' t3 =>
                                rw [scanFrom_four (t := t3) hge hed h3 h4,
                                  scanFrom_four (t := t3) hge hed h3 h4]
                                have ht3 : t3.length ≤ n := by
                                  simp only [List.length_cons] at hp
                                  omega
                                by_cases hsur : IsSurrogateCp (cp4 b0 b1' b2' b3') = true
                                · simp only [if_pos hsur]
                                · simp only [if_neg hsur]
                                  by_cases hnc : IsNoncharacter (cp4 b0 b1' b2' b3') = true
                                  · simp only [if_pos hnc]
                                    by_cases hf : f = true
                                    · simp only [if_pos hf]
                                      rw [hf]
                                      exact ih t3 ht3 (b1 + 4) (b2 + 4) true n1 n2
                                    · simp only [if_neg hf]
                                      exact ih t3 ht3 (b1 + 4) (b2 + 4) true b1 b2
                                  · simp only [if_neg hnc]
                                    exact ih t3 ht3 (b1 + 4) (b2 + 4) f n1 n2
                · have h5 : (0xF5 : UInt8) ≤ b0 := UInt8.not_lt.mp h4
                  rw [scanFrom_five h5, scanFrom_five h5]
                  exact ih t ht (b1 + 1) (b2 + 1) f n1 n2

/-- The scan's noncharacter bit is independent of the recorded base and of the
`nc` sentinel. -/
theorem scanFrom_nonchar_base_irrel (p : List UInt8) :
    ∀ (b1 b2 : Nat) (f : Bool) (n1 n2 : Nat),
      (scanFrom p b1 f n1).nonchar = (scanFrom p b2 f n2).nonchar :=
  scanFrom_nonchar_base_irrel_aux p.length p (Nat.le_refl _)

/-! ### Skipping `0xED`-free runs

A run of bytes below `0xED` is skipped one byte at a time; its scan never sets
the noncharacter bit. -/

theorem scanFrom_skip_all : ∀ (p : List UInt8),
    (∀ b ∈ p, b < (0xED : UInt8)) →
    ∀ (t : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
      scanFrom (p ++ t) base f nc = scanFrom t (base + p.length) f nc
  | [], _, t, base, f, nc => by simp
  | b :: p, h, t, base, f, nc => by
      have hb : b < (0xED : UInt8) := h b (by simp)
      have htail : ∀ x ∈ p, x < (0xED : UInt8) := fun x hx => h x (by simp [hx])
      rw [List.cons_append, scanFrom_skip hb,
        scanFrom_skip_all p htail t (base + 1) f nc]
      simp only [List.length_cons]
      congr 1
      omega

/-- A scan started with `found = false` over bytes all below `0xED` reports no
noncharacter. -/
theorem scanFrom_all_lt_ed_clean (p : List UInt8) (base : Nat) (nc : Nat)
    (h : ∀ b ∈ p, b < (0xED : UInt8)) :
    (scanFrom p base false nc).nonchar = false := by
  have h1 := scanFrom_skip_all p h [] base false nc
  simp only [List.append_nil] at h1
  simp only [h1, scanFrom_nil]

theorem scanFrom_skip_run_clean_aux : ∀ (a : List UInt8),
    (∀ b ∈ a, b < (0xED : UInt8)) →
    ∀ (p : List UInt8) (base : Nat) (nc : Nat),
      (scanFrom p (base + a.length) false nc).nonchar = false →
      (scanFrom (a ++ p) base false nc).nonchar = false
  | [], _, p, base, nc, h => by simpa using h
  | b :: a, ha, p, base, nc, h => by
      have hb : b < (0xED : UInt8) := ha b (by simp)
      have htail : ∀ x ∈ a, x < (0xED : UInt8) := fun x hx => ha x (by simp [hx])
      rw [List.cons_append, scanFrom_skip hb]
      apply scanFrom_skip_run_clean_aux a htail p (base + 1) nc
      rw [show base + 1 + a.length = base + (b :: a).length from by
        simp only [List.length_cons]
        omega]
      exact h

/-- A prefix of an `0xED`-free byte run may be skipped: the scan reaches the same
suffix.  This is `scanFrom_skip_to` at the empty accumulated bit. -/
theorem scanFrom_skip_run_clean {a p : List UInt8} {base : Nat} {nc : Nat}
    (ha : ∀ b ∈ a, b < (0xED : UInt8))
    (h : (scanFrom p (base + a.length) false nc).nonchar = false) :
    (scanFrom (a ++ p) base false nc).nonchar = false :=
  scanFrom_skip_run_clean_aux a ha p base nc h

/-! ### The gate's surrogate fact

A valid text has no raw surrogate.  The whole-document scan's only early exit
is the surrogate branch, so a clean document scan is a clean reading, not just a
clean reading before an early stop. -/

/-- A valid document's whole-document scan reports no surrogate. -/
theorem twBodyScan_sur_false_of_utf8Chars {bs : List UInt8}
    (hutf8 : Utf8Chars (ByteString.literal bs)) :
    (twBodyScan bs).surrogate = false := by
  obtain ⟨cps, hread, hscalar⟩ := escapeCodePoints_of_utf8Chars hutf8
  rw [ByteString.data_toList_literal] at hread
  have hiff := twBodyScan_surrogate_iff (bs := bs) hread
  have hno : ¬ (twBodyScan bs).surrogate = true := by
    intro ht
    obtain ⟨c, hc, hsur⟩ := hiff.mp ht
    exact (hscalar c hc).2 (isSurrogateCp_iff c |>.mp hsur)
  cases hv : (twBodyScan bs).surrogate with
  | false => rfl
  | true => exact absurd hv hno

/-- On a valid document the scan's noncharacter bit is the reading's: clean scan
iff no code point of the document's reading is a noncharacter. -/
theorem twBodyScan_clean_iff_noNonchar {bs : List UInt8} {cps : List Nat}
    (hread : escapeCodePoints bs = some cps) (hns : ¬ HasSurrogate cps) :
    ((twBodyScan bs).nonchar = false ↔ ¬ HasNonchar cps) := by
  have hiff := twBodyScan_nonchar_iff (bs := bs) hread
  rw [takeWhile_NotSur_eq_self hns] at hiff
  constructor
  · intro hf hP
    exact absurd (hiff.mpr hP) (by rw [hf]; simp)
  · intro hP
    cases hv : (twBodyScan bs).nonchar with
    | false => rfl
    | true => exact absurd (hiff.mp hv) hP

/-! ### Slice machinery

A valid text is a character followed by a valid text.  The scan steps over one
whole character (its candidate branch advances by the lead's RFC 3629 length),
and every prefix of the character is either a run below `0xED` or a short
branch, so it reports no noncharacter.  The lemmas below package those facts
per character shape, then split an arbitrary slice at the character boundary. -/

/-- The scan's noncharacter bit after a whole character is the tail's, aligned
at the character's byte count. -/
theorem tail_clean_of_step {p t : List UInt8}
    (hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
      scanFrom (p ++ u) base f nc = scanFrom u (base + p.length) f nc)
    (hclean : (scanFrom (p ++ t) 0 false 0).nonchar = false) :
    (scanFrom t 0 false 0).nonchar = false := by
  have h := hstep t 0 false 0
  rw [h] at hclean
  rw [Nat.zero_add] at hclean
  have hal := scanFrom_nonchar_base_irrel (p := t) (b1 := p.length) (b2 := 0)
    (f := false) (n1 := 0) (n2 := 0)
  rw [hal] at hclean
  exact hclean

/-! ### `UInt8` comparisons against literals -/

theorem toNat_le_of_le_lit {a : UInt8} {n : Nat}
    (hn : (OfNat.ofNat n : UInt8).toNat = n) (h : a ≤ (OfNat.ofNat n : UInt8)) :
    a.toNat ≤ n := by
  have h' := UInt8.le_iff_toNat_le.mp h
  rwa [hn] at h'

theorem le_toNat_of_le_lit {a : UInt8} {n : Nat}
    (hn : (OfNat.ofNat n : UInt8).toNat = n) (h : (OfNat.ofNat n : UInt8) ≤ a) :
    n ≤ a.toNat := by
  have h' := UInt8.le_iff_toNat_le.mp h
  rwa [hn] at h'

/-! ### An empty document -/

theorem slice_of_empty {bs : List UInt8}
    (h : ByteString.empty = ByteString.literal bs) :
    ∀ i k, (scanFrom ((bs.drop i).take k) 0 false 0).nonchar = false := by
  have hbsnil : bs = [] := by
    have h' : ByteString.literal ([] : List UInt8) = ByteString.literal bs := h
    exact (literal_inj h').symm
  subst hbsnil
  intro i k
  simp [scanFrom_nil]

/-! ### Literal decompositions -/

theorem literal_eq_cons_chain1 {bs : List UInt8} {b0 : UInt8} {r : Bytes}
    (h : ByteString.literal bs = b0 +: r) : bs = [b0] ++ r.data.toList := by
  have h1 : bs = b0 :: r.data.toList := by
    apply literal_inj
    rw [ByteString.literal_cons, ByteString.literal_data_toList]
    exact h
  rw [h1]
  rfl

theorem literal_eq_cons_chain2 {bs : List UInt8} {b0 b1 : UInt8} {r : Bytes}
    (h : ByteString.literal bs = b0 +: b1 +: r) : bs = [b0, b1] ++ r.data.toList := by
  have h1 : bs = b0 :: (b1 +: r).data.toList := by
    apply literal_inj
    rw [ByteString.literal_cons, ByteString.literal_data_toList]
    exact h
  rw [h1, ByteString.data_toList_cons]
  rfl

theorem literal_eq_cons_chain3 {bs : List UInt8} {b0 b1 b2 : UInt8} {r : Bytes}
    (h : ByteString.literal bs = b0 +: b1 +: b2 +: r) :
    bs = [b0, b1, b2] ++ r.data.toList := by
  have h1 : bs = b0 :: (b1 +: b2 +: r).data.toList := by
    apply literal_inj
    rw [ByteString.literal_cons, ByteString.literal_data_toList]
    exact h
  rw [h1, ByteString.data_toList_cons, ByteString.data_toList_cons]
  rfl

theorem literal_eq_cons_chain4 {bs : List UInt8} {b0 b1 b2 b3 : UInt8} {r : Bytes}
    (h : ByteString.literal bs = b0 +: b1 +: b2 +: b3 +: r) :
    bs = [b0, b1, b2, b3] ++ r.data.toList := by
  have h1 : bs = b0 :: (b1 +: b2 +: b3 +: r).data.toList := by
    apply literal_inj
    rw [ByteString.literal_cons, ByteString.literal_data_toList]
    exact h
  rw [h1, ByteString.data_toList_cons, ByteString.data_toList_cons,
    ByteString.data_toList_cons]
  rfl

/-! ### Character prefixes -/

/-- A byte of a suffix from index one of a character is a continuation byte
(hence below `0xED`). -/
theorem below_ed_of_suffix {p : List UInt8}
    (h : ∀ b ∈ p.drop 1, b < (0xED : UInt8)) :
    ∀ (i : Nat), 1 ≤ i → ∀ b ∈ p.drop i, b < (0xED : UInt8) := by
  intro i hi b hb
  have hd : (p.drop 1).drop (i - 1) = p.drop i := by
    rw [List.drop_drop, show 1 + (i - 1) = i from by omega]
  rw [← hd] at hb
  exact h b (List.mem_of_mem_drop hb)

theorem scanFrom_ed_prefix_clean (b1 b2 : UInt8) (base nc : Nat)
    (h1' : b1 ≤ (0x9F : UInt8)) :
    (scanFrom [(0xED : UInt8)] base false nc).nonchar = false ∧
    (scanFrom [(0xED : UInt8), b1] base false nc).nonchar = false ∧
    (scanFrom [(0xED : UInt8), b1, b2] base false nc).nonchar = false := by
  have hnosur : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)) := by
    intro hc
    have hlt : b1 < (0xA0 : UInt8) := UInt8.lt_of_le_of_lt h1' (by decide)
    exact absurd hc.1 (UInt8.not_le.mpr hlt)
  refine ⟨?_, ?_, ?_⟩
  · conv => lhs; rw [scanFrom.eq_def]
    simp [scanFrom_nil]
  · rw [scanFrom_ed_nosur (t := []) hnosur]
    simp [scanFrom_nil]
  · rw [scanFrom_ed_nosur (t := [b2]) hnosur]
    simp [scanFrom_nil]

theorem scanFrom_three_prefix_clean (b0 b1 b2 : UInt8) (base nc : Nat)
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ (0xED : UInt8))
    (hlt : b0 < (0xF0 : UInt8))
    (hnc : IsNoncharacter (cp3 b0 b1 b2) = false) :
    (scanFrom [b0] base false nc).nonchar = false ∧
    (scanFrom [b0, b1] base false nc).nonchar = false ∧
    (scanFrom [b0, b1, b2] base false nc).nonchar = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scanFrom_three_short b0 [] base false nc hge hne hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_three_short b0 [b1] base false nc hge hne hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_three (t := []) hge hne hlt]
    simp [hnc, scanFrom_nil]

theorem scanFrom_four_prefix_clean (b0 b1 b2 b3 : UInt8) (base nc : Nat)
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ (0xED : UInt8))
    (hge3 : ¬ b0 < (0xF0 : UInt8)) (hlt : b0 < (0xF5 : UInt8))
    (hsur : IsSurrogateCp (cp4 b0 b1 b2 b3) = false)
    (hnc : IsNoncharacter (cp4 b0 b1 b2 b3) = false) :
    (scanFrom [b0] base false nc).nonchar = false ∧
    (scanFrom [b0, b1] base false nc).nonchar = false ∧
    (scanFrom [b0, b1, b2] base false nc).nonchar = false ∧
    (scanFrom [b0, b1, b2, b3] base false nc).nonchar = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scanFrom_four_short b0 [] base false nc hge hne hge3 hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_four_short b0 [b1] base false nc hge hne hge3 hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_four_short b0 [b1, b2] base false nc hge hne hge3 hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_four (t := []) hge hne hge3 hlt]
    simp [hsur, hnc, scanFrom_nil]

/-! ### Slicing a character followed by a tail -/

theorem slice_of_char (p t : List UInt8)
    (hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
      scanFrom (p ++ u) base f nc = scanFrom u (base + p.length) f nc)
    (hpre : ∀ k, k ≤ p.length → (scanFrom (p.take k) 0 false 0).nonchar = false)
    (hbelow : ∀ b ∈ p.drop 1, b < (0xED : UInt8))
    (ih : ∀ i k, (scanFrom ((t.drop i).take k) 0 false 0).nonchar = false) :
    ∀ i k, (scanFrom (((p ++ t).drop i).take k) 0 false 0).nonchar = false := by
  intro i k
  by_cases hi : i = 0
  · subst hi
    rw [List.drop_zero]
    by_cases hk : k ≤ p.length
    · rw [List.take_append_of_le_length hk]
      exact hpre k hk
    · have hk' : p.length < k := Nat.lt_of_not_le hk
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk')]
      rw [hstep (t.take (k - p.length)) 0 false 0]
      rw [Nat.zero_add]
      have hal := scanFrom_nonchar_base_irrel (p := t.take (k - p.length))
        (b1 := p.length) (b2 := 0) (f := false) (n1 := 0) (n2 := 0)
      rw [hal]
      simpa using ih 0 (k - p.length)
  · have hi1 : 1 ≤ i := by omega
    by_cases hlt : i < p.length
    · rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)]
      by_cases hk : k ≤ (p.drop i).length
      · rw [List.take_append_of_le_length hk]
        exact scanFrom_all_lt_ed_clean ((p.drop i).take k) 0 0
          (fun b hb => below_ed_of_suffix hbelow i hi1 b (List.mem_of_mem_take hb))
      · have hk' : (p.drop i).length < k := Nat.lt_of_not_le hk
        rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk')]
        apply scanFrom_skip_run_clean
          (a := p.drop i) (p := t.take (k - (p.drop i).length)) (base := 0) (nc := 0)
        · intro b hb
          exact below_ed_of_suffix hbelow i hi1 b hb
        · rw [Nat.zero_add]
          have hal := scanFrom_nonchar_base_irrel
            (p := t.take (k - (p.drop i).length))
            (b1 := (p.drop i).length) (b2 := 0) (f := false) (n1 := 0) (n2 := 0)
          rw [hal]
          have hlen : (p.drop i).length = p.length - i := List.length_drop
          rw [hlen]
          simpa using ih 0 (k - (p.length - i))
    · have hge : p.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
      exact ih (i - p.length) k

theorem slice_of_below_ed (p t : List UInt8)
    (hp : ∀ b ∈ p, b < (0xED : UInt8))
    (ih : ∀ i k, (scanFrom ((t.drop i).take k) 0 false 0).nonchar = false) :
    ∀ i k, (scanFrom (((p ++ t).drop i).take k) 0 false 0).nonchar = false := by
  apply slice_of_char p t
  · intro u base f nc
    exact scanFrom_skip_all p hp u base f nc
  · intro k _
    exact scanFrom_all_lt_ed_clean (p.take k) 0 0
      (fun b hb => hp b (List.mem_of_mem_take hb))
  · intro b hb
    exact hp b (List.mem_of_mem_drop hb)
  · exact ih

/-! ### The slice law, by induction over the character decomposition -/

theorem slice_aux : ∀ (n : Nat) (b : Bytes), b.data.toList.length ≤ n →
    Utf8Chars b →
    ∀ (bs : List UInt8), b = ByteString.literal bs →
      (scanFrom bs 0 false 0).nonchar = false →
      ∀ i k, (scanFrom ((bs.drop i).take k) 0 false 0).nonchar = false := by
  intro n
  induction n with
  | zero =>
      intro b hlen hutf8 bs hbs hclean
      have hbd : b.data.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : b = ByteString.empty := ByteString.eq_empty_of_data_toList hbd
      have h' : ByteString.empty = ByteString.literal bs := by
        rw [hb] at hbs
        exact hbs
      exact slice_of_empty h'
  | succ n ih =>
      intro b hlen hutf8 bs hbs hclean
      rcases utf8Spans_cases hutf8 with hemp | ⟨b', c, hchar, hsp⟩
      · have hb : b = ByteString.empty := hemp.symm
        have h' : ByteString.empty = ByteString.literal bs := by
          rw [hb] at hbs
          exact hbs
        exact slice_of_empty h'
      · -- the reading's head, and the head character's policy facts
        obtain ⟨cps, hread, hscalar⟩ :=
          escapeCodePoints_of_utf8Chars (hbs ▸ Utf8Spans.char hchar hsp)
        rw [ByteString.data_toList_literal] at hread
        have hdec2 : decodeHead bs = some (c, b'.data.toList) := by
          have h := decodeHead_of_utf8Char hchar
          rw [hbs, ByteString.data_toList_literal] at h
          exact h
        have hmem_c : c ∈ cps := by
          have hmap := escapeCodePoints_eq_map_of_decodeHead hdec2
          rw [hread] at hmap
          cases htail : escapeCodePoints (b'.data.toList) with
          | none => simp [htail] at hmap
          | some cps' =>
              simp [htail] at hmap
              rw [hmap]
              exact List.mem_cons_self
        have hns : ¬ HasSurrogate cps := by
          rintro ⟨x, hx, hsur⟩
          exact (hscalar x hx).2 (isSurrogateCp_iff x |>.mp hsur)
        have hcleanT : (twBodyScan bs).nonchar = false := by
          simpa [twBodyScan] using hclean
        have hnoN : ¬ HasNonchar cps :=
          (twBodyScan_clean_iff_noNonchar hread hns).mp hcleanT
        have hnc_head : IsNoncharacter c = false := by
          cases hv : IsNoncharacter c with
          | false => rfl
          | true => exact absurd ⟨c, hmem_c, hv⟩ hnoN
        have hsur_head : IsSurrogateCp c = false := by
          cases hv : IsSurrogateCp c with
          | false => rfl
          | true => exact absurd ⟨c, hmem_c, hv⟩ hns
        have hlen_lt : b'.data.toList.length < b.data.toList.length :=
          decodeHead_length_lt (decodeHead_of_utf8Char hchar)
        cases hchar with
        | @one b0 b' hb0 =>
            have hbsP : bs = [b0] ++ b'.data.toList := literal_eq_cons_chain1 hbs.symm
            have hp : ∀ x ∈ ([b0] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              rw [List.mem_singleton] at hx
              rw [hx]
              exact UInt8.lt_trans hb0 (by decide)
            have hcleanP : (scanFrom (([b0] : List UInt8) ++ b'.data.toList) 0 false 0).nonchar
                = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step (fun u base f nc => scanFrom_skip_all [b0] hp u base f nc)
                hcleanP
            have hres := slice_of_below_ed [b0] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @two b0 b1 b' h0 h0' h1 h1' =>
            have hbsP : bs = [b0, b1] ++ b'.data.toList := literal_eq_cons_chain2 hbs.symm
            have hp : ∀ x ∈ ([b0, b1] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl
              · exact UInt8.lt_of_le_of_lt h0' (by decide)
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
            have hcleanP : (scanFrom (([b0, b1] : List UInt8) ++ b'.data.toList) 0 false 0).nonchar
                = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step (fun u base f nc => scanFrom_skip_all [b0, b1] hp u base f nc)
                hcleanP
            have hres := slice_of_below_ed [b0, b1] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₀ b1 b2 b' h1 h1' h2 h2' =>
            have hbsP : bs = [0xE0, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hp : ∀ x ∈ ([0xE0, b1, b2] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact (by decide : (0xE0 : UInt8) < 0xED)
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hcleanP : (scanFrom (([0xE0, b1, b2] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step
                (fun u base f nc => scanFrom_skip_all [0xE0, b1, b2] hp u base f nc) hcleanP
            have hres := slice_of_below_ed [0xE0, b1, b2] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₁ b0 b1 b2 b' h0 h0' h1 h1' h2 h2' =>
            have hbsP : bs = [b0, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hp : ∀ x ∈ ([b0, b1, b2] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h0' (by decide)
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hcleanP : (scanFrom (([b0, b1, b2] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step
                (fun u base f nc => scanFrom_skip_all [b0, b1, b2] hp u base f nc) hcleanP
            have hres := slice_of_below_ed [b0, b1, b2] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₂ b1 b2 b' h1 h1' h2 h2' =>
            have hbsP : bs = [0xED, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hnosur : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)) := by
              intro hc
              have hlt : b1 < (0xA0 : UInt8) := UInt8.lt_of_le_of_lt h1' (by decide)
              exact absurd hc.1 (UInt8.not_le.mpr hlt)
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                scanFrom (([0xED, b1, b2] : List UInt8) ++ u) base f nc =
                  scanFrom u (base + ([0xED, b1, b2] : List UInt8).length) f nc := by
              intro u base f nc
              rw [show (([0xED, b1, b2] : List UInt8) ++ u)
                  = (0xED : UInt8) :: b1 :: b2 :: u from rfl]
              rw [scanFrom_ed_nosur (t := b2 :: u) hnosur]
              simp
            have hpr := scanFrom_ed_prefix_clean b1 b2 0 0 h1'
            have hpre : ∀ k, k ≤ ([0xED, b1, b2] : List UInt8).length →
                (scanFrom (([0xED, b1, b2] : List UInt8).take k) 0 false 0).nonchar
                  = false := by
              intro k hk
              have hk3 : k ≤ 3 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2
            have hbelow : ∀ x ∈ ([0xED, b1, b2] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([0xED, b1, b2] : List UInt8)).drop 1 = [b1, b2] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hcleanP : (scanFrom (([0xED, b1, b2] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step hstep hcleanP
            have hres := slice_of_char [0xED, b1, b2] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₃ b0 b1 b2 b' h0 h0' h1 h1' h2 h2' =>
            have hbsP : bs = [b0, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hge : (0xED : UInt8) ≤ b0 :=
              UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xEE) h0
            have hne : b0 ≠ (0xED : UInt8) := by
              intro hb
              rw [hb] at h0
              exact absurd h0 (by decide)
            have hlt : b0 < (0xF0 : UInt8) := UInt8.lt_of_le_of_lt h0' (by decide)
            have hb0lo : 0xE0 ≤ b0.toNat := by
              have h := le_toNat_of_le_lit (n := 0xEE) (by decide) h0
              omega
            have hb0hi : b0.toNat ≤ 0xEF := toNat_le_of_le_lit (n := 0xEF) (by decide) h0'
            have hb1lo : 0x80 ≤ b1.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h1
            have hb1hi : b1.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h1'
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hnc3 : IsNoncharacter (cp3 b0 b1 b2) = false := by
              rw [cp3_eq b0 b1 b2 hb0lo hb0hi hb1lo hb1hi hb2lo hb2hi]
              exact hnc_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                scanFrom (([b0, b1, b2] : List UInt8) ++ u) base f nc =
                  scanFrom u (base + ([b0, b1, b2] : List UInt8).length) f nc := by
              intro u base f nc
              rw [show (([b0, b1, b2] : List UInt8) ++ u) = b0 :: b1 :: b2 :: u from rfl]
              rw [scanFrom_three (t := u) hge hne hlt]
              simp [hnc3]
            have hpr := scanFrom_three_prefix_clean b0 b1 b2 0 0 hge hne hlt hnc3
            have hpre : ∀ k, k ≤ ([b0, b1, b2] : List UInt8).length →
                (scanFrom (([b0, b1, b2] : List UInt8).take k) 0 false 0).nonchar
                  = false := by
              intro k hk
              have hk3 : k ≤ 3 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2
            have hbelow : ∀ x ∈ ([b0, b1, b2] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([b0, b1, b2] : List UInt8)).drop 1 = [b1, b2] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hcleanP : (scanFrom (([b0, b1, b2] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step hstep hcleanP
            have hres := slice_of_char [b0, b1, b2] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @four₀ b1 b2 b3 b' h1 h1' h2 h2' h3 h3' =>
            have hbsP : bs = [0xF0, b1, b2, b3] ++ b'.data.toList :=
              literal_eq_cons_chain4 hbs.symm
            have hge : (0xED : UInt8) ≤ (0xF0 : UInt8) := by decide
            have hne : (0xF0 : UInt8) ≠ (0xED : UInt8) := by decide
            have hge3 : ¬ (0xF0 : UInt8) < (0xF0 : UInt8) := by decide
            have hlt : (0xF0 : UInt8) < (0xF5 : UInt8) := by decide
            have hb1lo : 0x80 ≤ b1.toNat :=
              Nat.le_trans (by decide : (0x80 : Nat) ≤ 0x90)
                (le_toNat_of_le_lit (n := 0x90) (by decide) h1)
            have hb1hi : b1.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h1'
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hb3lo : 0x80 ≤ b3.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h3
            have hb3hi : b3.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h3'
            have hcp : cp4 (0xF0 : UInt8) b1 b2 b3 =
                ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80)) := by
              rw [cp4_eq (0xF0 : UInt8) b1 b2 b3 (by decide) (by decide)
                hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              have hl : (0xF0 : UInt8).toNat = 0xF0 := by decide
              rw [hl]
              simp
            have hnc4 : IsNoncharacter (cp4 (0xF0 : UInt8) b1 b2 b3) = false := by
              rw [hcp]
              exact hnc_head
            have hsur4 : IsSurrogateCp (cp4 (0xF0 : UInt8) b1 b2 b3) = false := by
              rw [hcp]
              exact hsur_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                scanFrom (([0xF0, b1, b2, b3] : List UInt8) ++ u) base f nc =
                  scanFrom u (base + ([0xF0, b1, b2, b3] : List UInt8).length) f nc := by
              intro u base f nc
              rw [show (([0xF0, b1, b2, b3] : List UInt8) ++ u)
                  = (0xF0 : UInt8) :: b1 :: b2 :: b3 :: u from rfl]
              rw [scanFrom_four (b0 := (0xF0 : UInt8)) (t := u) hge hne hge3 hlt]
              simp [hnc4, hsur4]
            have hpr := scanFrom_four_prefix_clean (0xF0 : UInt8) b1 b2 b3 0 0
              hge hne hge3 hlt hsur4 hnc4
            have hpre : ∀ k, k ≤ ([0xF0, b1, b2, b3] : List UInt8).length →
                (scanFrom (([0xF0, b1, b2, b3] : List UInt8).take k) 0 false 0).nonchar
                  = false := by
              intro k hk
              have hk4 : k ≤ 4 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2.1
              · simpa using hpr.2.2.2
            have hbelow : ∀ x ∈ ([0xF0, b1, b2, b3] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([0xF0, b1, b2, b3] : List UInt8)).drop 1 = [b1, b2, b3] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
              · exact UInt8.lt_of_le_of_lt h3' (by decide)
            have hcleanP : (scanFrom (([0xF0, b1, b2, b3] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step hstep hcleanP
            have hres := slice_of_char [0xF0, b1, b2, b3] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @four₁ b0 b1 b2 b3 b' h0 h0' h1 h1' h2 h2' h3 h3' =>
            have hbsP : bs = [b0, b1, b2, b3] ++ b'.data.toList :=
              literal_eq_cons_chain4 hbs.symm
            have hge : (0xED : UInt8) ≤ b0 :=
              UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xF1) h0
            have hne : b0 ≠ (0xED : UInt8) := by
              intro hb
              rw [hb] at h0
              exact absurd h0 (by decide)
            have hge3 : ¬ b0 < (0xF0 : UInt8) :=
              UInt8.not_lt.mpr (UInt8.le_trans (by decide : (0xF0 : UInt8) ≤ 0xF1) h0)
            have hlt : b0 < (0xF5 : UInt8) := UInt8.lt_of_le_of_lt h0' (by decide)
            have hb0lo : 0xF0 ≤ b0.toNat := by
              have h := le_toNat_of_le_lit (n := 0xF1) (by decide) h0
              omega
            have hb0hi : b0.toNat ≤ 0xF4 := by
              have h := toNat_le_of_le_lit (n := 0xF3) (by decide) h0'
              omega
            have hb1lo : 0x80 ≤ b1.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h1
            have hb1hi : b1.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h1'
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hb3lo : 0x80 ≤ b3.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h3
            have hb3hi : b3.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h3'
            have hnc4 : IsNoncharacter (cp4 b0 b1 b2 b3) = false := by
              rw [cp4_eq b0 b1 b2 b3 hb0lo hb0hi hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              exact hnc_head
            have hsur4 : IsSurrogateCp (cp4 b0 b1 b2 b3) = false := by
              rw [cp4_eq b0 b1 b2 b3 hb0lo hb0hi hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              exact hsur_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                scanFrom (([b0, b1, b2, b3] : List UInt8) ++ u) base f nc =
                  scanFrom u (base + ([b0, b1, b2, b3] : List UInt8).length) f nc := by
              intro u base f nc
              rw [show (([b0, b1, b2, b3] : List UInt8) ++ u)
                  = b0 :: b1 :: b2 :: b3 :: u from rfl]
              rw [scanFrom_four (t := u) hge hne hge3 hlt]
              simp [hnc4, hsur4]
            have hpr := scanFrom_four_prefix_clean b0 b1 b2 b3 0 0
              hge hne hge3 hlt hsur4 hnc4
            have hpre : ∀ k, k ≤ ([b0, b1, b2, b3] : List UInt8).length →
                (scanFrom (([b0, b1, b2, b3] : List UInt8).take k) 0 false 0).nonchar
                  = false := by
              intro k hk
              have hk4 : k ≤ 4 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2.1
              · simpa using hpr.2.2.2
            have hbelow : ∀ x ∈ ([b0, b1, b2, b3] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([b0, b1, b2, b3] : List UInt8)).drop 1 = [b1, b2, b3] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
              · exact UInt8.lt_of_le_of_lt h3' (by decide)
            have hcleanP : (scanFrom (([b0, b1, b2, b3] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step hstep hcleanP
            have hres := slice_of_char [b0, b1, b2, b3] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k
        | @four₂ b1 b2 b3 b' h1 h1' h2 h2' h3 h3' =>
            have hbsP : bs = [0xF4, b1, b2, b3] ++ b'.data.toList :=
              literal_eq_cons_chain4 hbs.symm
            have hge : (0xED : UInt8) ≤ (0xF4 : UInt8) := by decide
            have hne : (0xF4 : UInt8) ≠ (0xED : UInt8) := by decide
            have hge3 : ¬ (0xF4 : UInt8) < (0xF0 : UInt8) := by decide
            have hlt : (0xF4 : UInt8) < (0xF5 : UInt8) := by decide
            have hb1lo : 0x80 ≤ b1.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h1
            have hb1hi : b1.toNat ≤ 0xBF :=
              Nat.le_trans (toNat_le_of_le_lit (n := 0x8F) (by decide) h1')
                (by decide : (0x8F : Nat) ≤ 0xBF)
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hb3lo : 0x80 ≤ b3.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h3
            have hb3hi : b3.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h3'
            have hcp : cp4 (0xF4 : UInt8) b1 b2 b3 =
                (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80)) := by
              rw [cp4_eq (0xF4 : UInt8) b1 b2 b3 (by decide) (by decide)
                hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              have hl : (0xF4 : UInt8).toNat = 0xF4 := by decide
              rw [hl]
            have hnc4 : IsNoncharacter (cp4 (0xF4 : UInt8) b1 b2 b3) = false := by
              rw [hcp]
              exact hnc_head
            have hsur4 : IsSurrogateCp (cp4 (0xF4 : UInt8) b1 b2 b3) = false := by
              rw [hcp]
              exact hsur_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                scanFrom (([0xF4, b1, b2, b3] : List UInt8) ++ u) base f nc =
                  scanFrom u (base + ([0xF4, b1, b2, b3] : List UInt8).length) f nc := by
              intro u base f nc
              rw [show (([0xF4, b1, b2, b3] : List UInt8) ++ u)
                  = (0xF4 : UInt8) :: b1 :: b2 :: b3 :: u from rfl]
              rw [scanFrom_four (b0 := (0xF4 : UInt8)) (t := u) hge hne hge3 hlt]
              simp [hnc4, hsur4]
            have hpr := scanFrom_four_prefix_clean (0xF4 : UInt8) b1 b2 b3 0 0
              hge hne hge3 hlt hsur4 hnc4
            have hpre : ∀ k, k ≤ ([0xF4, b1, b2, b3] : List UInt8).length →
                (scanFrom (([0xF4, b1, b2, b3] : List UInt8).take k) 0 false 0).nonchar
                  = false := by
              intro k hk
              have hk4 : k ≤ 4 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2.1
              · simpa using hpr.2.2.2
            have hbelow : ∀ x ∈ ([0xF4, b1, b2, b3] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([0xF4, b1, b2, b3] : List UInt8)).drop 1 = [b1, b2, b3] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
              · exact UInt8.lt_of_le_of_lt h3' (by decide)
            have hcleanP : (scanFrom (([0xF4, b1, b2, b3] : List UInt8) ++ b'.data.toList)
                0 false 0).nonchar = false := by
              rw [← hbsP]
              exact hclean
            have htail : (scanFrom (b'.data.toList) 0 false 0).nonchar = false :=
              tail_clean_of_step hstep hcleanP
            have hres := slice_of_char [0xF4, b1, b2, b3] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b') htail)
            intro i k
            rw [hbsP]
            exact hres i k

/-- **Claim 1, the scan level.**  A clean whole-document scan over a valid UTF-8
document leaves every raw slice free of a raw noncharacter. -/
theorem twBodyScan_slice_nonchar_false {bs : List UInt8}
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hclean : (twBodyScan bs).nonchar = false) :
    ∀ (i k : Nat), (twBodyScan ((bs.drop i).take k)).nonchar = false := by
  have h := slice_aux bs.length (ByteString.literal bs) (by simp)
    hutf8 bs rfl (by simpa [twBodyScan] using hclean)
  simpa [twBodyScan] using h

/-! ### The slice law at the surrogate bit

The same character induction, at the scan's other policy bit.  A valid text
holds no encoded surrogate, and the scan's candidate branches for a valid
character never report one: `0xED`'s valid second byte is `0x80..0x9F`, and a
strict four-byte code point is above `0xDFFF`.  The `found`/`nc`/base arguments
change the recorded offsets but not the surrogate bit, so the step equalities
below are at the surrogate projection. -/

/-- The scan's surrogate bit is independent of the recorded base, of the
`found` bit and of the `nc` sentinel. -/
theorem scanFrom_sur_irrel_aux : ∀ (n : Nat) (p : List UInt8), p.length ≤ n →
    ∀ (b1 b2 : Nat) (f1 f2 : Bool) (n1 n2 : Nat),
      (scanFrom p b1 f1 n1).surrogate = (scanFrom p b2 f2 n2).surrogate := by
  intro n
  induction n with
  | zero =>
      intro p hp b1 b2 f1 f2 n1 n2
      have hnil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [scanFrom_nil]
  | succ n ih =>
      intro p hp b1 b2 f1 f2 n1 n2
      cases p with
      | nil => simp [scanFrom_nil]
      | cons b0 t =>
          have ht : t.length ≤ n := by
            simp only [List.length_cons] at hp
            omega
          by_cases hlt : b0 < (0xED : UInt8)
          · rw [scanFrom_skip hlt, scanFrom_skip hlt]
            exact ih t ht (b1 + 1) (b2 + 1) f1 f2 n1 n2
          · by_cases hed : b0 = (0xED : UInt8)
            · subst hed
              cases t with
              | nil =>
                  have e1 : scanFrom [(0xED : UInt8)] b1 f1 n1 =
                      scanFrom [] (b1 + 3) f1 n1 := by
                    conv => lhs; rw [scanFrom.eq_def]
                    simp
                  have e2 : scanFrom [(0xED : UInt8)] b2 f2 n2 =
                      scanFrom [] (b2 + 3) f2 n2 := by
                    conv => lhs; rw [scanFrom.eq_def]
                    simp
                  simp [e1, e2, scanFrom_nil]
              | cons b1' t' =>
                  by_cases hsur : (0xA0 : UInt8) ≤ b1' ∧ b1' ≤ (0xBF : UInt8)
                  · simp [scanFrom_ed_sur hsur.1 hsur.2]
                  · rw [scanFrom_ed_nosur (fun hh => hsur hh),
                        scanFrom_ed_nosur (fun hh => hsur hh)]
                    have ht' : (t'.drop 1).length ≤ n := by
                      have h := ht
                      simp only [List.length_cons] at h
                      simp only [List.length_drop]
                      omega
                    exact ih (t'.drop 1) ht' (b1 + 3) (b2 + 3) f1 f2 n1 n2
            · have hge : (0xED : UInt8) ≤ b0 := UInt8.not_lt.mp hlt
              by_cases h3 : b0 < (0xF0 : UInt8)
              · by_cases hlen : t.length ≤ 1
                · simp [scanFrom_three_short b0 t b1 f1 n1 hge hed h3 hlen,
                    scanFrom_three_short b0 t b2 f2 n2 hge hed h3 hlen, scanFrom_nil]
                · have hlen2 : 1 < t.length := Nat.lt_of_not_le hlen
                  cases t with
                  | nil => simp at hlen2
                  | cons b1' t1 =>
                      cases t1 with
                      | nil => simp at hlen2
                      | cons b2' t2 =>
                          rw [scanFrom_three (t := t2) hge hed h3,
                            scanFrom_three (t := t2) hge hed h3]
                          have ht2 : t2.length ≤ n := by
                            simp only [List.length_cons] at hp
                            omega
                          by_cases hnc : IsNoncharacter (cp3 b0 b1' b2') = true
                          · simp only [if_pos hnc]
                            cases f1 with
                            | true =>
                                cases f2 with
                                | true => exact ih t2 ht2 (b1 + 3) (b2 + 3) true true n1 n2
                                | false => exact ih t2 ht2 (b1 + 3) (b2 + 3) true true n1 b2
                            | false =>
                                cases f2 with
                                | true => exact ih t2 ht2 (b1 + 3) (b2 + 3) true true b1 n2
                                | false => exact ih t2 ht2 (b1 + 3) (b2 + 3) true true b1 b2
                          · simp only [if_neg hnc]
                            exact ih t2 ht2 (b1 + 3) (b2 + 3) f1 f2 n1 n2
              · by_cases h4 : b0 < (0xF5 : UInt8)
                · by_cases hlen : t.length ≤ 2
                  · simp [scanFrom_four_short b0 t b1 f1 n1 hge hed h3 h4 hlen,
                      scanFrom_four_short b0 t b2 f2 n2 hge hed h3 h4 hlen, scanFrom_nil]
                  · have hlen2 : 2 < t.length := Nat.lt_of_not_le hlen
                    cases t with
                    | nil => simp at hlen2
                    | cons b1' t1 =>
                        cases t1 with
                        | nil => simp at hlen2
                        | cons b2' t2 =>
                            cases t2 with
                            | nil => simp at hlen2
                            | cons b3' t3 =>
                                rw [scanFrom_four (t := t3) hge hed h3 h4,
                                  scanFrom_four (t := t3) hge hed h3 h4]
                                have ht3 : t3.length ≤ n := by
                                  simp only [List.length_cons] at hp
                                  omega
                                by_cases hsur : IsSurrogateCp (cp4 b0 b1' b2' b3') = true
                                · simp [if_pos hsur]
                                · simp only [if_neg hsur]
                                  by_cases hnc : IsNoncharacter (cp4 b0 b1' b2' b3') = true
                                  · simp only [if_pos hnc]
                                    cases f1 with
                                    | true =>
                                        cases f2 with
                                        | true => exact ih t3 ht3 (b1 + 4) (b2 + 4) true true n1 n2
                                        | false => exact ih t3 ht3 (b1 + 4) (b2 + 4) true true n1 b2
                                    | false =>
                                        cases f2 with
                                        | true => exact ih t3 ht3 (b1 + 4) (b2 + 4) true true b1 n2
                                        | false => exact ih t3 ht3 (b1 + 4) (b2 + 4) true true b1 b2
                                  · simp only [if_neg hnc]
                                    exact ih t3 ht3 (b1 + 4) (b2 + 4) f1 f2 n1 n2
                · have h5 : (0xF5 : UInt8) ≤ b0 := UInt8.not_lt.mp h4
                  rw [scanFrom_five h5, scanFrom_five h5]
                  exact ih t ht (b1 + 1) (b2 + 1) f1 f2 n1 n2

/-- The scan's surrogate bit is independent of the recorded base, of the
`found` bit and of the `nc` sentinel. -/
theorem scanFrom_sur_irrel (p : List UInt8) :
    ∀ (b1 b2 : Nat) (f1 f2 : Bool) (n1 n2 : Nat),
      (scanFrom p b1 f1 n1).surrogate = (scanFrom p b2 f2 n2).surrogate :=
  scanFrom_sur_irrel_aux p.length p (Nat.le_refl _)

/-- A scan started over bytes all below `0xED` reports no surrogate. -/
theorem scanFrom_all_lt_ed_sur_clean (p : List UInt8) (base : Nat) (nc : Nat)
    (h : ∀ b ∈ p, b < (0xED : UInt8)) :
    (scanFrom p base false nc).surrogate = false := by
  have h1 := scanFrom_skip_all p h [] base false nc
  simp only [List.append_nil] at h1
  simp only [h1, scanFrom_nil]

theorem scanFrom_skip_run_sur_clean_aux : ∀ (a : List UInt8),
    (∀ b ∈ a, b < (0xED : UInt8)) →
    ∀ (p : List UInt8) (base : Nat) (nc : Nat),
      (scanFrom p (base + a.length) false nc).surrogate = false →
      (scanFrom (a ++ p) base false nc).surrogate = false
  | [], _, p, base, nc, h => by simpa using h
  | b :: a, ha, p, base, nc, h => by
      have hb : b < (0xED : UInt8) := ha b (by simp)
      have htail : ∀ x ∈ a, x < (0xED : UInt8) := fun x hx => ha x (by simp [hx])
      rw [List.cons_append, scanFrom_skip hb]
      apply scanFrom_skip_run_sur_clean_aux a htail p (base + 1) nc
      rw [show base + 1 + a.length = base + (b :: a).length from by
        simp only [List.length_cons]
        omega]
      exact h

/-- A prefix of an `0xED`-free byte run may be skipped at the surrogate bit. -/
theorem scanFrom_skip_run_sur_clean {a p : List UInt8} {base : Nat} {nc : Nat}
    (ha : ∀ b ∈ a, b < (0xED : UInt8))
    (h : (scanFrom p (base + a.length) false nc).surrogate = false) :
    (scanFrom (a ++ p) base false nc).surrogate = false :=
  scanFrom_skip_run_sur_clean_aux a ha p base nc h

/-- The three-byte branch's surrogate bit is the tail's. -/
theorem scanFrom_three_sur_step {b0 b1 b2 : UInt8} {u : List UInt8} {base : Nat}
    {f : Bool} {nc : Nat}
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ (0xED : UInt8))
    (hlt : b0 < (0xF0 : UInt8)) :
    (scanFrom (b0 :: b1 :: b2 :: u) base f nc).surrogate =
      (scanFrom u (base + 3) f nc).surrogate := by
  rw [scanFrom_three (t := u) hge hne hlt]
  by_cases hnc : IsNoncharacter (cp3 b0 b1 b2) = true
  · rw [if_pos hnc]
    cases f with
    | true => rfl
    | false => exact scanFrom_sur_irrel u (base + 3) (base + 3) true false base nc
  · rw [if_neg hnc]

/-- The four-byte branch's surrogate bit is the tail's, given the code point is
not a surrogate. -/
theorem scanFrom_four_sur_step {b0 b1 b2 b3 : UInt8} {u : List UInt8} {base : Nat}
    {f : Bool} {nc : Nat}
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ (0xED : UInt8))
    (hge3 : ¬ b0 < (0xF0 : UInt8)) (hlt : b0 < (0xF5 : UInt8))
    (hsur : IsSurrogateCp (cp4 b0 b1 b2 b3) = false) :
    (scanFrom (b0 :: b1 :: b2 :: b3 :: u) base f nc).surrogate =
      (scanFrom u (base + 4) f nc).surrogate := by
  rw [scanFrom_four (t := u) hge hne hge3 hlt]
  rw [if_neg (by rw [hsur]; simp)]
  by_cases hnc : IsNoncharacter (cp4 b0 b1 b2 b3) = true
  · rw [if_pos hnc]
    cases f with
    | true => rfl
    | false => exact scanFrom_sur_irrel u (base + 4) (base + 4) true false base nc
  · rw [if_neg hnc]

theorem scanFrom_ed_prefix_sur_clean (b1 b2 : UInt8) (base nc : Nat)
    (h1' : b1 ≤ (0x9F : UInt8)) :
    (scanFrom [(0xED : UInt8)] base false nc).surrogate = false ∧
    (scanFrom [(0xED : UInt8), b1] base false nc).surrogate = false ∧
    (scanFrom [(0xED : UInt8), b1, b2] base false nc).surrogate = false := by
  have hnosur : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)) := by
    intro hc
    have hlt : b1 < (0xA0 : UInt8) := UInt8.lt_of_le_of_lt h1' (by decide)
    exact absurd hc.1 (UInt8.not_le.mpr hlt)
  refine ⟨?_, ?_, ?_⟩
  · conv => lhs; rw [scanFrom.eq_def]
    simp [scanFrom_nil]
  · rw [scanFrom_ed_nosur (t := []) hnosur]
    simp [scanFrom_nil]
  · rw [scanFrom_ed_nosur (t := [b2]) hnosur]
    simp [scanFrom_nil]

theorem scanFrom_three_prefix_sur_clean (b0 b1 b2 : UInt8) (base nc : Nat)
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ (0xED : UInt8))
    (hlt : b0 < (0xF0 : UInt8)) :
    (scanFrom [b0] base false nc).surrogate = false ∧
    (scanFrom [b0, b1] base false nc).surrogate = false ∧
    (scanFrom [b0, b1, b2] base false nc).surrogate = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scanFrom_three_short b0 [] base false nc hge hne hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_three_short b0 [b1] base false nc hge hne hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_three (t := []) hge hne hlt]
    by_cases hnc : IsNoncharacter (cp3 b0 b1 b2) = true
    · rw [if_pos hnc]
      simp [scanFrom_nil]
    · rw [if_neg hnc]
      simp [scanFrom_nil]

theorem scanFrom_four_prefix_sur_clean (b0 b1 b2 b3 : UInt8) (base nc : Nat)
    (hge : (0xED : UInt8) ≤ b0) (hne : b0 ≠ (0xED : UInt8))
    (hge3 : ¬ b0 < (0xF0 : UInt8)) (hlt : b0 < (0xF5 : UInt8))
    (hsur : IsSurrogateCp (cp4 b0 b1 b2 b3) = false) :
    (scanFrom [b0] base false nc).surrogate = false ∧
    (scanFrom [b0, b1] base false nc).surrogate = false ∧
    (scanFrom [b0, b1, b2] base false nc).surrogate = false ∧
    (scanFrom [b0, b1, b2, b3] base false nc).surrogate = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scanFrom_four_short b0 [] base false nc hge hne hge3 hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_four_short b0 [b1] base false nc hge hne hge3 hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_four_short b0 [b1, b2] base false nc hge hne hge3 hlt (by simp)]
    simp [scanFrom_nil]
  · rw [scanFrom_four (t := []) hge hne hge3 hlt]
    rw [if_neg (by rw [hsur]; simp)]
    by_cases hnc : IsNoncharacter (cp4 b0 b1 b2 b3) = true
    · rw [if_pos hnc]
      simp [scanFrom_nil]
    · rw [if_neg hnc]
      simp [scanFrom_nil]

theorem slice_of_char_sur (p t : List UInt8)
    (hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
      (scanFrom (p ++ u) base f nc).surrogate = (scanFrom u (base + p.length) f nc).surrogate)
    (hpre : ∀ k, k ≤ p.length → (scanFrom (p.take k) 0 false 0).surrogate = false)
    (hbelow : ∀ b ∈ p.drop 1, b < (0xED : UInt8))
    (ih : ∀ i k, (scanFrom ((t.drop i).take k) 0 false 0).surrogate = false) :
    ∀ i k, (scanFrom (((p ++ t).drop i).take k) 0 false 0).surrogate = false := by
  intro i k
  by_cases hi : i = 0
  · subst hi
    rw [List.drop_zero]
    by_cases hk : k ≤ p.length
    · rw [List.take_append_of_le_length hk]
      exact hpre k hk
    · have hk' : p.length < k := Nat.lt_of_not_le hk
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk')]
      rw [hstep (t.take (k - p.length)) 0 false 0]
      rw [Nat.zero_add]
      have hal := scanFrom_sur_irrel (t.take (k - p.length)) p.length 0 false false 0 0
      rw [hal]
      simpa using ih 0 (k - p.length)
  · have hi1 : 1 ≤ i := by omega
    by_cases hlt : i < p.length
    · rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)]
      by_cases hk : k ≤ (p.drop i).length
      · rw [List.take_append_of_le_length hk]
        exact scanFrom_all_lt_ed_sur_clean ((p.drop i).take k) 0 0
          (fun b hb => below_ed_of_suffix hbelow i hi1 b (List.mem_of_mem_take hb))
      · have hk' : (p.drop i).length < k := Nat.lt_of_not_le hk
        rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk')]
        apply scanFrom_skip_run_sur_clean
          (a := p.drop i) (p := t.take (k - (p.drop i).length)) (base := 0) (nc := 0)
        · intro b hb
          exact below_ed_of_suffix hbelow i hi1 b hb
        · rw [Nat.zero_add]
          have hal := scanFrom_sur_irrel (t.take (k - (p.drop i).length))
            (p.drop i).length 0 false false 0 0
          rw [hal]
          have hlen : (p.drop i).length = p.length - i := List.length_drop
          rw [hlen]
          simpa using ih 0 (k - (p.length - i))
    · have hge : p.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
      exact ih (i - p.length) k

theorem slice_of_below_ed_sur (p t : List UInt8)
    (hp : ∀ b ∈ p, b < (0xED : UInt8))
    (ih : ∀ i k, (scanFrom ((t.drop i).take k) 0 false 0).surrogate = false) :
    ∀ i k, (scanFrom (((p ++ t).drop i).take k) 0 false 0).surrogate = false := by
  apply slice_of_char_sur p t
  · intro u base f nc
    simp only [scanFrom_skip_all p hp u base f nc]
  · intro k _
    exact scanFrom_all_lt_ed_sur_clean (p.take k) 0 0
      (fun b hb => hp b (List.mem_of_mem_take hb))
  · intro b hb
    exact hp b (List.mem_of_mem_drop hb)
  · exact ih

theorem slice_sur_aux : ∀ (n : Nat) (b : Bytes), b.data.toList.length ≤ n →
    Utf8Chars b →
    ∀ (bs : List UInt8), b = ByteString.literal bs →
      ∀ i k, (scanFrom ((bs.drop i).take k) 0 false 0).surrogate = false := by
  intro n
  induction n with
  | zero =>
      intro b hlen hutf8 bs hbs
      have hbd : b.data.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : b = ByteString.empty := ByteString.eq_empty_of_data_toList hbd
      have h' : ByteString.empty = ByteString.literal bs := by
        rw [hb] at hbs
        exact hbs
      have hbsnil : bs = [] := by
        have h2 : ByteString.literal ([] : List UInt8) = ByteString.literal bs := h'
        exact (literal_inj h2).symm
      subst hbsnil
      intro i k
      simp [scanFrom_nil]
  | succ n ih =>
      intro b hlen hutf8 bs hbs
      rcases utf8Spans_cases hutf8 with hemp | ⟨b', c, hchar, hsp⟩
      · have hb : b = ByteString.empty := hemp.symm
        have h' : ByteString.empty = ByteString.literal bs := by
          rw [hb] at hbs
          exact hbs
        have hbsnil : bs = [] := by
          have h2 : ByteString.literal ([] : List UInt8) = ByteString.literal bs := h'
          exact (literal_inj h2).symm
        subst hbsnil
        intro i k
        simp [scanFrom_nil]
      · obtain ⟨cps, hread, hscalar⟩ :=
          escapeCodePoints_of_utf8Chars (hbs ▸ Utf8Spans.char hchar hsp)
        rw [ByteString.data_toList_literal] at hread
        have hdec2 : decodeHead bs = some (c, b'.data.toList) := by
          have h := decodeHead_of_utf8Char hchar
          rw [hbs, ByteString.data_toList_literal] at h
          exact h
        have hmem_c : c ∈ cps := by
          have hmap := escapeCodePoints_eq_map_of_decodeHead hdec2
          rw [hread] at hmap
          cases htail : escapeCodePoints (b'.data.toList) with
          | none => simp [htail] at hmap
          | some cps' =>
              simp [htail] at hmap
              rw [hmap]
              exact List.mem_cons_self
        have hns_all : ¬ HasSurrogate cps := by
          rintro ⟨x, hx, hsur⟩
          exact (hscalar x hx).2 (isSurrogateCp_iff x |>.mp hsur)
        have hsur_head : IsSurrogateCp c = false := by
          cases hv : IsSurrogateCp c with
          | false => rfl
          | true => exact absurd ⟨c, hmem_c, hv⟩ hns_all
        have hlen_lt : b'.data.toList.length < b.data.toList.length :=
          decodeHead_length_lt (decodeHead_of_utf8Char hchar)
        cases hchar with
        | @one b0 b' hb0 =>
            have hbsP : bs = [b0] ++ b'.data.toList := literal_eq_cons_chain1 hbs.symm
            have hp : ∀ x ∈ ([b0] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              rw [List.mem_singleton] at hx
              rw [hx]
              exact UInt8.lt_trans hb0 (by decide)
            have hres := slice_of_below_ed_sur [b0] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @two b0 b1 b' h0 h0' h1 h1' =>
            have hbsP : bs = [b0, b1] ++ b'.data.toList := literal_eq_cons_chain2 hbs.symm
            have hp : ∀ x ∈ ([b0, b1] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl
              · exact UInt8.lt_of_le_of_lt h0' (by decide)
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
            have hres := slice_of_below_ed_sur [b0, b1] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₀ b1 b2 b' h1 h1' h2 h2' =>
            have hbsP : bs = [0xE0, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hp : ∀ x ∈ ([0xE0, b1, b2] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact (by decide : (0xE0 : UInt8) < 0xED)
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hres := slice_of_below_ed_sur [0xE0, b1, b2] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₁ b0 b1 b2 b' h0 h0' h1 h1' h2 h2' =>
            have hbsP : bs = [b0, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hp : ∀ x ∈ ([b0, b1, b2] : List UInt8), x < (0xED : UInt8) := by
              intro x hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h0' (by decide)
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hres := slice_of_below_ed_sur [b0, b1, b2] (b'.data.toList) hp
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₂ b1 b2 b' h1 h1' h2 h2' =>
            have hbsP : bs = [0xED, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hnosur : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)) := by
              intro hc
              have hlt : b1 < (0xA0 : UInt8) := UInt8.lt_of_le_of_lt h1' (by decide)
              exact absurd hc.1 (UInt8.not_le.mpr hlt)
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                (scanFrom (([0xED, b1, b2] : List UInt8) ++ u) base f nc).surrogate =
                  (scanFrom u (base + ([0xED, b1, b2] : List UInt8).length) f nc).surrogate := by
              intro u base f nc
              rw [show (([0xED, b1, b2] : List UInt8) ++ u)
                  = (0xED : UInt8) :: b1 :: b2 :: u from rfl]
              rw [scanFrom_ed_nosur (t := b2 :: u) hnosur]
              simp
            have hpr := scanFrom_ed_prefix_sur_clean b1 b2 0 0 h1'
            have hpre : ∀ k, k ≤ ([0xED, b1, b2] : List UInt8).length →
                (scanFrom (([0xED, b1, b2] : List UInt8).take k) 0 false 0).surrogate
                  = false := by
              intro k hk
              have hk3 : k ≤ 3 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2
            have hbelow : ∀ x ∈ ([0xED, b1, b2] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([0xED, b1, b2] : List UInt8)).drop 1 = [b1, b2] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hres := slice_of_char_sur [0xED, b1, b2] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @three₃ b0 b1 b2 b' h0 h0' h1 h1' h2 h2' =>
            have hbsP : bs = [b0, b1, b2] ++ b'.data.toList :=
              literal_eq_cons_chain3 hbs.symm
            have hge : (0xED : UInt8) ≤ b0 :=
              UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xEE) h0
            have hne : b0 ≠ (0xED : UInt8) := by
              intro hb
              rw [hb] at h0
              exact absurd h0 (by decide)
            have hlt : b0 < (0xF0 : UInt8) := UInt8.lt_of_le_of_lt h0' (by decide)
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                (scanFrom (([b0, b1, b2] : List UInt8) ++ u) base f nc).surrogate =
                  (scanFrom u (base + ([b0, b1, b2] : List UInt8).length) f nc).surrogate := by
              intro u base f nc
              rw [show (([b0, b1, b2] : List UInt8) ++ u) = b0 :: b1 :: b2 :: u from rfl]
              simpa using scanFrom_three_sur_step (u := u) (base := base) (f := f) (nc := nc)
                hge hne hlt
            have hpr := scanFrom_three_prefix_sur_clean b0 b1 b2 0 0 hge hne hlt
            have hpre : ∀ k, k ≤ ([b0, b1, b2] : List UInt8).length →
                (scanFrom (([b0, b1, b2] : List UInt8).take k) 0 false 0).surrogate
                  = false := by
              intro k hk
              have hk3 : k ≤ 3 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2
            have hbelow : ∀ x ∈ ([b0, b1, b2] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([b0, b1, b2] : List UInt8)).drop 1 = [b1, b2] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
            have hres := slice_of_char_sur [b0, b1, b2] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @four₀ b1 b2 b3 b' h1 h1' h2 h2' h3 h3' =>
            have hbsP : bs = [0xF0, b1, b2, b3] ++ b'.data.toList :=
              literal_eq_cons_chain4 hbs.symm
            have hge : (0xED : UInt8) ≤ (0xF0 : UInt8) := by decide
            have hne : (0xF0 : UInt8) ≠ (0xED : UInt8) := by decide
            have hge3 : ¬ (0xF0 : UInt8) < (0xF0 : UInt8) := by decide
            have hlt : (0xF0 : UInt8) < (0xF5 : UInt8) := by decide
            have hb1lo : 0x80 ≤ b1.toNat :=
              Nat.le_trans (by decide : (0x80 : Nat) ≤ 0x90)
                (le_toNat_of_le_lit (n := 0x90) (by decide) h1)
            have hb1hi : b1.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h1'
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hb3lo : 0x80 ≤ b3.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h3
            have hb3hi : b3.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h3'
            have hcp : cp4 (0xF0 : UInt8) b1 b2 b3 =
                ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80)) := by
              rw [cp4_eq (0xF0 : UInt8) b1 b2 b3 (by decide) (by decide)
                hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              have hl : (0xF0 : UInt8).toNat = 0xF0 := by decide
              rw [hl]
              simp
            have hsur4 : IsSurrogateCp (cp4 (0xF0 : UInt8) b1 b2 b3) = false := by
              rw [hcp]
              exact hsur_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                (scanFrom (([0xF0, b1, b2, b3] : List UInt8) ++ u) base f nc).surrogate =
                  (scanFrom u (base + ([0xF0, b1, b2, b3] : List UInt8).length) f nc).surrogate := by
              intro u base f nc
              rw [show (([0xF0, b1, b2, b3] : List UInt8) ++ u)
                  = (0xF0 : UInt8) :: b1 :: b2 :: b3 :: u from rfl]
              simpa using scanFrom_four_sur_step (u := u) (base := base) (f := f) (nc := nc)
                hge hne hge3 hlt hsur4
            have hpr := scanFrom_four_prefix_sur_clean (0xF0 : UInt8) b1 b2 b3 0 0
              hge hne hge3 hlt hsur4
            have hpre : ∀ k, k ≤ ([0xF0, b1, b2, b3] : List UInt8).length →
                (scanFrom (([0xF0, b1, b2, b3] : List UInt8).take k) 0 false 0).surrogate
                  = false := by
              intro k hk
              have hk4 : k ≤ 4 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2.1
              · simpa using hpr.2.2.2
            have hbelow : ∀ x ∈ ([0xF0, b1, b2, b3] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([0xF0, b1, b2, b3] : List UInt8)).drop 1 = [b1, b2, b3] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
              · exact UInt8.lt_of_le_of_lt h3' (by decide)
            have hres := slice_of_char_sur [0xF0, b1, b2, b3] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @four₁ b0 b1 b2 b3 b' h0 h0' h1 h1' h2 h2' h3 h3' =>
            have hbsP : bs = [b0, b1, b2, b3] ++ b'.data.toList :=
              literal_eq_cons_chain4 hbs.symm
            have hge : (0xED : UInt8) ≤ b0 :=
              UInt8.le_trans (by decide : (0xED : UInt8) ≤ 0xF1) h0
            have hne : b0 ≠ (0xED : UInt8) := by
              intro hb
              rw [hb] at h0
              exact absurd h0 (by decide)
            have hge3 : ¬ b0 < (0xF0 : UInt8) :=
              UInt8.not_lt.mpr (UInt8.le_trans (by decide : (0xF0 : UInt8) ≤ 0xF1) h0)
            have hlt : b0 < (0xF5 : UInt8) := UInt8.lt_of_le_of_lt h0' (by decide)
            have hb0lo : 0xF0 ≤ b0.toNat := by
              have h := le_toNat_of_le_lit (n := 0xF1) (by decide) h0
              omega
            have hb0hi : b0.toNat ≤ 0xF4 := by
              have h := toNat_le_of_le_lit (n := 0xF3) (by decide) h0'
              omega
            have hb1lo : 0x80 ≤ b1.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h1
            have hb1hi : b1.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h1'
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hb3lo : 0x80 ≤ b3.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h3
            have hb3hi : b3.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h3'
            have hsur4 : IsSurrogateCp (cp4 b0 b1 b2 b3) = false := by
              rw [cp4_eq b0 b1 b2 b3 hb0lo hb0hi hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              exact hsur_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                (scanFrom (([b0, b1, b2, b3] : List UInt8) ++ u) base f nc).surrogate =
                  (scanFrom u (base + ([b0, b1, b2, b3] : List UInt8).length) f nc).surrogate := by
              intro u base f nc
              rw [show (([b0, b1, b2, b3] : List UInt8) ++ u)
                  = b0 :: b1 :: b2 :: b3 :: u from rfl]
              simpa using scanFrom_four_sur_step (u := u) (base := base) (f := f) (nc := nc)
                hge hne hge3 hlt hsur4
            have hpr := scanFrom_four_prefix_sur_clean b0 b1 b2 b3 0 0
              hge hne hge3 hlt hsur4
            have hpre : ∀ k, k ≤ ([b0, b1, b2, b3] : List UInt8).length →
                (scanFrom (([b0, b1, b2, b3] : List UInt8).take k) 0 false 0).surrogate
                  = false := by
              intro k hk
              have hk4 : k ≤ 4 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2.1
              · simpa using hpr.2.2.2
            have hbelow : ∀ x ∈ ([b0, b1, b2, b3] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([b0, b1, b2, b3] : List UInt8)).drop 1 = [b1, b2, b3] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
              · exact UInt8.lt_of_le_of_lt h3' (by decide)
            have hres := slice_of_char_sur [b0, b1, b2, b3] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k
        | @four₂ b1 b2 b3 b' h1 h1' h2 h2' h3 h3' =>
            have hbsP : bs = [0xF4, b1, b2, b3] ++ b'.data.toList :=
              literal_eq_cons_chain4 hbs.symm
            have hge : (0xED : UInt8) ≤ (0xF4 : UInt8) := by decide
            have hne : (0xF4 : UInt8) ≠ (0xED : UInt8) := by decide
            have hge3 : ¬ (0xF4 : UInt8) < (0xF0 : UInt8) := by decide
            have hlt : (0xF4 : UInt8) < (0xF5 : UInt8) := by decide
            have hb1lo : 0x80 ≤ b1.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h1
            have hb1hi : b1.toNat ≤ 0xBF :=
              Nat.le_trans (toNat_le_of_le_lit (n := 0x8F) (by decide) h1')
                (by decide : (0x8F : Nat) ≤ 0xBF)
            have hb2lo : 0x80 ≤ b2.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h2
            have hb2hi : b2.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h2'
            have hb3lo : 0x80 ≤ b3.toNat := le_toNat_of_le_lit (n := 0x80) (by decide) h3
            have hb3hi : b3.toNat ≤ 0xBF := toNat_le_of_le_lit (n := 0xBF) (by decide) h3'
            have hcp : cp4 (0xF4 : UInt8) b1 b2 b3 =
                (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                  (b3.toNat - 0x80)) := by
              rw [cp4_eq (0xF4 : UInt8) b1 b2 b3 (by decide) (by decide)
                hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi]
              have hl : (0xF4 : UInt8).toNat = 0xF4 := by decide
              rw [hl]
            have hsur4 : IsSurrogateCp (cp4 (0xF4 : UInt8) b1 b2 b3) = false := by
              rw [hcp]
              exact hsur_head
            have hstep : ∀ (u : List UInt8) (base : Nat) (f : Bool) (nc : Nat),
                (scanFrom (([0xF4, b1, b2, b3] : List UInt8) ++ u) base f nc).surrogate =
                  (scanFrom u (base + ([0xF4, b1, b2, b3] : List UInt8).length) f nc).surrogate := by
              intro u base f nc
              rw [show (([0xF4, b1, b2, b3] : List UInt8) ++ u)
                  = (0xF4 : UInt8) :: b1 :: b2 :: b3 :: u from rfl]
              simpa using scanFrom_four_sur_step (u := u) (base := base) (f := f) (nc := nc)
                hge hne hge3 hlt hsur4
            have hpr := scanFrom_four_prefix_sur_clean (0xF4 : UInt8) b1 b2 b3 0 0
              hge hne hge3 hlt hsur4
            have hpre : ∀ k, k ≤ ([0xF4, b1, b2, b3] : List UInt8).length →
                (scanFrom (([0xF4, b1, b2, b3] : List UInt8).take k) 0 false 0).surrogate
                  = false := by
              intro k hk
              have hk4 : k ≤ 4 := by simpa using hk
              have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk0 with rfl | rfl | rfl | rfl | rfl
              · simp [scanFrom_nil]
              · simpa using hpr.1
              · simpa using hpr.2.1
              · simpa using hpr.2.2.1
              · simpa using hpr.2.2.2
            have hbelow : ∀ x ∈ ([0xF4, b1, b2, b3] : List UInt8).drop 1,
                x < (0xED : UInt8) := by
              intro x hx
              have hd : (([0xF4, b1, b2, b3] : List UInt8)).drop 1 = [b1, b2, b3] := rfl
              rw [hd] at hx
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact UInt8.lt_of_le_of_lt h1' (by decide)
              · exact UInt8.lt_of_le_of_lt h2' (by decide)
              · exact UInt8.lt_of_le_of_lt h3' (by decide)
            have hres := slice_of_char_sur [0xF4, b1, b2, b3] (b'.data.toList) hstep hpre hbelow
              (ih b' (by omega) hsp (b'.data.toList) (ByteString.literal_data_toList b'))
            intro i k
            rw [hbsP]
            exact hres i k

/-- **The surrogate slice law.**  No raw slice of a valid document reports a
surrogate. -/
theorem twBodyScan_slice_sur_false {bs : List UInt8}
    (hutf8 : Utf8Chars (ByteString.literal bs)) :
    ∀ (i k : Nat), (twBodyScan ((bs.drop i).take k)).surrogate = false := by
  have h := slice_sur_aux bs.length (ByteString.literal bs) (by simp)
    hutf8 bs rfl
  simpa [twBodyScan] using h

/-! ### The counterexample the gate excludes

The slice law is false without the gate, and the witness pins why the gate is a
hypothesis rather than decoration.  `[0xF0, 0xF0, 0x9F, 0xBF, 0xBE]` is not a
valid RFC 3629 text; the transcription reads its first four bytes as U+307FF (not
a noncharacter) and steps to the last byte, while the suffix from byte 1 reads as
U+1FFFE, a noncharacter. -/

#guard (twBodyScan [0xF0, 0xF0, 0x9F, 0xBF, 0xBE]).nonchar = false
#guard (twBodyScan [0xF0, 0x9F, 0xBF, 0xBE]).nonchar = true
#guard kUtf8Verdict [0xF0, 0xF0, 0x9F, 0xBF, 0xBE] = false

/-- info: 'LeanLLVM.Refinement.scanFrom_nonchar_base_irrel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanFrom_nonchar_base_irrel
/-- info: 'LeanLLVM.Refinement.scanFrom_all_lt_ed_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanFrom_all_lt_ed_clean
/-- info: 'LeanLLVM.Refinement.scanFrom_skip_run_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanFrom_skip_run_clean
/-- info: 'LeanLLVM.Refinement.twBodyScan_sur_false_of_utf8Chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twBodyScan_sur_false_of_utf8Chars
/-- info: 'LeanLLVM.Refinement.twBodyScan_clean_iff_noNonchar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twBodyScan_clean_iff_noNonchar
/-- info: 'LeanLLVM.Refinement.twBodyScan_slice_nonchar_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twBodyScan_slice_nonchar_false
/-- info: 'LeanLLVM.Refinement.twBodyScan_slice_sur_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twBodyScan_slice_sur_false

end LeanLLVM.Refinement
