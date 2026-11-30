/-
The segment half of the validate-only body sentence.

`JsonTapeValidate` reduces the body sentence to `RawSegmentsClean bs 0 []`: if the
body's raw bytes read as policy-clean code points, then the validator accepts
exactly when the expander decodes the body and the decoded form is policy-clean
(`bodyObligation_of_rawSegments`).  Its step from the whole body to the segments the
decode copies is `SegmentPremise`:

    RawSegmentsClean bs 0 [] → BodyRawClean bs.

This module proves it for every byte list.

The only input the step needs is that each position the walk stops at is a **lane
byte** — a control byte or a backslash — and that an escape's source bytes are
ASCII.  Both are ASCII, and no multi-byte character consumes an ASCII byte: a
`decodeHead` step of two or more bytes consists of a lead byte and continuation
bytes in `0x80..0xBF`.  That is the boundary lemma:

* `decodeHead_decompose` — a successful head read is its lead plus a tail of at most
  three continuation bytes, and the prefix holding just those bytes reads back as
  the same code point with nothing left;
* `escapeCodePoints_split_ascii` — an ASCII byte is a character boundary: the
  reading of the list splits into the code points before it and the reading from
  it.  No prefix of a reading can end inside a character, which is what makes each
  raw copy a readable segment;
* `escapeAt_source_ascii` — the bytes an escape consumes are the backslash, `u`
  and the four hex digits, or a second such escape, all below `0x80`;
* `escapeCodePoints_drop_ascii_run` — dropping a run of ASCII bytes drops the same
  number of code points;
* `rawSegments_clean` — induction over `Spaced` (the spacing `JsonEscapeSteps`
  proves for a body's own position list, `escapePositionsFrom_spaced`) shows every
  raw copy of the walk reads, and reads only code points of the body's reading.

Nothing here is a producer statement: the premise `RawSegmentsClean bs 0 []` is
still supplied by the stages, and the two stage facts are named at the end of the
module.

`docs/json-validate-only-obligation.md` records what remains for adoption: a Lean
statement and refinement of the sink's source-body scan (`tw_body_scan`) and the
document-level UTF-8 gate's transfer to a string body's span, plus the C refinement
`flatValidateBody_refines` of `flat_validate_body`.
-/
import LeanLLVM.JSON.Refinement.JsonEscapeSteps
import LeanLLVM.JSON.Refinement.JsonTapeValidate

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec

set_option autoImplicit false
set_option maxRecDepth 8000

/-! ### A lane byte is ASCII, and a non-control lane is a backslash -/

theorem isEscapeLane_lt {st : ClassState} {b : UInt8}
    (h : IsEscapeLane st b = true) : b < 0x80 := by
  unfold IsEscapeLane at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hc | hb
  · have hle : b ≤ (0x1F : UInt8) := of_decide_eq_true hc
    rw [UInt8.le_iff_toNat_le] at hle
    rw [UInt8.lt_iff_toNat_lt]
    simp only [UInt8.toNat_ofNat] at hle ⊢
    omega
  · rw [Bool.and_eq_true] at hb
    have heq : b = (0x5C : UInt8) := of_decide_eq_true hb.1
    rw [heq]
    decide

theorem isEscapeLane_backslash {st : ClassState} {b : UInt8}
    (h : IsEscapeLane st b = true) (hctl : IsControlB b = false) : b = 0x5C := by
  unfold IsEscapeLane at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hc | hb
  · rw [hc] at hctl
    simp at hctl
  · rw [Bool.and_eq_true] at hb
    exact of_decide_eq_true hb.1

theorem simpleEscape_lt {c b : UInt8} (h : simpleEscape c = some b) : c < 0x80 := by
  rcases simpleEscape_literal h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem hexDigit_lt {d : UInt8} {v : Nat} (h : hexDigit d = some v) : d < 0x80 := by
  have hb := hexDigit_bounds h
  rw [UInt8.lt_iff_toNat_lt]
  simp only [UInt8.toNat_ofNat]
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem le_of_isUtf8Tail {b : UInt8} (h : IsUtf8Tail b = true) : (0x80 : UInt8) ≤ b := by
  rw [isUtf8Tail_iff] at h
  rw [UInt8.le_iff_toNat_le]
  have h80 : (0x80 : UInt8).toNat = 0x80 := by decide
  rw [h80]
  exact h.1

/-! ### The bytes a head read consumes -/

/-- A successful head read is its lead byte followed by at most three continuation
bytes, each at least `0x80`.  The prefix holding just those bytes reads back as the
same code point, with nothing left over. -/
theorem decodeHead_decompose {bs : List UInt8} {c : Nat} {rest : List UInt8}
    (h : decodeHead bs = some (c, rest)) :
    ∃ b0 pre, bs = b0 :: pre ++ rest ∧ pre.length ≤ 3 ∧
      (∀ (j : Nat) (x : UInt8), pre[j]? = some x → 0x80 ≤ x) ∧
      decodeHead (b0 :: pre) = some (c, []) := by
  rcases bs with _ | ⟨b0, t⟩
  · simp [decodeHead] at h
  · by_cases h0 : b0 < 0x80
    · have hd : decodeHead (b0 :: t) = some (b0.toNat, t) := by
        simp [decodeHead, h0]
      rw [hd] at h
      obtain ⟨hc, hr⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨b0, [], ?_, by simp, by simp, ?_⟩
      · rw [hr]; simp
      · rw [← hc]
        simp [decodeHead, h0]
    · by_cases h1 : b0 < 0xC2
      · simp [decodeHead, h0, h1] at h
      · by_cases h2 : b0 < 0xE0
        · rcases t with _ | ⟨b1, t1⟩
          · simp [decodeHead, h0, h1, h2] at h
          · by_cases ht : IsUtf8Tail b1 = true
            · have hd : decodeHead (b0 :: b1 :: t1) =
                  some ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80), t1) := by
                simp [decodeHead, h0, h1, h2, ht]
              rw [hd] at h
              obtain ⟨hc, hr⟩ := Prod.mk.inj (Option.some.inj h)
              refine ⟨b0, [b1], ?_, by simp, ?_, ?_⟩
              · rw [hr]; rfl
              · intro j x hx
                have hj : j = 0 := by
                  have := lt_length_of_getElem?_eq_some hx
                  simp at this
                  omega
                subst hj
                rw [List.getElem?_cons_zero] at hx
                obtain rfl := Option.some.inj hx
                exact le_of_isUtf8Tail ht
              · rw [← hc]
                simp [decodeHead, h0, h1, h2, ht]
            · simp [decodeHead, h0, h1, h2, ht] at h
        · by_cases h3 : b0 < 0xF0
          · rcases t with _ | ⟨b1, t1⟩
            · simp [decodeHead, h0, h1, h2, h3] at h
            · rcases t1 with _ | ⟨b2, t2⟩
              · simp [decodeHead, h0, h1, h2, h3] at h
              · by_cases ht : (IsUtf8Tail b1 && IsUtf8Tail b2) = true
                · have hb1 : IsUtf8Tail b1 = true := (Bool.and_eq_true .. |>.mp ht).1
                  have hb2 : IsUtf8Tail b2 = true := (Bool.and_eq_true .. |>.mp ht).2
                  have hd : decodeHead (b0 :: b1 :: b2 :: t2) =
                      some ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                        (b2.toNat - 0x80), t2) := by
                    simp [decodeHead, h0, h1, h2, h3, ht]
                  rw [hd] at h
                  obtain ⟨hc, hr⟩ := Prod.mk.inj (Option.some.inj h)
                  refine ⟨b0, [b1, b2], ?_, by simp, ?_, ?_⟩
                  · rw [hr]; rfl
                  · intro j x hx
                    have hj : j = 0 ∨ j = 1 := by
                      have := lt_length_of_getElem?_eq_some hx
                      simp at this
                      omega
                    rcases hj with rfl | rfl
                    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.some.injEq] at hx; subst hx
                      exact le_of_isUtf8Tail hb1
                    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.some.injEq] at hx; subst hx
                      exact le_of_isUtf8Tail hb2
                  · rw [← hc]
                    simp [decodeHead, h0, h1, h2, h3, ht]
                · simp [decodeHead, h0, h1, h2, h3, ht] at h
          · by_cases h4 : b0 < 0xF5
            · rcases t with _ | ⟨b1, t1⟩
              · simp [decodeHead, h0, h1, h2, h3, h4] at h
              · rcases t1 with _ | ⟨b2, t2⟩
                · simp [decodeHead, h0, h1, h2, h3, h4] at h
                · rcases t2 with _ | ⟨b3, t3⟩
                  · simp [decodeHead, h0, h1, h2, h3, h4] at h
                  · by_cases ht : (IsUtf8Tail b1 && IsUtf8Tail b2 && IsUtf8Tail b3) = true
                    · have hb12 : (IsUtf8Tail b1 && IsUtf8Tail b2) = true :=
                        (Bool.and_eq_true .. |>.mp ht).1
                      have hb3 : IsUtf8Tail b3 = true := (Bool.and_eq_true .. |>.mp ht).2
                      have hb1 : IsUtf8Tail b1 = true := (Bool.and_eq_true .. |>.mp hb12).1
                      have hb2 : IsUtf8Tail b2 = true := (Bool.and_eq_true .. |>.mp hb12).2
                      have hd : decodeHead (b0 :: b1 :: b2 :: b3 :: t3) =
                          some ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80), t3) := by
                        simp [decodeHead, h0, h1, h2, h3, h4, ht]
                      rw [hd] at h
                      obtain ⟨hc, hr⟩ := Prod.mk.inj (Option.some.inj h)
                      refine ⟨b0, [b1, b2, b3], ?_, by simp, ?_, ?_⟩
                      · rw [hr]; rfl
                      · intro j x hx
                        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
                          have := lt_length_of_getElem?_eq_some hx
                          simp at this
                          omega
                        rcases hj with rfl | rfl | rfl
                        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                            Option.some.injEq] at hx; subst hx
                          exact le_of_isUtf8Tail hb1
                        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                            Option.some.injEq] at hx; subst hx
                          exact le_of_isUtf8Tail hb2
                        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                            Option.some.injEq] at hx; subst hx
                          exact le_of_isUtf8Tail hb3
                      · rw [← hc]
                        simp [decodeHead, h0, h1, h2, h3, h4, ht]
                    · simp [decodeHead, h0, h1, h2, h3, h4, ht] at h
            · simp [decodeHead, h0, h1, h2, h3, h4] at h

/-! ### An ASCII byte is a character boundary -/

/-- The reading of a byte list splits at an ASCII byte: the code points before it,
then the reading from it.  Each part reads, and their concatenation is the whole
reading.  This is the boundary lemma the raw copies need: a segment that begins and
ends at ASCII bytes reads. -/
theorem escapeCodePoints_split_ascii (bs : List UInt8) (cps : List Nat) (k : Nat)
    (b : UInt8) (hread : escapeCodePoints bs = some cps) (hk : bs[k]? = some b)
    (hb : b < 0x80) :
    ∃ a c, cps = a ++ c ∧ escapeCodePoints (bs.take k) = some a ∧
      escapeCodePoints (bs.drop k) = some c := by
  have main : ∀ n, ∀ (bs : List UInt8) (cps : List Nat) (k : Nat) (b : UInt8),
      bs.length = n → escapeCodePoints bs = some cps → bs[k]? = some b → b < 0x80 →
      ∃ a c, cps = a ++ c ∧ escapeCodePoints (bs.take k) = some a ∧
        escapeCodePoints (bs.drop k) = some c := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro bs cps k b hlen hread hk hb
      match bs, k with
      | [], _ => simp at hk
      | b0 :: t, 0 =>
          exact ⟨[], cps, by simp, by simp [escapeCodePoints, escapeCodePointsGo],
            by simpa using hread⟩
      | b0 :: t, k' + 1 =>
          have hk' : (b0 :: t)[k' + 1]? = some b := hk
          cases hdec : decodeHead (b0 :: t) with
          | none =>
              exfalso
              have hgo : escapeCodePointsGo (t.length + 1 + 1) (b0 :: t) [] = none := by
                rw [escapeCodePointsGo_cons, hdec]
              unfold escapeCodePoints at hread
              simp only [List.length_cons] at hread
              rw [hgo] at hread
              simp at hread
          | some p =>
              obtain ⟨c, rest⟩ := p
              obtain ⟨a0, pre, hbs, hprelen, hpre, hdhead⟩ := decodeHead_decompose hdec
              obtain ⟨rfl, ht_eq⟩ : b0 = a0 ∧ t = pre ++ rest := by
                simpa using hbs
              have hrest_lt : rest.length < (b0 :: t).length := decodeHead_length_lt hdec
              have hbs2 : (b0 :: pre) ++ rest = b0 :: t := by
                rw [List.cons_append, ht_eq]
              have hk2 : ((b0 :: pre) ++ rest)[k' + 1]? = some b := by
                rw [hbs2]
                exact hk'
              rw [List.getElem?_append] at hk2
              have hmem : ∃ j, rest[j]? = some b ∧ k' + 1 = j + (pre.length + 1) := by
                by_cases hlt : k' + 1 < (b0 :: pre).length
                · rw [if_pos hlt] at hk2
                  simp only [List.length_cons] at hlt
                  rw [List.getElem?_cons_succ] at hk2
                  have hge : (0x80 : UInt8) ≤ b := hpre k' b hk2
                  have hgeNat : (0x80 : UInt8).toNat ≤ b.toNat := UInt8.le_iff_toNat_le.mp hge
                  have hbNat : b.toNat < (0x80 : UInt8).toNat := UInt8.lt_iff_toNat_lt.mp hb
                  simp only [UInt8.toNat_ofNat] at hgeNat hbNat
                  omega
                · rw [if_neg hlt] at hk2
                  simp only [List.length_cons] at hk2 hlt ⊢
                  exact ⟨k' + 1 - (pre.length + 1), hk2, by omega⟩
              obtain ⟨j, hrest_j, hk_eq⟩ := hmem
              have hmap := escapeCodePoints_eq_map_of_decodeHead hdec
              rw [hmap] at hread
              cases hr : escapeCodePoints rest with
              | none => simp [hr] at hread
              | some cps' =>
                  rw [hr] at hread
                  simp only [Option.map_some] at hread
                  obtain hread' := Option.some.inj hread
                  change c :: cps' = cps at hread'
                  obtain ⟨a', c', hcps', htake', hdrop'⟩ :=
                    ih rest.length (by omega) rest cps' j b rfl hr hrest_j hb
                  have hpre_read : escapeCodePoints (b0 :: pre) = some [c] := by
                    rw [escapeCodePoints_eq_map_of_decodeHead hdhead]
                    simp [escapeCodePoints, escapeCodePointsGo]
                  have htakeL : (b0 :: t).take (pre.length + 1) = b0 :: pre := by
                    rw [ht_eq, List.take_succ_cons, List.take_left]
                  have hdropL : (b0 :: t).drop (pre.length + 1) = rest := by
                    rw [ht_eq, List.drop_succ_cons, List.drop_left]
                  refine ⟨c :: a', c', ?_, ?_, ?_⟩
                  · rw [← hread', hcps']
                    simp
                  · have htake_eq : (b0 :: t).take (k' + 1) =
                        (b0 :: pre) ++ rest.take j := by
                      have h1 : k' + 1 = (pre.length + 1) + j := by omega
                      rw [h1, List.take_add, htakeL, hdropL]
                    rw [htake_eq, escapeCodePoints_append hpre_read htake']
                    simp
                  · have hdrop_eq : (b0 :: t).drop (k' + 1) = rest.drop j := by
                      have h1 : k' + 1 = j + (pre.length + 1) := hk_eq
                      rw [h1, Nat.add_comm j (pre.length + 1), ← List.drop_drop, hdropL]
                    rw [hdrop_eq, hdrop']
  exact main bs.length bs cps k b rfl hread hk hb

/-! ### An escape's source bytes are ASCII -/

/-- The bytes an escape at `q` consumes — a backslash, its two-character form or
`u` and four hex digits, or a joined pair's twelve bytes — are all below `0x80`, so
the escape ends on a character boundary and the next copy starts at one. -/
theorem escapeAt_source_ascii {bs : List UInt8} {q adv : Nat} {bytes : List UInt8}
    (h : escapeAt bs q = some (bytes, adv)) (hq : bs[q]? = some 0x5C) :
    ∀ j, j < adv → ∃ b, bs[q + j]? = some b ∧ b < 0x80 := by
  rcases escapeAt_cases h with ⟨c1, b1, h1, hs, _, hadv⟩
    | ⟨cp, h1, hx, _, _, hadv⟩
    | ⟨cp, cp', a, h1, hx, ht, _, hadv⟩
  · subst hadv
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨0x5C, hq, by decide⟩
    · exact ⟨c1, h1, simpleEscape_lt hs⟩
  · subst hadv
    obtain ⟨d0, d1, d2, d3, v0, v1, v2, v3, h0, h1', h2', h3', g0, g1, g2, g3⟩ :=
      hex4_bytes hx
    intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0x5C, hq, by decide⟩
    · exact ⟨0x75, h1, by decide⟩
    · exact ⟨d0, h0, hexDigit_lt g0⟩
    · exact ⟨d1, h1', hexDigit_lt g1⟩
    · exact ⟨d2, h2', hexDigit_lt g2⟩
    · exact ⟨d3, h3', hexDigit_lt g3⟩
  · have ha12 : a = 12 := surrogateTail_snd ht
    subst ha12
    subst hadv
    obtain ⟨h6, h7, lo, hy⟩ := surrogateTail_bytes ht
    obtain ⟨d0, d1, d2, d3, v0, v1, v2, v3, h0, h1', h2', h3', g0, g1, g2, g3⟩ :=
      hex4_bytes hx
    obtain ⟨e0, e1, e2, e3, w0, w1, w2, w3, k0, k1, k2, k3, m0, m1, m2, m3⟩ :=
      hex4_bytes hy
    intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0x5C, hq, by decide⟩
    · exact ⟨0x75, h1, by decide⟩
    · exact ⟨d0, h0, hexDigit_lt g0⟩
    · exact ⟨d1, h1', hexDigit_lt g1⟩
    · exact ⟨d2, h2', hexDigit_lt g2⟩
    · exact ⟨d3, h3', hexDigit_lt g3⟩
    · exact ⟨0x5C, h6, by decide⟩
    · exact ⟨0x75, h7, by decide⟩
    · exact ⟨e0, k0, hexDigit_lt m0⟩
    · exact ⟨e1, k1, hexDigit_lt m1⟩
    · exact ⟨e2, k2, hexDigit_lt m2⟩
    · exact ⟨e3, k3, hexDigit_lt m3⟩

/-! ### Dropping a run of ASCII bytes -/

theorem decodeHead_ascii {b : UInt8} {t : List UInt8} (h : b < 0x80) :
    decodeHead (b :: t) = some (b.toNat, t) := by
  simp [decodeHead, h]

/-- Dropping `n` ASCII bytes drops the same number of code points: the reading of
the suffix is the reading of the whole with that prefix removed. -/
theorem escapeCodePoints_drop_ascii_run (x : List UInt8) (ci : List Nat) (n : Nat)
    (hread : escapeCodePoints x = some ci)
    (hbytes : ∀ j, j < n → ∃ b, x[j]? = some b ∧ b < 0x80) :
    ∃ as ci', ci = as ++ ci' ∧ as.length = n ∧
      escapeCodePoints (x.drop n) = some ci' := by
  induction n generalizing x ci with
  | zero =>
      exact ⟨[], ci, by simp, by simp, by simpa using hread⟩
  | succ n ih =>
      obtain ⟨b, hb0, hblt⟩ := hbytes 0 (by omega)
      cases x with
      | nil => simp at hb0
      | cons b' t =>
          have hb0' : b' = b := by simpa using hb0
          have hblt' : b' < 0x80 := by rw [hb0']; exact hblt
          have hdec : decodeHead (b' :: t) = some (b'.toNat, t) := decodeHead_ascii hblt'
          have hmap := escapeCodePoints_eq_map_of_decodeHead hdec
          rw [hmap] at hread
          cases hr : escapeCodePoints t with
          | none => simp [hr] at hread
          | some ci0 =>
              rw [hr] at hread
              simp only [Option.map_some] at hread
              obtain hci := Option.some.inj hread
              change b'.toNat :: ci0 = ci at hci
              obtain ⟨as, ci', hci0, hlen, hdrop⟩ :=
                ih t ci0 hr (by
                  intro j hj
                  obtain ⟨b2, hb2, hl⟩ := hbytes (j + 1) (by omega)
                  exact ⟨b2, by simpa using hb2, hl⟩)
              refine ⟨b'.toNat :: as, ci', ?_, ?_, ?_⟩
              · rw [← hci, hci0]
                rfl
              · simp [hlen]
              · simpa using hdrop

/-! ### Every raw copy reads -/

/-- Every raw copy the walk makes reads, and each of its code points is one of the
reading it was cut from.  The induction is over `Spaced`, which pins the cursor to
the position list: a copy ends at the next position, and a position is a lane byte,
hence ASCII, hence a character boundary. -/
theorem rawSegments_clean (bs : List UInt8) :
    ∀ {i : Nat} {ps : List Nat}, Spaced bs i ps →
      (∀ q ∈ ps, ∃ b, bs[q]? = some b ∧
        IsEscapeLane (classCarryAt bs ⟨true, false⟩ q) b = true) →
      (∃ ci, escapeCodePoints (bs.drop i) = some ci ∧ AllClean ci) →
      ∀ s ∈ rawSegments bs i ps, ∃ sc, escapeCodePoints s = some sc ∧ AllClean sc := by
  intro i ps hsp
  induction hsp with
  | nil i =>
      intro _ hread s hs
      simp only [rawSegments, List.mem_singleton] at hs
      subst hs
      exact hread
  | control i q qs b hiq hb hctl =>
      intro _ _ s hs
      have hqlen : ¬ bs.length ≤ q := by
        have := lt_length_of_getElem?_eq_some hb
        omega
      simp [rawSegments, hqlen, hb, hctl] at hs
  | refuse i q qs hiq hlt href =>
      intro _ _ s hs
      have hqlen : ¬ bs.length ≤ q := by omega
      have hbq : bs[q]? = some bs[q] := List.getElem?_eq_getElem hlt
      cases hctl : IsControlB bs[q] with
      | true => simp [rawSegments, hqlen, hbq, hctl] at hs
      | false => simp [rawSegments, hqlen, hbq, hctl, href] at hs
  | step i q qs adv bytes b hiq hb hctl hesc hlen hadv ihsp ih =>
      intro hlane hread s hs
      have hqlen : ¬ bs.length ≤ q := by
        have := lt_length_of_getElem?_eq_some hb
        omega
      obtain ⟨b', hb', hlane'⟩ := hlane q (by simp)
      have hbEq : b = b' := by
        rw [hb] at hb'
        exact Option.some.inj hb'
      subst hbEq
      have hb5C : b = 0x5C := isEscapeLane_backslash hlane' hctl
      have hbAscii : b < 0x80 := isEscapeLane_lt hlane'
      have hs'' : s = (bs.drop i).take (q - i) ∨
          s ∈ rawSegments bs (q + adv) (if adv = 12 then qs.drop 1 else qs) := by
        simpa [rawSegments, hqlen, hb, hctl, hesc] using hs
      obtain ⟨ci, hxread, hciClean⟩ := hread
      have hxidx : (bs.drop i)[q - i]? = some b := by
        rw [List.getElem?_drop, show i + (q - i) = q from by omega]
        exact hb
      obtain ⟨a, c, hci_eq, htake', hdrop'⟩ :=
        escapeCodePoints_split_ascii (bs.drop i) ci (q - i) b hxread hxidx hbAscii
      have hparts : AllClean a ∧ AllClean c :=
        allClean_append.mp (by rw [← hci_eq]; exact hciClean)
      have hdropEq : (bs.drop i).drop (q - i) = bs.drop q := by
        rw [List.drop_drop, show i + (q - i) = q from by omega]
      have hqread : escapeCodePoints (bs.drop q) = some c := by
        rw [← hdropEq]
        exact hdrop'
      have hq5C : bs[q]? = some 0x5C := by rw [hb5C] at hb; exact hb
      obtain ⟨as, ci', hc_eq, haslen, hci'read⟩ :=
        escapeCodePoints_drop_ascii_run (bs.drop q) c adv hqread (by
          intro j hj
          obtain ⟨b2, hbj, hlt2⟩ := escapeAt_source_ascii hesc hq5C j hj
          exact ⟨b2, by rw [List.getElem?_drop]; exact hbj, hlt2⟩)
      have hclean' : AllClean ci' := by
        have hcClean : AllClean c := hparts.2
        rw [hc_eq] at hcClean
        exact (allClean_append.mp hcClean).2
      have hqadv : (bs.drop q).drop adv = bs.drop (q + adv) := by
        rw [List.drop_drop]
      have hread' : ∃ ci, escapeCodePoints (bs.drop (q + adv)) = some ci ∧ AllClean ci :=
        ⟨ci', by rw [← hqadv]; exact hci'read, hclean'⟩
      have hlane' : ∀ q' ∈ (if adv = 12 then qs.drop 1 else qs),
          ∃ b', bs[q']? = some b' ∧
            IsEscapeLane (classCarryAt bs ⟨true, false⟩ q') b' = true := by
        intro q' hq'
        apply hlane q'
        by_cases h12 : adv = 12
        · rw [if_pos h12] at hq'
          exact List.mem_cons_of_mem q (List.mem_of_mem_drop hq')
        · rw [if_neg h12] at hq'
          exact List.mem_cons_of_mem q hq'
      rcases hs'' with rfl | hs'
      · exact ⟨a, htake', hparts.1⟩
      · exact ih hlane' hread' s hs'

/-- **The segment half of the body sentence.**  If the body reads as policy-clean
code points, then the raw segments the decode copies at the body's own escape
positions read as policy-clean code points.  The bridge is the boundary lemma: the
positions are lane bytes, a lane byte is ASCII, and no character consumes an ASCII
byte. -/
theorem segmentPremise (bs : List UInt8) : SegmentPremise bs := by
  intro h
  obtain ⟨cps, hread, hclean⟩ := h bs (by simp [rawSegments])
  have hsp : Spaced bs 0 (bodyPositions bs) := escapePositionsFrom_spaced bs
  have hlane : ∀ q ∈ bodyPositions bs, ∃ b, bs[q]? = some b ∧
      IsEscapeLane (classCarryAt bs ⟨true, false⟩ q) b = true := by
    intro q hq
    exact escapePositionsFrom_mem.mp hq
  unfold BodyRawClean RawSegmentsClean
  exact rawSegments_clean bs hsp hlane ⟨cps, hread, hclean⟩

/-- **The body sentence at the whole body's reading.**  The segment half supplies
`BodyRawClean` from `RawSegmentsClean bs 0 []`, and `bodyObligation_of_rawSegments`
turns that into the validator/expander/policy equivalence. -/
theorem bodySentence_of_wholeReading (bs : List UInt8)
    (h : RawSegmentsClean bs 0 []) :
    validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out :=
  bodyObligation_of_rawSegments bs (segmentPremise bs h)

/-- **The stage premise, assembled.**  The UTF-8 gate at the body's bytes and the
source scan's noncharacter refusal are the only two inputs left: together they give
`RawSegmentsClean` at the whole body (`rawSegmentsClean_nil_of_gates`), and the
segment half carries it to the segments the decode copies. -/
theorem bodyRawClean_of_gates (bs : List UInt8)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hnonchar : ∀ cps, escapeCodePoints bs = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false) :
    BodyRawClean bs :=
  segmentPremise bs (rawSegmentsClean_nil_of_gates bs hutf8 hnonchar)

/-- **The body sentence from the two stage facts.**  The validator/expander/policy
equivalence needs nothing beyond the body's UTF-8 validity and the source scan's
noncharacter refusal. -/
theorem bodySentence_of_gates (bs : List UInt8)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hnonchar : ∀ cps, escapeCodePoints bs = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false) :
    validatePositions bs (bodyPositions bs) = .ok ↔
      ∃ out k, escapeDecode bs (bodyPositions bs) = .decoded out k ∧
        DecodedBodyClean out :=
  bodySentence_of_wholeReading bs (rawSegmentsClean_nil_of_gates bs hutf8 hnonchar)

/-! ### What the stage facts still owe

`segmentPremise` closes the gap between the whole body's reading and the segments
the decode copies; `bodySentence_of_gates` is the assembled form, and its two
hypotheses are exactly the stage facts below.  One C refinement remains after them.

* **The source-body scan (`tw_body_scan`).**  `rawSegmentsClean_nil_of_gates`
  takes the scan's verdict as the hypothesis

      ∀ cps, escapeCodePoints bs = some cps → ∀ c ∈ cps, IsNoncharacter c = false,

  and nothing in the Lean vocabulary states the scan itself.  What is needed is a
  specification of the scan over a raw byte span — it refuses a noncharacter, and
  the surrogate encodings `ED A0..BF` — and the refinement of the kernel loop
  (`kernel/json/tape_bodyscan.h`) to it, so that a successful scan on the body's
  source span yields that hypothesis.  The scan is over the *source* span and must
  not be replaced by a scan of the decoded form: the decoded form does not exist in
  the validate-only arm.

* **The document's UTF-8 gate at the body's span.**  `Utf8Chars (ByteString.literal
  bs)` for a body `bs` is a projection of the document-level gate onto the span the
  tape records.  Both ends of a string body are the quotes the scan met, which are
  ASCII, so the span ends on character boundaries and the document's validity
  restricts to the body's; `escapeCodePoints_of_utf8Chars` then reads it as scalars.
  No theorem states that projection yet.

* **`flatValidateBody_refines`.**  The pinned IR fixture and the steps theorem for
  `flat_validate_body` (`docs/json-validate-only-obligation.md` §5) are unchanged by
  this module: the specification half of the validator's acceptance is now proved
  end to end at `RawSegmentsClean`, which `rawSegmentsClean_nil_of_gates` and
  `segmentPremise` supply as `BodyRawClean`, and which
  `bodyObligation_of_rawSegments` turns into the body sentence.
-/

/-- info: 'LeanLLVM.Refinement.segmentPremise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segmentPremise

/-- info: 'LeanLLVM.Refinement.bodySentence_of_wholeReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodySentence_of_wholeReading

/-- info: 'LeanLLVM.Refinement.bodyRawClean_of_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodyRawClean_of_gates

/-- info: 'LeanLLVM.Refinement.bodySentence_of_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodySentence_of_gates

end LeanLLVM.Refinement
