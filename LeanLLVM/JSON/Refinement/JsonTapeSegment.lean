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

`docs/json-validate-only-obligation.md` records what remains for adoption: the C
refinement `flatValidateBody_refines` of `flat_validate_body`, with the source-body
scan's model and its verdicts in `JsonTapeBodyScan` at the named lane semantics.  The document-level
UTF-8 gate's transfer to a string body's span is proved at the end of this module
(`utf8Chars_of_stringAt_span`, `bodySentence_at_span`).
-/
import LeanLLVM.JSON.Refinement.JsonEscapeSteps
import LeanLLVM.JSON.Refinement.JsonTapeValidate
import LeanLLVM.JSON.Tape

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

/-! ### The document's gate at the tape's string span

The body sentence consumes `Utf8Chars` of the *body*.  The pipeline's gate is
`Utf8Chars` of the *document*, and the tape records a string as the span from its
opening quote to one past its closing quote.  The section carries the gate's
per-character facts onto the body between those two quotes, then derives the body
sentence from them.

The boundary is the transport lemma (`Utf8Spans` across an ASCII byte, which the
projection note in `JsonTapeWalkRefine` names).  A character's bytes after its lead are continuations
(`0x80..0xBF`) and a multi-byte lead is at least `0xC2`, so an ASCII byte is a
one-byte character.  Hence a complete text splits at every ASCII byte: the prefix
before it and the suffix after it are complete texts.  Both string quotes are
`0x22`, so the body is one such split inside the span the tape records.
-/

/-- A character's own bytes, split from the string it begins and the tail after it.
`p` is the character, `p ++ d` is that character with a different tail, no byte of
`p` after the first is below `0x80`, and a multi-byte `p` has a lead of at least
`0xC2`.  Every clause is read off the constructor that built the character. -/
theorem utf8Char_prefix {b r : Bytes} {c : Nat} (h : Utf8Char b c r) :
    ∃ p, b = p ++ r ∧
      (∀ d, Utf8Char (p ++ d) c d) ∧
      (p.length = 1 ∨ (∃ y, p[0]? = some y ∧ 0xC2 ≤ y)) ∧
      (∀ (j : Nat) (y : UInt8), 1 ≤ j → j < p.length → p[j]? = some y → 0x80 ≤ y) := by
  cases h with
  | one hx =>
      rename_i b0
      refine ⟨b0 +: ByteString.empty, ?_, ?_, Or.inl (by rw [ByteString.length_cons, ByteString.length_empty]), ?_⟩
      · rw [ByteString.cons_append, ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.empty_append]
        exact Utf8Char.one hx
      · intro j y hj hjlt _
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        omega
  | two h0 h0' h1 h1' =>
      rename_i b0 b1
      refine ⟨b0 +: b1 +: ByteString.empty, ?_, ?_, Or.inr ⟨b0, ?_, h0⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]
        exact Utf8Char.two h0 h0' h1 h1'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj1 : j = 1 := by omega
        subst hj1
        have hget' : (b0 +: b1 +: ByteString.empty)[0 + 1]? = some y := hget
        rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
        exact (Option.some.inj hget') ▸ h1
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      refine ⟨0xE0 +: b1 +: b2 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨0xE0, ?_, by decide⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
        exact Utf8Char.three₀ h1 h1' h2 h2'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl
        · have hget' : (0xE0 +: b1 +: b2 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸
            (UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xA0) h1)
        · have hget' : (0xE0 +: b1 +: b2 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      refine ⟨b0 +: b1 +: b2 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨b0, ?_, UInt8.le_trans (by decide : (0xC2 : UInt8) ≤ 0xE1) h0⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
        exact Utf8Char.three₁ h0 h0' h1 h1' h2 h2'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl
        · have hget' : (b0 +: b1 +: b2 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h1
        · have hget' : (b0 +: b1 +: b2 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      refine ⟨0xED +: b1 +: b2 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨0xED, ?_, by decide⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
        exact Utf8Char.three₂ h1 h1' h2 h2'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl
        · have hget' : (0xED +: b1 +: b2 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h1
        · have hget' : (0xED +: b1 +: b2 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      refine ⟨b0 +: b1 +: b2 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨b0, ?_, UInt8.le_trans (by decide : (0xC2 : UInt8) ≤ 0xEE) h0⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.empty_append]
        exact Utf8Char.three₃ h0 h0' h1 h1' h2 h2'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl
        · have hget' : (b0 +: b1 +: b2 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h1
        · have hget' : (b0 +: b1 +: b2 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      refine ⟨0xF0 +: b1 +: b2 +: b3 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨0xF0, ?_, by decide⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]
        exact Utf8Char.four₀ h1 h1' h2 h2' h3 h3'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj123 with rfl | rfl | rfl
        · have hget' : (0xF0 +: b1 +: b2 +: b3 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸
            (UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0x90) h1)
        · have hget' : (0xF0 +: b1 +: b2 +: b3 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
        · have hget' : (0xF0 +: b1 +: b2 +: b3 +: ByteString.empty)[2 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h3
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i b0 b1 b2 b3
      refine ⟨b0 +: b1 +: b2 +: b3 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨b0, ?_, UInt8.le_trans (by decide : (0xC2 : UInt8) ≤ 0xF1) h0⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]
        exact Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj123 with rfl | rfl | rfl
        · have hget' : (b0 +: b1 +: b2 +: b3 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h1
        · have hget' : (b0 +: b1 +: b2 +: b3 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
        · have hget' : (b0 +: b1 +: b2 +: b3 +: ByteString.empty)[2 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h3
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      refine ⟨0xF4 +: b1 +: b2 +: b3 +: ByteString.empty, ?_, ?_,
        Or.inr ⟨0xF4, ?_, by decide⟩, ?_⟩
      · rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]
      · intro d
        rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
          ByteString.cons_append, ByteString.empty_append]
        exact Utf8Char.four₂ h1 h1' h2 h2' h3 h3'
      · rw [ByteString.getElem?_cons_zero]
      · intro j y hj hjlt hget
        simp only [ByteString.length_cons, ByteString.length_empty] at hjlt
        have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj123 with rfl | rfl | rfl
        · have hget' : (0xF4 +: b1 +: b2 +: b3 +: ByteString.empty)[0 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h1
        · have hget' : (0xF4 +: b1 +: b2 +: b3 +: ByteString.empty)[1 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h2
        · have hget' : (0xF4 +: b1 +: b2 +: b3 +: ByteString.empty)[2 + 1]? = some y := hget
          rw [ByteString.getElem?_cons_succ, ByteString.getElem?_cons_succ,
            ByteString.getElem?_cons_succ, ByteString.getElem?_cons_zero] at hget'
          exact (Option.some.inj hget') ▸ h3

/-- `List.take_append` over the carrier: splitting a take at a prefix. -/
theorem take_append_of_le_length {a b : Bytes} {n : Nat} (h : a.length ≤ n) :
    (a ++ b).take n = a ++ b.take (n - a.length) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_append, ByteString.toList_append,
    ByteString.toList_take, List.take_append, List.take_of_length_le (by simpa using h)]
  simp

/-- `List.drop_append_of_le_length` over the carrier. -/
theorem drop_append_of_le_length {a b : Bytes} {n : Nat} (h : a.length ≤ n) :
    (a ++ b).drop n = b.drop (n - a.length) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, ByteString.toList_append, ByteString.toList_drop,
    List.drop_append, List.drop_eq_nil_of_le (by simpa using h), List.nil_append]
  simp

/-- **An ASCII byte is a character boundary in a complete text.**  The prefix before
it and the suffix after it are complete texts.  A multi-byte character's bytes after
its lead are continuations (`0x80..0xBF`) and its lead is at least `0xC2`, so an
ASCII byte cannot lie inside one; the character it begins is one byte long. -/
theorem utf8Chars_split_ascii_aux :
    ∀ (n : Nat) (b : Bytes), b.length ≤ n → Utf8Chars b →
      ∀ (k : Nat) (x : UInt8), b[k]? = some x → x < 0x80 →
        Utf8Chars (b.take k) ∧ Utf8Chars (b.drop (k + 1)) := by
  intro n
  induction n with
  | zero =>
      intro b hb h k x hk hx
      have hlen : b.length = 0 := by omega
      have hb0 : b = ByteString.empty := by
        apply ByteString.eq_of_toList_eq
        rw [ByteString.toList_empty]
        exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hb0
      simp at hk
  | succ n ih =>
      intro b hb h k x hk hx
      rcases utf8Spans_cases h with hnil | ⟨b', c, hchar, hsp⟩
      · have hb0 : b = ByteString.empty := hnil.symm
        subst hb0
        simp at hk
      · obtain ⟨p, hb_eq, hchar', hsingle, hinner⟩ := utf8Char_prefix hchar
        have hplen : 1 ≤ p.length := by
          rcases hsingle with h1 | ⟨y, hy, -⟩
          · omega
          · obtain ⟨hlt, -⟩ := ByteString.getElem?_eq_some_iff.mp hy
            omega
        have hblen : b'.length < b.length := by
          rw [hb_eq, ByteString.length_append]
          omega
        have hb' : b'.length ≤ n := by omega
        have ihb := ih b' hb' hsp
        rw [hb_eq] at hk ⊢
        rcases k with _ | k'
        · refine ⟨?_, ?_⟩
          · rw [ByteString.take_zero]
            exact Utf8Spans.nil ByteString.empty
          · rw [ByteString.getElem?_append] at hk
            rw [if_pos (by have h : p.size = p.length := rfl; omega)] at hk
            rcases hsingle with hp1 | ⟨y, hy0, hyc⟩
            · rw [show (0 + 1 : Nat) = p.length from hp1.symm, ByteString.drop_left]
              simpa [Utf8Chars] using hsp
            · exfalso
              rw [hy0] at hk
              have hxy : y = x := Option.some.inj hk
              rw [hxy] at hyc
              have h1 := UInt8.le_iff_toNat_le.mp hyc
              have h2 := UInt8.lt_iff_toNat_lt.mp hx
              simp only [UInt8.toNat_ofNat] at h1 h2
              omega
        · rw [ByteString.getElem?_append] at hk
          by_cases hlt : k' + 1 < p.size
          · rw [if_pos hlt] at hk
            exfalso
            have hge : 0x80 ≤ x :=
              hinner (k' + 1) x (by omega) (by simpa using hlt) hk
            have h1 := UInt8.le_iff_toNat_le.mp hge
            have h2 := UInt8.lt_iff_toNat_lt.mp hx
            simp only [UInt8.toNat_ofNat] at h1 h2
            omega
          · rw [if_neg hlt] at hk
            have hlen : p.length ≤ k' + 1 := by
              have hge : p.size ≤ k' + 1 := by omega
              simpa using hge
            have hk' : b'[k' + 1 - p.length]? = some x := by simpa using hk
            obtain ⟨h1, h2⟩ := ihb (k' + 1 - p.length) x hk' hx
            refine ⟨?_, ?_⟩
            · rw [take_append_of_le_length hlen]
              exact Utf8Spans.char (hchar' _) h1
            · have hlen2 : p.length ≤ (k' + 1) + 1 := by omega
              rw [drop_append_of_le_length hlen2]
              have hsub : (k' + 1) + 1 - p.length = (k' + 1 - p.length) + 1 := by omega
              rw [hsub]
              exact h2

/-- **An ASCII byte is a character boundary in a complete text.** -/
theorem utf8Chars_split_ascii {b : Bytes} (h : Utf8Chars b) :
    ∀ (k : Nat) (x : UInt8), b[k]? = some x → x < 0x80 →
      Utf8Chars (b.take k) ∧ Utf8Chars (b.drop (k + 1)) :=
  utf8Chars_split_ascii_aux b.length b (Nat.le_refl _) h

/-- A string character is a prefix of the body, with the tail it leaves. -/
theorem strChar_prefix {m : Strictness} {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar m b c mid) : ∃ q, b = q ++ mid := by
  cases h with
  | unescaped hc _ _ _ _ =>
      obtain ⟨q, hq, -⟩ := utf8Char_prefix hc
      exact ⟨q, hq⟩
  | short hv =>
      rename_i e
      refine ⟨0x5C +: e +: ByteString.empty, ?_⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.empty_append]
  | escU hx hs hm =>
      rename_i h0 h1 h2 h3
      refine ⟨0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: ByteString.empty, ?_⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.empty_append]
  | escPair hx hy hh hl hc hm =>
      rename_i h0 h1 h2 h3 l0 l1 l2 l3 hi lo
      refine ⟨0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: 0x5C +: 0x75 +:
        l0 +: l1 +: l2 +: l3 +: ByteString.empty, ?_⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.empty_append]
  | escLone hm hx hs =>
      rename_i h0 h1 h2 h3
      refine ⟨0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: ByteString.empty, ?_⟩
      rw [ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.cons_append, ByteString.cons_append, ByteString.cons_append,
        ByteString.empty_append]

/-- A string body's characters end at the closing quote: the body is a prefix of
the scanned bytes, and the remainder after it begins with the quote. -/
theorem strChars_window {m : Strictness} {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars m b cs rest) : ∃ p, b = p ++ (0x22 +: rest) := by
  induction h with
  | nil =>
      exact ⟨ByteString.empty, (ByteString.empty_append _).symm⟩
  | cons hc hr ih =>
      obtain ⟨q, hq⟩ := strChar_prefix hc
      obtain ⟨p, hp⟩ := ih
      exact ⟨q ++ p, by rw [hq, hp, ByteString.append_assoc]⟩

/-- **The document's UTF-8 gate at a string token's span.**  The body between the two
quotes the tape records is itself a complete RFC 3629 text.  `s` is the tape's
string span (`Token.string`'s `Span`), whose endpoints are the opening quote and one
past the closing quote; the bound `s.stop ≤ doc.length` is `checkSpans`' span
discipline. -/
theorem utf8Chars_of_stringAt_span
    {m : Strictness} {doc : Bytes} {s : Span} {cs : List Nat}
    (hgate : Utf8Chars doc) (hbound : s.stop ≤ doc.length)
    (hs : StringAt m doc s.start s.stop cs) :
    Utf8Chars (ByteString.literal
      (((doc.drop (s.start + 1)).take (s.stop - 1 - (s.start + 1))).data.toList)) := by
  obtain ⟨hopen, rest, hstr, hdrop⟩ := hs
  obtain ⟨p, hp⟩ := strChars_window hstr
  have hstart_lt : s.start < doc.length := by
    obtain ⟨hlt, -⟩ := ByteString.getElem?_eq_some_iff.mp hopen
    exact hlt
  have hstart1 : s.start + 1 ≤ doc.length := by omega
  have hlen_drop : (doc.drop (s.start + 1)).length = doc.length - (s.start + 1) :=
    ByteString.length_drop _ _
  have hlen_hp : (doc.drop (s.start + 1)).length = p.length + 1 + rest.length := by
    rw [hp, ByteString.length_append, ByteString.length_cons]
    omega
  have hlen_rest : rest.length = doc.length - s.stop := by
    rw [← hdrop, ByteString.length_drop]
  have hstop_eq : s.stop = s.start + 1 + p.length + 1 := by omega
  obtain ⟨-, hutf8_suf⟩ :=
    utf8Chars_split_ascii (b := doc) hgate s.start 0x22 hopen (by decide)
  have hidx : (doc.drop (s.start + 1))[p.length]? = some 0x22 := by
    rw [hp]
    rw [ByteString.getElem?_append]
    rw [if_neg (by simp)]
    simp [ByteString.length_eq_size, ByteString.getElem?_cons_zero]
  obtain ⟨hutf8p_take, -⟩ :=
    utf8Chars_split_ascii (b := doc.drop (s.start + 1)) hutf8_suf
      p.length 0x22 hidx (by decide)
  have htake_p : (doc.drop (s.start + 1)).take p.length = p := by
    rw [hp]
    apply ByteString.eq_of_toList_eq
    rw [ByteString.toList_take, ByteString.toList_append,
      show p.length = p.toList.length from by simp]
    exact List.take_left
  rw [htake_p] at hutf8p_take
  have hsub : s.stop - 1 - (s.start + 1) = p.length := by omega
  have hslice : (doc.drop (s.start + 1)).take (s.stop - 1 - (s.start + 1)) = p := by
    rw [hsub, htake_p]
  rw [ByteString.literal_data_toList, hslice]
  exact hutf8p_take

/-- **The body sentence at the tape's string span.**  The document's UTF-8 gate,
the tape's span claim and the source scan's noncharacter refusal give the
validate-only body sentence at the body the walk decodes.  The gate hypothesis of
`bodySentence_of_gates` is *derived* here from the document's gate and the span;
the only remaining premise is the source scan's verdict, which was already the
body sentence's second hypothesis. -/
theorem bodySentence_at_span
    {doc : Bytes} {s : Span} {cs : List Nat}
    (hgate : Utf8Chars doc) (hbound : s.stop ≤ doc.length)
    (hs : StringAt .strict doc s.start s.stop cs) :
    let body := ((doc.drop (s.start + 1)).take (s.stop - 1 - (s.start + 1))).data.toList
    (∀ cps, escapeCodePoints body = some cps → ∀ c ∈ cps, IsNoncharacter c = false) →
      (validatePositions body (bodyPositions body) = .ok ↔
        ∃ out k, escapeDecode body (bodyPositions body) = .decoded out k ∧
          DecodedBodyClean out) := by
  intro body hnonchar
  have hutf8 := utf8Chars_of_stringAt_span hgate hbound hs
  exact bodySentence_of_gates body hutf8 hnonchar

/-! ### What the stage facts still owe

`segmentPremise` closes the gap between the whole body's reading and the segments
the decode copies; `bodySentence_of_gates` is the assembled form, and
`bodySentence_at_span` derives it at a string token's span from the document's
gate.  One stage fact and one C refinement remain.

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

* **`flatValidateBody_refines`.**  The pinned IR fixture and the steps theorem for
  `flat_validate_body` (`docs/json-validate-only-obligation.md` §5) are unchanged by
  this module: the specification half of the validator's acceptance is proved end
  to end at `RawSegmentsClean`, which `rawSegmentsClean_nil_of_gates` and
  `segmentPremise` supply as `BodyRawClean`, which
  `bodyObligation_of_rawSegments` turns into the body sentence, and which
  `bodySentence_at_span` states at the tape's span with the gate's facts carried
  onto the body.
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

/-- info: 'LeanLLVM.Refinement.utf8Char_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms utf8Char_prefix

/-- info: 'LeanLLVM.Refinement.take_append_of_le_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms take_append_of_le_length

/-- info: 'LeanLLVM.Refinement.drop_append_of_le_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms drop_append_of_le_length

/-- info: 'LeanLLVM.Refinement.utf8Chars_split_ascii' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms utf8Chars_split_ascii

/-- info: 'LeanLLVM.Refinement.strChar_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms strChar_prefix

/-- info: 'LeanLLVM.Refinement.strChars_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms strChars_window

/-- info: 'LeanLLVM.Refinement.utf8Chars_of_stringAt_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms utf8Chars_of_stringAt_span

/-- info: 'LeanLLVM.Refinement.bodySentence_at_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bodySentence_at_span

end LeanLLVM.Refinement
