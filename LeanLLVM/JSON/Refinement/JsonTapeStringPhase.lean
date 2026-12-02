import LeanLLVM.JSON.Refinement.JsonTapeValuePhase
import LeanLLVM.JSON.Refinement.JsonEscapeSteps
import LeanLLVM.JSON.Refinement.JsonTapeSegment
import LeanLLVM.JSON.Refinement.JsonTapeBodyScan

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-- The bytes a string step validates. -/
def stringBody (bs : List UInt8) (p close : Nat) : List UInt8 :=
  (bs.drop (p + 1)).take (close - (p + 1))

theorem escVal_of_simpleEscape {c b : UInt8} (h : simpleEscape c = some b) :
    EscVal c = some b.toNat := by
  unfold simpleEscape at h
  repeat' split at h
  all_goals first
    | (rename_i hc; injection h with hb; subst hb; rw [hc]; unfold EscVal; decide)
    | (simp at h)

theorem escVal_none_of_simpleEscape {c : UInt8} (h : simpleEscape c = none) :
    EscVal c = none := by
  unfold simpleEscape at h
  repeat' split at h
  all_goals first
    | (rename_i hc; rw [hc]; unfold EscVal; decide)
    | (unfold EscVal; repeat' split <;> simp_all)

theorem scanCharsFrom_simple {B : List UInt8} {q off : Nat} {c1 : UInt8} {b : UInt8}
    (hq : q + 1 < B.length) (hb : B[q]? = some 0x5C) (h1 : B[q + 1]? = some c1)
    (hs : simpleEscape c1 = some b) :
    scanCharsFrom off (ByteString.literal (B.drop q)) =
      scanCons off (off + 2) b.toNat (ByteString.literal (B.drop (q + 2))) := by
  have hq0 : q < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have hbeq : B[q] = 0x5C := (List.getElem?_eq_some_iff.mp hb).2
  have h1eq : B[q + 1] = c1 := (List.getElem?_eq_some_iff.mp h1).2
  have hdrop0 : B.drop q = 0x5C :: B.drop (q + 1) := by
    rw [List.drop_eq_getElem_cons hq0, hbeq]
  have hdrop1 : B.drop (q + 1) = c1 :: B.drop (q + 2) := by
    rw [List.drop_eq_getElem_cons hq, show (q + 1) + 1 = q + 2 by omega, h1eq]
  rw [hdrop0, hdrop1, ByteString.literal_cons, ByteString.literal_cons]
  exact scanCharsFrom_escape off c1 (ByteString.literal (B.drop (q + 2))) b.toNat
    (escVal_of_simpleEscape hs)

theorem escapeAtCp_none_scan {B : List UInt8} {q off : Nat} {c1 : UInt8}
    (hb : B[q]? = some 0x5C) (h1 : B[q + 1]? = some c1)
    (hne : simpleEscape c1 = none) (hu : c1 ≠ 0x75) :
    ∃ e, scanCharsFrom off (ByteString.literal (B.drop q)) = .error e := by
  have hq0 : q < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have hq1 : q + 1 < B.length := (List.getElem?_eq_some_iff.mp h1).1
  have hbeq : B[q] = 0x5C := (List.getElem?_eq_some_iff.mp hb).2
  have h1eq : B[q + 1] = c1 := (List.getElem?_eq_some_iff.mp h1).2
  have hdrop0 : B.drop q = 0x5C :: B.drop (q + 1) := by
    rw [List.drop_eq_getElem_cons hq0, hbeq]
  have hdrop1 : B.drop (q + 1) = c1 :: B.drop (q + 2) := by
    rw [List.drop_eq_getElem_cons hq1, show (q + 1) + 1 = q + 2 by omega, h1eq]
  rw [hdrop0, hdrop1, ByteString.literal_cons, ByteString.literal_cons]
  exact ⟨.badEscape off, scanCharsFrom_escape_bad off c1 (ByteString.literal (B.drop (q + 2)))
    (escVal_none_of_simpleEscape hne) hu⟩

theorem hexDigit_eq_HexVal (c : UInt8) : hexDigit c = HexVal c := by
  unfold hexDigit HexVal IsDigitB
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem hex4_eq_Hex4 {B : List UInt8} {q : Nat} {h0 h1 h2 h3 : UInt8}
    (hq2 : B[q + 2]? = some h0) (hq3 : B[q + 3]? = some h1)
    (hq4 : B[q + 4]? = some h2) (hq5 : B[q + 5]? = some h3) :
    hex4 B (q + 2) = Hex4 h0 h1 h2 h3 := by
  unfold hex4
  rw [hq2, hq3, hq4, hq5]
  simp only [hexDigit_eq_HexVal]
  rfl

theorem scanCharsFrom_at_uchar {B : List UInt8} {q off : Nat} {h0 h1 h2 h3 : UInt8} {cp : Nat}
    (hb : B[q]? = some 0x5C) (hu : B[q + 1]? = some 0x75)
    (hb2 : B[q + 2]? = some h0) (hb3 : B[q + 3]? = some h1)
    (hb4 : B[q + 4]? = some h2) (hb5 : B[q + 5]? = some h3)
    (hx : hex4 B (q + 2) = some cp)
    (hhi : ¬ IsHighSurrogate cp) (hlo : ¬ IsLowSurrogate cp) :
    scanCharsFrom off (ByteString.literal (B.drop q)) =
      scanCons off (off + 6) cp (ByteString.literal (B.drop (q + 6))) := by
  have hq0 : q < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have hq1 : q + 1 < B.length := (List.getElem?_eq_some_iff.mp hu).1
  have hq2 : q + 2 < B.length := (List.getElem?_eq_some_iff.mp hb2).1
  have hq3 : q + 3 < B.length := (List.getElem?_eq_some_iff.mp hb3).1
  have hq4 : q + 4 < B.length := (List.getElem?_eq_some_iff.mp hb4).1
  have hq5 : q + 5 < B.length := (List.getElem?_eq_some_iff.mp hb5).1
  have e0 : B[q] = 0x5C := (List.getElem?_eq_some_iff.mp hb).2
  have e1 : B[q + 1] = 0x75 := (List.getElem?_eq_some_iff.mp hu).2
  have e2 : B[q + 2] = h0 := (List.getElem?_eq_some_iff.mp hb2).2
  have e3 : B[q + 3] = h1 := (List.getElem?_eq_some_iff.mp hb3).2
  have e4 : B[q + 4] = h2 := (List.getElem?_eq_some_iff.mp hb4).2
  have e5 : B[q + 5] = h3 := (List.getElem?_eq_some_iff.mp hb5).2
  have d0 : B.drop q = 0x5C :: B.drop (q + 1) := by
    rw [List.drop_eq_getElem_cons hq0, e0]
  have d1 : B.drop (q + 1) = 0x75 :: B.drop (q + 2) := by
    rw [List.drop_eq_getElem_cons hq1, show (q + 1) + 1 = q + 2 by omega, e1]
  have d2 : B.drop (q + 2) = h0 :: B.drop (q + 3) := by
    rw [List.drop_eq_getElem_cons hq2, show (q + 2) + 1 = q + 3 by omega, e2]
  have d3 : B.drop (q + 3) = h1 :: B.drop (q + 4) := by
    rw [List.drop_eq_getElem_cons hq3, show (q + 3) + 1 = q + 4 by omega, e3]
  have d4 : B.drop (q + 4) = h2 :: B.drop (q + 5) := by
    rw [List.drop_eq_getElem_cons hq4, show (q + 4) + 1 = q + 5 by omega, e4]
  have d5 : B.drop (q + 5) = h3 :: B.drop (q + 6) := by
    rw [List.drop_eq_getElem_cons hq5, show (q + 5) + 1 = q + 6 by omega, e5]
  rw [d0, d1, d2, d3, d4, d5, ByteString.literal_cons, ByteString.literal_cons,
    ByteString.literal_cons, ByteString.literal_cons, ByteString.literal_cons,
    ByteString.literal_cons]
  exact scanCharsFrom_uchar off h0 h1 h2 h3 (ByteString.literal (B.drop (q + 6))) cp
    (by decide) (by rw [← hex4_eq_Hex4 hb2 hb3 hb4 hb5]; exact hx) hhi hlo

theorem scanCharsFrom_at_pair {B : List UInt8} {q off : Nat}
    {h0 h1 h2 h3 l0 l1 l2 l3 : UInt8} {hi lo : Nat}
    (hb : B[q]? = some 0x5C) (hu : B[q + 1]? = some 0x75)
    (hb2 : B[q + 2]? = some h0) (hb3 : B[q + 3]? = some h1)
    (hb4 : B[q + 4]? = some h2) (hb5 : B[q + 5]? = some h3)
    (hb6 : B[q + 6]? = some 0x5C) (hb7 : B[q + 7]? = some 0x75)
    (hb8 : B[q + 8]? = some l0) (hb9 : B[q + 9]? = some l1)
    (hb10 : B[q + 10]? = some l2) (hb11 : B[q + 11]? = some l3)
    (hx : hex4 B (q + 2) = some hi) (hy : hex4 B (q + 8) = some lo)
    (hh : IsHighSurrogate hi) (hl : IsLowSurrogate lo) :
    scanCharsFrom off (ByteString.literal (B.drop q)) =
      scanCons off (off + 12) (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))
        (ByteString.literal (B.drop (q + 12))) := by
  have hq0 : q < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have hq1 : q + 1 < B.length := (List.getElem?_eq_some_iff.mp hu).1
  have hq2 : q + 2 < B.length := (List.getElem?_eq_some_iff.mp hb2).1
  have hq3 : q + 3 < B.length := (List.getElem?_eq_some_iff.mp hb3).1
  have hq4 : q + 4 < B.length := (List.getElem?_eq_some_iff.mp hb4).1
  have hq5 : q + 5 < B.length := (List.getElem?_eq_some_iff.mp hb5).1
  have hq6 : q + 6 < B.length := (List.getElem?_eq_some_iff.mp hb6).1
  have hq7 : q + 7 < B.length := (List.getElem?_eq_some_iff.mp hb7).1
  have hq8 : q + 8 < B.length := (List.getElem?_eq_some_iff.mp hb8).1
  have hq9 : q + 9 < B.length := (List.getElem?_eq_some_iff.mp hb9).1
  have hq10 : q + 10 < B.length := (List.getElem?_eq_some_iff.mp hb10).1
  have hq11 : q + 11 < B.length := (List.getElem?_eq_some_iff.mp hb11).1
  have e0 : B[q] = 0x5C := (List.getElem?_eq_some_iff.mp hb).2
  have e1 : B[q + 1] = 0x75 := (List.getElem?_eq_some_iff.mp hu).2
  have e2 : B[q + 2] = h0 := (List.getElem?_eq_some_iff.mp hb2).2
  have e3 : B[q + 3] = h1 := (List.getElem?_eq_some_iff.mp hb3).2
  have e4 : B[q + 4] = h2 := (List.getElem?_eq_some_iff.mp hb4).2
  have e5 : B[q + 5] = h3 := (List.getElem?_eq_some_iff.mp hb5).2
  have e6 : B[q + 6] = 0x5C := (List.getElem?_eq_some_iff.mp hb6).2
  have e7 : B[q + 7] = 0x75 := (List.getElem?_eq_some_iff.mp hb7).2
  have e8 : B[q + 8] = l0 := (List.getElem?_eq_some_iff.mp hb8).2
  have e9 : B[q + 9] = l1 := (List.getElem?_eq_some_iff.mp hb9).2
  have e10 : B[q + 10] = l2 := (List.getElem?_eq_some_iff.mp hb10).2
  have e11 : B[q + 11] = l3 := (List.getElem?_eq_some_iff.mp hb11).2
  have d0 : B.drop q = 0x5C :: B.drop (q + 1) := by
    rw [List.drop_eq_getElem_cons hq0, e0]
  have d1 : B.drop (q + 1) = 0x75 :: B.drop (q + 2) := by
    rw [List.drop_eq_getElem_cons hq1, show (q + 1) + 1 = q + 2 by omega, e1]
  have d2 : B.drop (q + 2) = h0 :: B.drop (q + 3) := by
    rw [List.drop_eq_getElem_cons hq2, show (q + 2) + 1 = q + 3 by omega, e2]
  have d3 : B.drop (q + 3) = h1 :: B.drop (q + 4) := by
    rw [List.drop_eq_getElem_cons hq3, show (q + 3) + 1 = q + 4 by omega, e3]
  have d4 : B.drop (q + 4) = h2 :: B.drop (q + 5) := by
    rw [List.drop_eq_getElem_cons hq4, show (q + 4) + 1 = q + 5 by omega, e4]
  have d5 : B.drop (q + 5) = h3 :: B.drop (q + 6) := by
    rw [List.drop_eq_getElem_cons hq5, show (q + 5) + 1 = q + 6 by omega, e5]
  have d6 : B.drop (q + 6) = 0x5C :: B.drop (q + 7) := by
    rw [List.drop_eq_getElem_cons hq6, show (q + 6) + 1 = q + 7 by omega, e6]
  have d7 : B.drop (q + 7) = 0x75 :: B.drop (q + 8) := by
    rw [List.drop_eq_getElem_cons hq7, show (q + 7) + 1 = q + 8 by omega, e7]
  have d8 : B.drop (q + 8) = l0 :: B.drop (q + 9) := by
    rw [List.drop_eq_getElem_cons hq8, show (q + 8) + 1 = q + 9 by omega, e8]
  have d9 : B.drop (q + 9) = l1 :: B.drop (q + 10) := by
    rw [List.drop_eq_getElem_cons hq9, show (q + 9) + 1 = q + 10 by omega, e9]
  have d10 : B.drop (q + 10) = l2 :: B.drop (q + 11) := by
    rw [List.drop_eq_getElem_cons hq10, show (q + 10) + 1 = q + 11 by omega, e10]
  have d11 : B.drop (q + 11) = l3 :: B.drop (q + 12) := by
    rw [List.drop_eq_getElem_cons hq11, show (q + 11) + 1 = q + 12 by omega, e11]
  rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11,
    ByteString.literal_cons, ByteString.literal_cons, ByteString.literal_cons,
    ByteString.literal_cons, ByteString.literal_cons, ByteString.literal_cons,
    ByteString.literal_cons, ByteString.literal_cons, ByteString.literal_cons,
    ByteString.literal_cons, ByteString.literal_cons, ByteString.literal_cons]
  exact scanCharsFrom_pair off h0 h1 h2 h3 l0 l1 l2 l3
    (ByteString.literal (B.drop (q + 12))) hi lo (by decide)
    (by rw [← hex4_eq_Hex4 hb2 hb3 hb4 hb5]; exact hx)
    (by rw [← hex4_eq_Hex4 hb8 hb9 hb10 hb11]; exact hy) hh hl

theorem scanCharsFrom_at_control {B : List UInt8} {q off : Nat} {b : UInt8}
    (hb : B[q]? = some b) (hc : IsControlB b = true) :
    scanCharsFrom off (ByteString.literal (B.drop q)) = .error (.controlCharacter off) := by
  have hq0 : q < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have e0 : B[q] = b := (List.getElem?_eq_some_iff.mp hb).2
  have hdrop : B.drop q = b :: B.drop (q + 1) := by
    rw [List.drop_eq_getElem_cons hq0, e0]
  have hle : b ≤ 0x1F := of_decide_eq_true hc
  have hle' : b.toNat ≤ 0x1F := UInt8.le_iff_toNat_le.mp hle
  have hlt : b.toNat < 0x80 := by omega
  have hnc : ¬ 0x20 ≤ b.toNat := by omega
  rw [hdrop, ByteString.literal_cons]
  exact scanCharsFrom_control off b (ByteString.literal (B.drop (q + 1))) hlt hnc



/-- A backslash with no following byte is the scan's `ended` refusal. -/
theorem scanCharsFrom_at_ended {B : List UInt8} {q off : Nat}
    (hb : B[q]? = some 0x5C) (hlen : q + 1 = B.length) :
    scanCharsFrom off (ByteString.literal (B.drop q)) = .error .ended := by
  have hq0 : q < B.length := (List.getElem?_eq_some_iff.mp hb).1
  have e0 : B[q] = 0x5C := (List.getElem?_eq_some_iff.mp hb).2
  have hdrop : B.drop q = 0x5C :: B.drop (q + 1) := by
    rw [List.drop_eq_getElem_cons hq0, e0]
  have hnil : B.drop (q + 1) = [] := by
    rw [hlen]
    exact List.drop_length
  have hlit : ByteString.literal ([] : List UInt8) = ByteString.empty := by
    apply ByteString.eq_of_toList_eq
    rw [ByteString.toList_literal, ByteString.toList_empty]
  rw [hdrop, hnil, ByteString.literal_cons, hlit]
  exact scanCharsFrom_escape_ended off

theorem recordToken_string {i stop : Nat} (hi : i < 2 ^ 30) (hs : stop < 2 ^ 30) :
    recordToken (recWord 10 i stop) = Token.string ⟨i, stop⟩ := by
  rw [recordToken_recWord (by decide) hi hs]
  rfl

theorem isDelimB_false_of_quote_pub {b : UInt8} (h : IsQuoteB b = true) :
    IsDelimB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  decide

theorem isSpaceB_false_of_quote_pub {b : UInt8} (h : IsQuoteB b = true) :
    IsSpaceB b = false := by
  rw [IsQuoteB] at h
  have hb : b = 0x22 := of_decide_eq_true h
  subst hb
  decide

theorem alignCarry_succ_pub (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    alignCarry bs (j + 1) = classStep (alignCarry bs j) (alignByte bs j) := by
  unfold alignCarry
  rw [classCarryAt_succ]
  have hpj : j < (padded bs).length := by
    rw [padded_length]
    exact Nat.lt_of_lt_of_le hj (blocksOf_le bs.length)
  have hget : (padded bs)[j]? = some ((padded bs).getD j 0) := by
    rw [List.getElem?_eq_getElem hpj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpj]
    rfl
  rw [hget]
  rfl

theorem isUnescapedQuote_of_entryAt_quote {bs : List UInt8} {p : Nat}
    (hpn : p < bs.length) (hq : IsQuoteB (alignByte bs p) = true)
    (hentry : entryAt bs p = true) :
    isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true := by
  by_cases hins : (alignCarry bs p).inside = true
  · by_cases huch : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true
    · exact huch
    · exfalso
      have hf : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = false := by
        cases hv : isUnescapedQuote (alignCarry bs p) (alignByte bs p) <;> simp_all
      have hina : inStringAfter (alignCarry bs p) (alignByte bs p) = true := by
        simp [inStringAfter, hf, hins]
      have hsc : scalarAt bs p = false := by
        simp [scalarAt, hf, hina]
      have he : entryAt bs p = false := by
        simp [entryAt, hf, hina, hsc]
      rw [he] at hentry
      simp at hentry
  · have hins0 : (alignCarry bs p).inside = false := by
      cases hv : (alignCarry bs p).inside <;> simp_all
    by_cases hodd : (alignCarry bs p).oddRun = true
    · exfalso
      have hf : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = false := by
        simp [isUnescapedQuote, hq, hodd]
      have hina : inStringAfter (alignCarry bs p) (alignByte bs p) = false := by
        simp [inStringAfter, hf, hins0]
      have hdelim : IsDelimB (alignByte bs p) = false := isDelimB_false_of_quote_pub hq
      have hsp : IsSpaceB (alignByte bs p) = false := isSpaceB_false_of_quote_pub hq
      have hsc : scalarAt bs p = true := by
        simp [scalarAt, hf, hina, hdelim, hsp]
      have hp0 : p ≠ 0 := by
        intro hp
        subst hp
        rw [show alignCarry bs 0 = (⟨false, false⟩ : ClassState) from rfl] at hodd
        simp at hodd
      have hprevlt : p - 1 < bs.length := by omega
      have hstep := alignCarry_succ_pub bs (j := p - 1) hprevlt
      have hstep' : alignCarry bs p =
          classStep (alignCarry bs (p - 1)) (alignByte bs (p - 1)) := by
        rw [show p = p - 1 + 1 from by omega]
        exact hstep
      have hbs : IsBackslashB (alignByte bs (p - 1)) = true := by
        by_cases htrue : IsBackslashB (alignByte bs (p - 1)) = true
        · exact htrue
        · exfalso
          have hbsf' : IsBackslashB (alignByte bs (p - 1)) = false := by
            cases hv : IsBackslashB (alignByte bs (p - 1)) <;> simp_all
          rw [hstep'] at hodd
          simp [classStep, hbsf'] at hodd
      have hbeq : alignByte bs (p - 1) = 0x5C := by
        rw [IsBackslashB] at hbs
        exact of_decide_eq_true hbs
      have hnotqprev : isUnescapedQuote (alignCarry bs (p - 1)) (alignByte bs (p - 1)) = false := by
        rw [hbeq]
        rfl
      have hinsp : (alignCarry bs p).inside =
          inStringAfter (alignCarry bs (p - 1)) (alignByte bs (p - 1)) := by
        rw [hstep']
        rfl
      have hinsideprev : (alignCarry bs (p - 1)).inside = false := by
        have hh := hins0
        rw [hinsp] at hh
        simp [inStringAfter, hnotqprev] at hh
        exact hh
      have hscprev : scalarAt bs (p - 1) = true := by
        have hdelim' : IsDelimB (alignByte bs (p - 1)) = false := by
          rw [hbeq]; decide
        have hsp' : IsSpaceB (alignByte bs (p - 1)) = false := by
          rw [hbeq]; decide
        have hina' : inStringAfter (alignCarry bs (p - 1)) (alignByte bs (p - 1)) = false := by
          simp [inStringAfter, hnotqprev, hinsideprev]
        unfold scalarAt
        rw [hnotqprev, hdelim', hina', hsp']
        rfl
      have hif : (if p = 0 then false else scalarAt bs (p - 1)) = true := by
        rw [if_neg hp0]
        exact hscprev
      have he : entryAt bs p = false := by
        simp [entryAt, hf, hdelim, hina, hsc, hif]
      rw [he] at hentry
      simp at hentry
    · have hodd' : (alignCarry bs p).oddRun = false := by
        cases hv : (alignCarry bs p).oddRun <;> simp_all
      simp [isUnescapedQuote, hq, hodd']

theorem isQuoteB_of_isUnescapedQuote {st : ClassState} {b : UInt8}
    (h : isUnescapedQuote st b = true) : IsQuoteB b = true := by
  unfold isUnescapedQuote at h
  rw [Bool.and_eq_true] at h
  exact h.1

theorem classStep_quote_open_pub {st : ClassState} {b : UInt8}
    (hq : IsQuoteB b = true) (hins : st.inside = false)
    (huch : isUnescapedQuote st b = true) :
    classStep st b = ⟨true, false⟩ := by
  have hbs : IsBackslashB b = false := by
    rw [IsQuoteB] at hq
    have hb : b = 0x22 := of_decide_eq_true hq
    subst hb
    decide
  have hodd : st.oddRun = false := by
    unfold isUnescapedQuote at huch
    rw [hq, Bool.true_and] at huch
    cases ho : st.oddRun <;> simp_all
  unfold classStep
  simp [inStringAfter, hins, huch, hodd, hbs]

theorem classCarryAt_padded_of_le {bs : List UInt8} {st : ClassState} {k : Nat}
    (hk : k ≤ bs.length) :
    classCarryAt (padded bs) st k = classCarryAt bs st k := by
  unfold classCarryAt
  congr 1
  unfold padded
  rw [List.take_append_of_le_length hk]

theorem classCarryAt_stringBody {bs : List UInt8} {p close u : Nat}
    (hpc : p < close) (hcl : close ≤ bs.length)
    (houtside : (alignCarry bs p).inside = false)
    (huq : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true) :
    u ≤ close - (p + 1) →
    classCarryAt (stringBody bs p close) ⟨true, false⟩ u = alignCarry bs (p + 1 + u) := by
  intro hu
  have hp_lt : p < bs.length := by omega
  have hp1 : alignCarry bs (p + 1) = (⟨true, false⟩ : ClassState) := by
    have hstep := alignCarry_succ_pub bs (j := p) hp_lt
    rw [hstep]
    exact classStep_quote_open_pub (isQuoteB_of_isUnescapedQuote huq) houtside huq
  have hulen : u ≤ (bs.drop (p + 1)).length := by
    rw [List.length_drop]
    omega
  have h1 : classCarryAt (stringBody bs p close) ⟨true, false⟩ u =
      classCarryAt (bs.drop (p + 1)) ⟨true, false⟩ u := by
    unfold stringBody classCarryAt
    rw [List.take_take, Nat.min_eq_left hu]
  have hp1' : classCarryAt bs ⟨false, false⟩ (p + 1) = (⟨true, false⟩ : ClassState) := by
    rw [← classCarryAt_padded_of_le (bs := bs) (st := ⟨false, false⟩) (k := p + 1) (by omega)]
    exact hp1
  have hp1p : classCarryAt (padded bs) ⟨false, false⟩ (p + 1) = (⟨true, false⟩ : ClassState) := hp1
  have hdrop : classCarryAt (bs.drop (p + 1)) ⟨true, false⟩ u =
      classCarryAt ((padded bs).drop (p + 1)) ⟨true, false⟩ u := by
    calc classCarryAt (bs.drop (p + 1)) ⟨true, false⟩ u
        = classCarryAt bs ⟨false, false⟩ (p + 1 + u) := by
          rw [show (⟨true, false⟩ : ClassState) =
              classCarryAt bs ⟨false, false⟩ (p + 1) from hp1'.symm]
          exact (classCarryAt_drop bs ⟨false, false⟩ (p + 1) u).symm
      _ = classCarryAt ((padded bs).drop (p + 1)) ⟨true, false⟩ u := by
          rw [← classCarryAt_padded_of_le (bs := bs) (st := ⟨false, false⟩)
            (k := p + 1 + u) (by omega), classCarryAt_drop, hp1p]
  rw [h1, hdrop]
  unfold alignCarry
  rw [classCarryAt_drop, hp1p]

theorem laneAt_stringBody {bs : List UInt8} {p close u : Nat}
    (hpc : p < close) (hcl : close ≤ bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hu : u < close - (p + 1)) :
    laneAt (stringBody bs p close) ⟨true, false⟩ u =
      IsEscapeLane (alignCarry bs (p + 1 + u)) (alignByte bs (p + 1 + u)) := by
  have hlt : p + 1 + u < bs.length := by omega
  have hidx : (stringBody bs p close)[u]? = bs[p + 1 + u]? := by
    unfold stringBody
    rw [List.getElem?_take, if_pos hu, List.getElem?_drop]
  have hb : bs[p + 1 + u]? = some (alignByte bs (p + 1 + u)) := by
    rw [alignByte_eq_atB hlt, atB, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    rfl
  rw [laneAt, hidx, hb, classCarryAt_stringBody hpc hcl houtside hopen (Nat.le_of_lt hu)]


theorem eq_of_pairwise_lt_of_mem_iff (l1 : List Nat) :
    ∀ l2, List.Pairwise (fun x y => x < y) l1 →
      List.Pairwise (fun x y => x < y) l2 →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
  induction l1 with
  | nil =>
      intro l2 h1 h2 hmem
      cases l2 with
      | nil => rfl
      | cons b bs =>
          exfalso
          have hb : b ∈ ([] : List Nat) := (hmem b).mpr (by simp)
          simp at hb
  | cons a as ih =>
      intro l2 h1 h2 hmem
      rw [List.pairwise_cons] at h1
      obtain ⟨hhead, htail⟩ := h1
      have ha_mem : a ∈ l2 := (hmem a).mp (by simp)
      cases l2 with
      | nil => simp at ha_mem
      | cons b bs =>
          rw [List.pairwise_cons] at h2
          obtain ⟨hhead2, htail2⟩ := h2
          have hb_mem : b ∈ a :: as := (hmem b).mpr (by simp)
          have hba : b = a := by
            rcases List.mem_cons.mp hb_mem with h | h
            · exact h
            · exfalso
              have hab : a < b := hhead b h
              have ha_in_bs : a ∈ bs := by
                rcases List.mem_cons.mp ha_mem with h' | h'
                · omega
                · exact h'
              have hba' : b < a := hhead2 a ha_in_bs
              omega
          have hmem' : ∀ x, x ∈ as ↔ x ∈ bs := by
            intro x
            constructor
            · intro hx
              have hxb : x ∈ b :: bs := (hmem x).mp (by simp [hx])
              rcases List.mem_cons.mp hxb with h | h
              · have hax : a < x := hhead x hx
                omega
              · exact h
            · intro hx
              have hxa : x ∈ a :: as := (hmem x).mpr (by simp [hx])
              rcases List.mem_cons.mp hxa with h | h
              · have hbx : b < x := hhead2 x hx
                omega
              · exact h
          have hasbs : as = bs := ih bs htail htail2 hmem'
          rw [hasbs, hba]

theorem length_stringBody {bs : List UInt8} {p close : Nat} (hcl : close ≤ bs.length) :
    (stringBody bs p close).length = close - (p + 1) := by
  unfold stringBody
  rw [List.length_take, List.length_drop]
  omega

theorem laneAt_padded_eq (bs : List UInt8) {q : Nat} (hq : q < (padded bs).length) :
    laneAt (padded bs) ⟨false, false⟩ q = IsEscapeLane (alignCarry bs q) (alignByte bs q) := by
  unfold laneAt alignCarry alignByte
  have hget : (padded bs)[q]? = some ((padded bs).getD q 0) := by
    rw [List.getElem?_eq_getElem hq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hq]
    rfl
  rw [hget]

theorem mem_bodyEscapes_iff {bs : List UInt8} {p close r : Nat}
    (hpc : p < close) (hcl : close ≤ bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    r ∈ bodyEscapes (stagedEscapes bs) p close ↔
      r < (stringBody bs p close).length ∧
        laneAt (stringBody bs p close) ⟨true, false⟩ r = true := by
  rw [show stagedEscapes bs = escAt (padded bs) ⟨false, false⟩ 0 from
    (escapePositionsFrom_eq_escAt (padded bs) ⟨false, false⟩).symm]
  unfold bodyEscapes
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, hqr⟩
    rw [List.mem_filter] at hq
    obtain ⟨hqmem, hqpred⟩ := hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqpred
    obtain ⟨hqp, hqc⟩ := hqpred
    rw [mem_escAt] at hqmem
    obtain ⟨_, hqlt, hqlane⟩ := hqmem
    have hq_eq : q = p + 1 + r := by omega
    have hrlt : r < close - (p + 1) := by omega
    refine ⟨by simpa [length_stringBody hcl] using hrlt, ?_⟩
    rw [laneAt_stringBody hpc hcl hopen houtside (by simpa [length_stringBody hcl] using hrlt)]
    rw [show p + 1 + r = q from hq_eq.symm]
    rw [← laneAt_padded_eq bs hqlt]
    exact hqlane
  · rintro ⟨hrlen, hrlane⟩
    have hlen := length_stringBody (bs := bs) (p := p) (close := close) hcl
    have hrlt : r < close - (p + 1) := by rw [hlen] at hrlen; exact hrlen
    refine ⟨p + 1 + r, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_escAt]
        have hq_lt_padded : p + 1 + r < (padded bs).length := by
          rw [padded_length]
          have := blocksOf_le bs.length
          omega
        refine ⟨Nat.zero_le _, ?_⟩
        refine ⟨hq_lt_padded, ?_⟩
        rw [laneAt_padded_eq bs hq_lt_padded]
        rw [← laneAt_stringBody hpc hcl hopen houtside hrlt]
        exact hrlane
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩
    · show p + 1 + r - (p + 1) = r
      omega

theorem pairwise_escAt (bs : List UInt8) (st : ClassState) (i : Nat) :
    List.Pairwise (fun x y => x < y) (escAt bs st i) := by
  unfold escAt
  exact List.Pairwise.filter _ (range_pairwise_lt bs.length)

theorem pairwise_map_sub (l : List Nat) (c : Nat)
    (hw : List.Pairwise (fun x y => x < y) l)
    (hall : ∀ x ∈ l, c ≤ x) :
    List.Pairwise (fun x y => x < y) (l.map (fun x => x - c)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
      rw [List.pairwise_cons] at hw
      obtain ⟨hhead, htail⟩ := hw
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih htail (fun x hx => hall x (by simp [hx]))⟩
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hax : a < x := hhead x hx
      have hca : c ≤ a := hall a (by simp)
      show a - c < x - c
      omega

theorem pairwise_bodyEscapes {bs : List UInt8} {p close : Nat} :
    List.Pairwise (fun x y => x < y) (bodyEscapes (stagedEscapes bs) p close) := by
  rw [show stagedEscapes bs = escAt (padded bs) ⟨false, false⟩ 0 from
    (escapePositionsFrom_eq_escAt (padded bs) ⟨false, false⟩).symm]
  unfold bodyEscapes
  have hpair : List.Pairwise (fun x y => x < y)
      (List.filter (fun q => decide (p + 1 ≤ q) && decide (q < close))
        (escAt (padded bs) ⟨false, false⟩ 0)) :=
    List.Pairwise.filter _ (pairwise_escAt (padded bs) ⟨false, false⟩ 0)
  have hall : ∀ x ∈ List.filter (fun q => decide (p + 1 ≤ q) && decide (q < close))
      (escAt (padded bs) ⟨false, false⟩ 0), p + 1 ≤ x := by
    intro x hx
    rw [List.mem_filter] at hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.2.1
  exact pairwise_map_sub _ _ hpair hall


/-! ### Staging characterisation of the body (G1)

The list equality below is the equivalence between the document-level staged
escape positions restricted to the body and the body's own escape positions. -/

/-- The staged escape list restricted to a body is the body's own escape
positions. -/
theorem bodyEscapes_staged_eq_bodyPositions {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    bodyEscapes (stagedEscapes bs) p close = bodyPositions (stringBody bs p close) := by
  apply eq_of_pairwise_lt_of_mem_iff
  · exact pairwise_bodyEscapes
  · show List.Pairwise (fun x y => x < y)
      (escapePositionsFrom (stringBody bs p close) ⟨true, false⟩)
    rw [escapePositionsFrom_eq_escAt]
    exact pairwise_escAt _ _ _
  · intro x
    rw [mem_bodyEscapes_iff hpc (by omega) hopen houtside]
    show x < (stringBody bs p close).length ∧
      laneAt (stringBody bs p close) ⟨true, false⟩ x = true ↔
      x ∈ escapePositionsFrom (stringBody bs p close) ⟨true, false⟩
    rw [escapePositionsFrom_eq_escAt, mem_escAt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Nat.zero_le _, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

/-- A body's own escape positions are spaced. -/
theorem spaced_bodyEscapes {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    Spaced (stringBody bs p close) 0 (bodyEscapes (stagedEscapes bs) p close) := by
  rw [bodyEscapes_staged_eq_bodyPositions hpc hcl hopen houtside]
  show Spaced (stringBody bs p close) 0
    (escapePositionsFrom (stringBody bs p close) ⟨true, false⟩)
  exact escapePositionsFrom_spaced (stringBody bs p close)

theorem atB_eq_getElem {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    atB bs i = bs[i] := by
  rw [atB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem stringBody_getElem?_of_lt {bs : List UInt8} {p close u : Nat}
    (hu : u < close - (p + 1)) :
    (stringBody bs p close)[u]? = bs[p + 1 + u]? := by
  unfold stringBody
  rw [List.getElem?_take, if_pos hu, List.getElem?_drop]

/-! ### Literal algebra -/

theorem literal_drop (l : List UInt8) (n : Nat) :
    ByteString.literal (l.drop n) = (ByteString.literal l).drop n := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, ByteString.toList_literal, ByteString.toList_literal]

theorem literal_take (l : List UInt8) (n : Nat) :
    ByteString.literal (l.take n) = (ByteString.literal l).take n := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_literal, ByteString.toList_literal]

/-! ### Inside a string between the opening quote and the close -/

/-- Past the opening quote and up to the close, and with no entry in between, the
classifier's carry is inside a string. -/
theorem inside_true_between {bs : List UInt8} {p close : Nat}
    (hcl : close ≤ bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hnoentry : ∀ k, p < k → k < close → entryAt bs k = false) :
    ∀ k, p < k → k ≤ close → (alignCarry bs k).inside = true := by
  have main : ∀ k, p < k → k ≤ close → (alignCarry bs k).inside = true := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hpk hkc
      by_cases hk : k = p + 1
      · subst hk
        have hp_lt : p < bs.length := by omega
        rw [alignCarry_succ_pub bs hp_lt]
        rw [classStep_quote_open_pub (isQuoteB_of_isUnescapedQuote hopen) houtside hopen]
      · have hkgt : p + 1 < k := by omega
        have hkprev_gt : p < k - 1 := by omega
        have hkprev_le : k - 1 ≤ close := by omega
        have hprev := ih (k - 1) (by omega) hkprev_gt hkprev_le
        have hkprevlt : k - 1 < bs.length := by omega
        have hstep := alignCarry_succ_pub bs (j := k - 1) hkprevlt
        have hkeq : k = (k - 1) + 1 := by omega
        rw [hkeq, hstep]
        have huchprev : isUnescapedQuote (alignCarry bs (k - 1)) (alignByte bs (k - 1)) = false := by
          cases hv : isUnescapedQuote (alignCarry bs (k - 1)) (alignByte bs (k - 1)) with
          | false => rfl
          | true =>
              exfalso
              have hent : entryAt bs (k - 1) = true := by
                unfold entryAt
                rw [hv]
                simp
              rw [hnoentry (k - 1) (by omega) (by omega)] at hent
              exact absurd hent (by decide)
        show inStringAfter (alignCarry bs (k - 1)) (alignByte bs (k - 1)) = true
        unfold inStringAfter
        rw [hprev, huchprev]
        rfl
  exact main

/-! ### A body quote lies inside an escape's extent -/


/-- A quote in the body lies inside an escape's extent. -/
theorem body_noquote_of_no_entry {bs : List UInt8} {p close j : Nat}
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hnoentry : ∀ j, p < j → j < close → entryAt bs j = false)
    (hj : p + 1 ≤ j) (hjc : j < close) (hq : atB bs j = 0x22) :
    ∃ r ∈ bodyEscapes (stagedEscapes bs) p close, ∃ adv : Nat,
      escapeAt (stringBody bs p close) r = some ([0x22], adv) ∧
        r ≤ j - (p + 1) ∧ j - (p + 1) < r + adv := by
  have hjlt : j < bs.length := by omega
  have hqb : alignByte bs j = 0x22 := by
    rw [alignByte_eq_atB hjlt]
    exact hq
  have hqB : IsQuoteB (alignByte bs j) = true := by rw [hqb]; decide
  have huch : isUnescapedQuote (alignCarry bs j) (alignByte bs j) = false := by
    cases hv : isUnescapedQuote (alignCarry bs j) (alignByte bs j) with
    | false => rfl
    | true =>
        exfalso
        have hent : entryAt bs j = true := by
          unfold entryAt
          rw [hv]
          simp
        rw [hnoentry j (by omega) hjc] at hent
        exact absurd hent (by decide)
  have hoddj : (alignCarry bs j).oddRun = true := by
    unfold isUnescapedQuote at huch
    rw [hqB, Bool.true_and] at huch
    cases ho : (alignCarry bs j).oddRun with
    | false => simp [ho] at huch
    | true => rfl
  have hjsucc : j = (j - 1) + 1 := by omega
  have hjprevlt : j - 1 < bs.length := by omega
  have hstepj : alignCarry bs j =
      classStep (alignCarry bs (j - 1)) (alignByte bs (j - 1)) := by
    rw [hjsucc]
    exact alignCarry_succ_pub bs hjprevlt
  have hbsl : IsBackslashB (alignByte bs (j - 1)) = true := by
    cases hb : IsBackslashB (alignByte bs (j - 1)) with
    | false =>
        exfalso
        rw [hstepj] at hoddj
        simp [classStep, hb] at hoddj
    | true => rfl
  have hoddprev : (alignCarry bs (j - 1)).oddRun = false := by
    cases ho : (alignCarry bs (j - 1)).oddRun with
    | false => rfl
    | true =>
        exfalso
        rw [hstepj] at hoddj
        simp [classStep, hbsl, ho] at hoddj
  have hbprev : alignByte bs (j - 1) = 0x5C := by
    have h := hbsl
    rw [IsBackslashB] at h
    exact of_decide_eq_true h
  have hbytep : alignByte bs p = 0x22 := by
    have h := isQuoteB_of_isUnescapedQuote hopen
    rw [IsQuoteB] at h
    exact of_decide_eq_true h
  have hjne : j ≠ p + 1 := by
    intro hjeq
    have hjm : j - 1 = p := by omega
    have hcon : alignByte bs p = 0x5C := by
      rw [← hjm]
      exact hbprev
    rw [hbytep] at hcon
    exact absurd hcon (by decide)
  have hins_prev : (alignCarry bs (j - 1)).inside = true :=
    inside_true_between (Nat.le_of_lt hcl) hopen houtside hnoentry
      (j - 1) (by omega) (by omega)
  have hjprev_padded : j - 1 < (padded bs).length := by
    rw [padded_length]
    have := blocksOf_le bs.length
    omega
  have hlane_padded : laneAt (padded bs) ⟨false, false⟩ (j - 1) = true := by
    rw [laneAt_padded_eq bs hjprev_padded]
    unfold IsEscapeLane
    have hquote_false : IsQuoteB (alignByte bs (j - 1)) = false := by
      rw [hbprev]; decide
    have huch_prev : isUnescapedQuote (alignCarry bs (j - 1)) (alignByte bs (j - 1)) = false := by
      unfold isUnescapedQuote
      rw [hquote_false]
      simp
    have hins_after : inStringAfter (alignCarry bs (j - 1)) (alignByte bs (j - 1)) = true := by
      unfold inStringAfter
      rw [hins_prev, huch_prev]
      rfl
    rw [hins_after]
    rw [show IsControlB (alignByte bs (j - 1)) = false from by rw [hbprev]; decide]
    rw [hbsl, hoddprev]
    rfl
  have hrlt : j - (p + 1) - 1 < (stringBody bs p close).length := by
    rw [length_stringBody (Nat.le_of_lt hcl)]
    omega
  have hmem : j - (p + 1) - 1 ∈ bodyEscapes (stagedEscapes bs) p close := by
    apply (mem_bodyEscapes_iff hpc (Nat.le_of_lt hcl) hopen houtside).mpr
    refine ⟨hrlt, ?_⟩
    rw [laneAt_stringBody hpc (Nat.le_of_lt hcl) hopen houtside (by omega)]
    have hidx : p + 1 + (j - (p + 1) - 1) = j - 1 := by omega
    rw [hidx]
    rw [← laneAt_padded_eq bs hjprev_padded]
    exact hlane_padded
  have hed : escapeAt (stringBody bs p close) (j - (p + 1) - 1) = some ([0x22], 2) := by
    have hget : (stringBody bs p close)[(j - (p + 1) - 1) + 1]? = some 0x22 := by
      have hsu : (j - (p + 1) - 1) + 1 = j - (p + 1) := by omega
      rw [hsu]
      rw [stringBody_getElem?_of_lt (bs := bs) (p := p) (close := close)
        (u := j - (p + 1)) (by omega)]
      have hidx2 : p + 1 + (j - (p + 1)) = j := by omega
      rw [hidx2]
      rw [List.getElem?_eq_getElem hjlt, ← atB_eq_getElem hjlt]
      exact congrArg some hq
    unfold escapeAt
    rw [hget]
    simp [simpleEscape]
  exact ⟨j - (p + 1) - 1, hmem, 2, hed, by omega, by omega⟩

/-! ### The document's UTF-8 gate at the body -/


theorem utf8Chars_stringBody {bs : List UInt8} {p close : Nat}
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hp : atB bs p = 0x22) (hc : atB bs close = 0x22)
    (hpc : p < close) (hcl : close < bs.length) :
    Utf8Chars (ByteString.literal (stringBody bs p close)) := by
  have hp_lt : p < bs.length := by omega
  have hbytep : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_eq, List.getElem?_eq_getElem hp_lt, ← atB_eq_getElem hp_lt]
    exact congrArg some hp
  obtain ⟨hpre, hsuf⟩ := utf8Chars_split_ascii hutf8 p 0x22 hbytep (by decide)
  have hdel : Utf8Chars (ByteString.literal (bs.drop (p + 1))) := by
    rw [literal_drop]
    exact hsuf
  have hn : close - (p + 1) < (bs.drop (p + 1)).length := by
    rw [List.length_drop]; omega
  have hbyte : (bs.drop (p + 1))[close - (p + 1)]? = some 0x22 := by
    rw [List.getElem?_drop]
    have hsum : p + 1 + (close - (p + 1)) = close := by omega
    rw [hsum]
    rw [List.getElem?_eq_getElem hcl, ← atB_eq_getElem hcl]
    exact congrArg some hc
  have hbyte' : (ByteString.literal (bs.drop (p + 1)))[close - (p + 1)]? = some 0x22 := by
    rw [literal_getElem?_eq]; exact hbyte
  obtain ⟨hbody, _⟩ := utf8Chars_split_ascii hdel (close - (p + 1)) 0x22 hbyte' (by decide)
  rw [← literal_take] at hbody
  have htake : (bs.drop (p + 1)).take (close - (p + 1)) = stringBody bs p close := rfl
  rw [htake] at hbody
  exact hbody

/-! ### Every raw segment of the body reads

The contract's statement carries only `p < close` and the document's UTF-8 gate.
That form is false: at `bs = [0x22, 0xC3, 0xA9, 0x22]`, `p = 0`, `close = 2`, the
body is the single byte `[0xC3]`, which is not a code point, and
`escapeCodePoints [0xC3] = none`.  The two quote hypotheses below are what make the
body a character-boundary slice of the document; with them the statement holds. -/

/-- Existence-only form of `rawSegments_clean`: every raw copy reads, without the
cleanliness conclusion.  Same induction, over `Spaced`. -/


theorem scanCharsEnd_ok_gt {bsL : Bytes} {i off : Nat} {cs : List Nat}
    {stop : { n : Nat // n ≤ bsL.size }}
    (h : scanCharsEnd bsL i off = .ok (cs, stop)) : i < stop.val := by
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound h
  have hstr := scanCharsFrom_sound hfrom
  have hlt := strChars_suffix_lt hstr
  rw [ByteString.length_drop] at hlt
  have hlen : rest.length = bsL.length - stop.val := by
    rw [← hdrop]
    exact ByteString.length_drop bsL stop.val
  rw [hlen] at hlt
  have hle := stop.2
  omega

/-! ### The reference leaf, read from its scan -/

theorem parseKeyRev_done_of_scan {bsL : Bytes} {i : Nat} {cs : List Nat}
    {stop : { n : Nat // n ≤ bsL.size }}
    (hget : bsL[i]? = some 0x22)
    (hscan : scanCharsEnd bsL (i + 1) 0 = .ok (cs, stop)) :
    ∃ kr : KeyRev i,
      parseKeyRev bsL i = .done kr ∧
      kr.token = Token.string ⟨i, stop.val⟩ ∧
      kr.next = stop.val := by
  rw [parseKeyRev.eq_def]
  split
  · rename_i _hb
    split
    · rename_i he
      rw [he] at hscan
      simp at hscan
    · rename_i cs0 stop0 hs
      have hp : (cs0, stop0) = (cs, stop) := by
        have h : (Except.ok (cs0, stop0) : Except ScanError (List Nat × { n : Nat // n ≤ bsL.size })) =
            .ok (cs, stop) := hs.symm.trans hscan
        simpa using h
      have h3 : stop0 = stop := by
        have := congrArg Prod.snd hp
        simpa using this
      subst h3
      exact ⟨_, rfl, rfl, rfl⟩
  · rename_i hb
    rw [hget] at hb
    simp at hb

theorem parseKeyRev_fail_of_scan_error {bsL : Bytes} {i : Nat} {e : ScanError}
    (hget : bsL[i]? = some 0x22)
    (hscan : scanCharsEnd bsL (i + 1) 0 = .error e) :
    ∃ e' : ParseError, parseKeyRev bsL i = .fail e' := by
  rw [parseKeyRev.eq_def]
  split
  · rename_i _hb
    split
    · rename_i he
      exact ⟨_, rfl⟩
    · rename_i cs0 stop0 hs
      rw [hs] at hscan
      simp at hscan
  · rename_i hb
    rw [hget] at hb
    simp at hb

theorem parseStringRev_done_of_scan {bsL : Bytes} {i : Nat} {acc : List Token}
    {accCount : Nat} {cs : List Nat} {stop : { n : Nat // n ≤ bsL.size }}
    (hget : bsL[i]? = some 0x22)
    (hscan : scanCharsEnd bsL (i + 1) 0 = .ok (cs, stop)) :
    ∃ pv : ParsedRev i,
      parseStringRev bsL i acc accCount = .done pv ∧
      pv.tokens = Token.string ⟨i, stop.val⟩ :: acc ∧
      pv.count = accCount + 1 ∧
      pv.next = stop.val := by
  obtain ⟨kr, hkr, htok, hnx⟩ := parseKeyRev_done_of_scan hget hscan
  let S : ParsedRev i :=
    { tokens := kr.token :: acc, count := accCount + 1, next := kr.next,
      consumed := kr.consumed }
  have hstr : parseStringRev bsL i acc accCount = .done S := by
    rw [parseStringRev.eq_def, hkr]
  refine ⟨S, hstr, ?_, ?_, ?_⟩
  · show kr.token :: acc = Token.string ⟨i, stop.val⟩ :: acc
    rw [htok]
  · rfl
  · show kr.next = stop.val
    exact hnx

theorem parseStringRev_fail_of_scan_error {bsL : Bytes} {i : Nat} {acc : List Token}
    {accCount : Nat} {e : ScanError}
    (hget : bsL[i]? = some 0x22)
    (hscan : scanCharsEnd bsL (i + 1) 0 = .error e) :
    ∃ e' : ParseError, parseStringRev bsL i acc accCount = .fail e' := by
  obtain ⟨e', hk⟩ := parseKeyRev_fail_of_scan_error hget hscan
  rw [parseStringRev.eq_def, hk]
  exact ⟨e', rfl⟩

/-! ### The walk's string and key steps, as equations -/

theorem step_stringValue_cont (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : epAt ep n k < n)
    (hwalk : walkBody bs xp hi p (epAt ep n k) = .ok ()) :
    step l bs ep xp hi n .stringValue ⟨k, sp, frame, stk, p, out⟩ =
      .cont .afterValue ⟨k + 1, sp, frame, stk, p,
        recWord 10 p (epAt ep n k + 1) :: out⟩ := by
  simp [step, hwalk, Nat.not_le.mpr hclose]

theorem step_stringValue_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (r : PRefusal) (hclose : epAt ep n k < n)
    (hwalk : walkBody bs xp hi p (epAt ep n k) = .error r) :
    step l bs ep xp hi n .stringValue ⟨k, sp, frame, stk, p, out⟩ =
      .halt (.refused r) := by
  simp [step, hwalk, Nat.not_le.mpr hclose]

theorem step_stringValue_ended (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : n ≤ epAt ep n k) :
    step l bs ep xp hi n .stringValue ⟨k, sp, frame, stk, p, out⟩ =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p }) := by
  simp [step, hclose]

theorem step_keyBody_cont (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : epAt ep n k < n)
    (hwalk : walkBody bs xp hi p (epAt ep n k) = .ok ()) :
    step l bs ep xp hi n .keyBody ⟨k, sp, frame, stk, p, out⟩ =
      .cont .expectColon ⟨k + 1, sp, frame, stk, p,
        recWord 10 p (epAt ep n k + 1) :: out⟩ := by
  simp [step, hwalk, Nat.not_le.mpr hclose]

theorem step_keyBody_halt (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (r : PRefusal) (hclose : epAt ep n k < n)
    (hwalk : walkBody bs xp hi p (epAt ep n k) = .error r) :
    step l bs ep xp hi n .keyBody ⟨k, sp, frame, stk, p, out⟩ =
      .halt (.refused r) := by
  simp [step, hwalk, Nat.not_le.mpr hclose]

theorem step_keyBody_ended (l : Limits) (bs : List UInt8) (ep xp : List Nat)
    (hi : Bool) (n k sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hclose : n ≤ epAt ep n k) :
    step l bs ep xp hi n .keyBody ⟨k, sp, frame, stk, p, out⟩ =
      .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p }) := by
  simp [step, hclose]

theorem nonchar_test_c_true (cp : Nat) :
    (((cp ≥ 0xFDD0 && cp ≤ 0xFDEF) || ((cp &&& 0xFFFE) = 0xFFFE)) = true) ↔
      IsNoncharacter cp = true := by
  rw [Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (⟨h1, h2⟩ | h3)
    · exact (nonchar_test_c_iff cp).mp (Or.inl ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    · exact (nonchar_test_c_iff cp).mp (Or.inr (of_decide_eq_true h3))
  · intro h
    rcases (nonchar_test_c_iff cp).mpr h with h12 | h3
    · exact Or.inl ⟨decide_eq_true h12.1, decide_eq_true h12.2⟩
    · exact Or.inr (decide_eq_true h3)

theorem atB_eq_of_drop_cons {p : List UInt8} {i : Nat} {b : UInt8} {t : List UInt8}
    (h : p.drop i = b :: t) : atB p i = b := by
  unfold atB
  rw [List.getD_eq_getElem?_getD]
  have h0 : (p.drop i)[0]? = some b := by
    rw [h]
    rfl
  rw [List.getElem?_drop] at h0
  have hb : p[i]? = some b := by simpa using h0
  rw [hb]
  rfl

theorem atB_drop_succ {p : List UInt8} {i : Nat} {b : UInt8} {t : List UInt8}
    (h : p.drop i = b :: t) : p.drop (i + 1) = t := by
  have hh : p.drop (i + 1) = (p.drop i).drop 1 :=
    (List.drop_drop (i := 1) (j := i) (l := p)).symm
  rw [hh, h]
  rfl

theorem findCand_eq_of_le {p : List UInt8} {i : Nat} (h : p.length ≤ i) :
    ∀ f, findCand p i f = i
  | 0 => rfl
  | f + 1 => by
      conv => lhs; rw [findCand.eq_2]
      have hif : ¬ ((decide (i < p.length) && decide (atB p i < (0xED : UInt8))) = true) := by
        simp [Nat.not_lt.mpr h]
      rw [if_neg hif]

theorem findCand_eq_self {p : List UInt8} {i : Nat} (h : ¬ atB p i < (0xED : UInt8)) :
    ∀ f, findCand p i f = i
  | 0 => rfl
  | f + 1 => by
      conv => lhs; rw [findCand.eq_2]
      have hif : ¬ ((decide (i < p.length) && decide (atB p i < (0xED : UInt8))) = true) := by
        simp [h]
      rw [if_neg hif]

theorem findCand_spec (p : List UInt8) (f i : Nat) (hi : i ≤ p.length)
    (hf : p.length - i ≤ f) :
    i ≤ findCand p i f ∧ findCand p i f ≤ p.length ∧
      (∀ k, i ≤ k → k < findCand p i f → atB p k < (0xED : UInt8)) ∧
      (findCand p i f = p.length ∨ (0xED : UInt8) ≤ atB p (findCand p i f)) := by
  induction f generalizing i with
  | zero =>
      have hie : i = p.length := by omega
      subst hie
      have hfr : findCand p p.length 0 = p.length := rfl
      rw [hfr]
      refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, Or.inl rfl⟩
      intro k hk1 hk2
      omega
  | succ f ih =>
      rw [findCand.eq_2]
      by_cases hin : i < p.length
      · by_cases hb : atB p i < (0xED : UInt8)
        · have htrue : (decide (i < p.length) && decide (atB p i < (0xED : UInt8))) = true := by
            simp [hin, hb]
          rw [if_pos htrue]
          have hi' : i + 1 ≤ p.length := hin
          have hf' : p.length - (i + 1) ≤ f := by omega
          have hres := ih (i + 1) hi' hf'
          obtain ⟨a1, a2, a3, a4⟩ := hres
          refine ⟨by omega, a2, ?_, a4⟩
          intro k hk1 hk2
          rcases Nat.lt_or_ge k (i + 1) with hk | hk
          · have hki : k = i := by omega
            subst hki; exact hb
          · exact a3 k hk hk2
        · have hfalse : ¬ ((decide (i < p.length) && decide (atB p i < (0xED : UInt8))) = true) := by
            simp [hin, hb]
          rw [if_neg hfalse]
          exact ⟨Nat.le_refl _, Nat.le_of_lt hin, by intro k hk1 hk2; omega,
            Or.inr (Nat.not_lt.mp hb)⟩
      · have hie : i = p.length := by omega
        subst hie
        have hfalse : ¬ ((decide (p.length < p.length) && decide (atB p p.length < (0xED : UInt8))) = true) := by
          simp
        rw [if_neg hfalse]
        exact ⟨Nat.le_refl _, Nat.le_refl _, by intro k hk1 hk2; omega, Or.inl rfl⟩

theorem findCand_unique {p : List UInt8} {i j j' : Nat}
    (h1 : i ≤ j) (h2 : j ≤ p.length)
    (h3 : ∀ k, i ≤ k → k < j → atB p k < (0xED : UInt8))
    (h4 : j = p.length ∨ (0xED : UInt8) ≤ atB p j)
    (h1' : i ≤ j') (h2' : j' ≤ p.length)
    (h3' : ∀ k, i ≤ k → k < j' → atB p k < (0xED : UInt8))
    (h4' : j' = p.length ∨ (0xED : UInt8) ≤ atB p j')
    : j = j' := by
  rcases Nat.lt_trichotomy j j' with h | h | h
  · have hjn : j ≠ p.length := by omega
    rcases h4 with h4 | h4
    · exact absurd h4 hjn
    · exact absurd (h3' j h1 h) (Nat.not_lt.mpr h4)
  · exact h
  · have hjn : j' ≠ p.length := by omega
    rcases h4' with h4' | h4'
    · exact absurd h4' hjn
    · exact absurd (h3 j' h1' h) (Nat.not_lt.mpr h4')

theorem findCand_skip {p : List UInt8} {i i' : Nat}
    (hi : i ≤ p.length) (hi' : i' ≤ p.length) (hii : i ≤ i')
    (hbytes : ∀ k, i ≤ k → k < i' → atB p k < (0xED : UInt8)) :
    findCand p i p.length = findCand p i' p.length := by
  obtain ⟨a1, a2, a3, a4⟩ := findCand_spec p p.length i hi (Nat.sub_le _ _)
  obtain ⟨b1, b2, b3, b4⟩ := findCand_spec p p.length i' hi' (Nat.sub_le _ _)
  have hjge : i' ≤ findCand p i p.length := by
    rcases Nat.lt_or_ge (findCand p i p.length) i' with hlt | hge
    · rcases a4 with h4 | h4
      · omega
      · exact absurd (hbytes _ a1 hlt) (Nat.not_lt.mpr h4)
    · exact hge
  exact findCand_unique hjge a2 (fun k hk1 hk2 => a3 k (Nat.le_trans hii hk1) hk2) a4 b1 b2 b3 b4

theorem bodyScanGo_skip {p : List UInt8} {i i' f : Nat} {acc : ProducerBodyScan}
    (hfind : findCand p i p.length = findCand p i' p.length) :
    bodyScanGo p f i acc = bodyScanGo p f i' acc := by
  cases f with
  | zero => rw [bodyScanGo.eq_1, bodyScanGo.eq_1]
  | succ f => rw [bodyScanGo.eq_2, bodyScanGo.eq_2, hfind]

theorem bsg_ed_sur {p : List UInt8} {i f : Nat} {acc : ProducerBodyScan}
    {b1 b2 : UInt8} {t2 : List UInt8}
    (hdrop : p.drop i = 0xED :: b1 :: b2 :: t2)
    (h1 : (0xA0 : UInt8) ≤ b1) (h2 : b1 ≤ (0xBF : UInt8)) :
    bodyScanGo p (f + 1) i acc = { acc with sur := some i } := by
  have hin : i < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hin1 : i + 1 < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p i = 0xED := atB_eq_of_drop_cons hdrop
  have hdrop1 : p.drop (i + 1) = b1 :: b2 :: t2 := atB_drop_succ hdrop
  have hatb1 : atB p (i + 1) = b1 := atB_eq_of_drop_cons hdrop1
  have hfind : findCand p i p.length = i := findCand_eq_self (by rw [hatb]; decide) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hatb1, hin1, h1, h2]

theorem bsg_three {p : List UInt8} {i f : Nat} {acc : ProducerBodyScan}
    {b0 b1 b2 : UInt8} {t2 : List UInt8}
    (hdrop : p.drop i = b0 :: b1 :: b2 :: t2)
    (hne : b0 ≠ (0xED : UInt8)) (hge : (0xED : UInt8) ≤ b0) (hlt : b0 < (0xF0 : UInt8)) :
    bodyScanGo p (f + 1) i acc =
      bodyScanGo p f (i + 3)
        (if (((producerCp3 b0 b1 b2 ≥ 0xFDD0 && producerCp3 b0 b1 b2 ≤ 0xFDEF) ||
              ((producerCp3 b0 b1 b2 &&& 0xFFFE) = 0xFFFE)) = true) then
           (if acc.nc.isSome = true then acc else { acc with nc := some i })
         else acc) := by
  have hin : i < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hin2 : i + 2 < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p i = b0 := atB_eq_of_drop_cons hdrop
  have hdrop1 : p.drop (i + 1) = b1 :: b2 :: t2 := atB_drop_succ hdrop
  have hdrop2 : p.drop (i + 2) = b2 :: t2 := atB_drop_succ hdrop1
  have hatb1 : atB p (i + 1) = b1 := atB_eq_of_drop_cons hdrop1
  have hatb2 : atB p (i + 2) = b2 := atB_eq_of_drop_cons hdrop2
  have hfind : findCand p i p.length = i := findCand_eq_self (by rw [hatb]; exact Nat.not_lt.mpr hge) p.length
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hatb1, hatb2, hne, hlt, hin2]

theorem bsg_four {p : List UInt8} {i f : Nat} {acc : ProducerBodyScan}
    {b0 b1 b2 b3 : UInt8} {t3 : List UInt8}
    (hdrop : p.drop i = b0 :: b1 :: b2 :: b3 :: t3)
    (hne : b0 ≠ (0xED : UInt8)) (hf0 : ¬ b0 < (0xF0 : UInt8)) (hlt : b0 < (0xF5 : UInt8)) :
    bodyScanGo p (f + 1) i acc =
      bodyScanGo p f (i + 4)
        (if (decide (0xD800 ≤ producerCp4 b0 b1 b2 b3) &&
              decide (producerCp4 b0 b1 b2 b3 ≤ 0xDFFF)) = true then
           { acc with sur := some i }
         else if (((producerCp4 b0 b1 b2 b3 ≥ 0xFDD0 && producerCp4 b0 b1 b2 b3 ≤ 0xFDEF) ||
              ((producerCp4 b0 b1 b2 b3 &&& 0xFFFE) = 0xFFFE)) = true) then
           (if acc.nc.isSome = true then acc else { acc with nc := some i })
         else acc) := by
  have hin : i < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hin3 : i + 3 < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p i = b0 := atB_eq_of_drop_cons hdrop
  have hdrop1 : p.drop (i + 1) = b1 :: b2 :: b3 :: t3 := atB_drop_succ hdrop
  have hdrop2 : p.drop (i + 2) = b2 :: b3 :: t3 := atB_drop_succ hdrop1
  have hdrop3 : p.drop (i + 3) = b3 :: t3 := atB_drop_succ hdrop2
  have hatb1 : atB p (i + 1) = b1 := atB_eq_of_drop_cons hdrop1
  have hatb2 : atB p (i + 2) = b2 := atB_eq_of_drop_cons hdrop2
  have hatb3 : atB p (i + 3) = b3 := atB_eq_of_drop_cons hdrop3
  have hfind : findCand p i p.length = i := by
    apply findCand_eq_self
    rw [hatb]
    have hf0' : (0xF0 : UInt8) ≤ b0 := Nat.not_lt.mp hf0
    exact Nat.not_lt.mpr (UInt8.le_trans (by decide) hf0')
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hatb1, hatb2, hatb3, hne, hf0, hlt, hin3]


theorem bsg_ed_nosur {p : List UInt8} {i f : Nat} {acc : ProducerBodyScan}
    {b1 b2 : UInt8} {t2 : List UInt8}
    (hdrop : p.drop i = 0xED :: b1 :: b2 :: t2)
    (hne : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8))) :
    bodyScanGo p (f + 1) i acc = bodyScanGo p f (i + 3) acc := by
  have hin : i < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hin1 : i + 1 < p.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hatb : atB p i = 0xED := atB_eq_of_drop_cons hdrop
  have hdrop1 : p.drop (i + 1) = b1 :: b2 :: t2 := atB_drop_succ hdrop
  have hatb1 : atB p (i + 1) = b1 := atB_eq_of_drop_cons hdrop1
  have hfind : findCand p i p.length = i := findCand_eq_self (by rw [hatb]; decide) p.length
  have hcond : ¬ ((decide (i + 1 < p.length) && decide ((0xA0 : UInt8) ≤ b1) &&
      decide (b1 ≤ (0xBF : UInt8))) = true) := by
    simp [hin1, hne]
  rw [bodyScanGo.eq_2, hfind]
  simp [hin, hatb, hatb1, hcond]

/-- A clean (non-surrogate, non-noncharacter) character at the scan's front
extends both verdict accumulators. -/
theorem clean_concl {A B : ProducerBodyScan} {cpsPre cps' : List Nat} {c : Nat}
    (hc_sur : IsSurrogateCp c = false)
    (ih : (B.sur.isSome = true ↔ A.sur.isSome = true ∨ HasSurrogate cps') ∧
          (B.sur = none →
             (B.nc.isSome = true ↔
                HasNonchar (cpsPre ++ [c] ++ cps'.takeWhile NotSurrogate)))) :
    (B.sur.isSome = true ↔ A.sur.isSome = true ∨ HasSurrogate (c :: cps')) ∧
    (B.sur = none →
       (B.nc.isSome = true ↔
          HasNonchar (cpsPre ++ (c :: cps').takeWhile NotSurrogate))) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hR
      rcases ih.1.mp hR with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ((clean_sur_rhs hc_sur).mpr h2)
    · intro h
      apply ih.1.mpr
      rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ((clean_sur_rhs hc_sur).mp h2)
  · intro hnone
    exact (ih.2 hnone).trans (clean_nonchar_rhs hc_sur).symm

/-- A clean character at the scan's front is skipped without changing the
accumulated verdicts. -/
theorem go_step_clean {p : List UInt8} {i j f : Nat} {acc : ProducerBodyScan}
    {cpsPre cps' : List Nat} {c : Nat}
    (hstep : bodyScanGo p (f + 1) i acc = bodyScanGo p f j acc)
    (hc_sur : IsSurrogateCp c = false)
    (ih : ((bodyScanGo p f j acc).sur.isSome = true ↔
             acc.sur.isSome = true ∨ HasSurrogate cps') ∧
          ((bodyScanGo p f j acc).sur = none →
             ((bodyScanGo p f j acc).nc.isSome = true ↔
                HasNonchar (cpsPre ++ [c] ++ cps'.takeWhile NotSurrogate)))) :
    ((bodyScanGo p (f + 1) i acc).sur.isSome = true ↔
        acc.sur.isSome = true ∨ HasSurrogate (c :: cps')) ∧
    ((bodyScanGo p (f + 1) i acc).sur = none →
       ((bodyScanGo p (f + 1) i acc).nc.isSome = true ↔
          HasNonchar (cpsPre ++ (c :: cps').takeWhile NotSurrogate))) := by
  rw [hstep]
  exact clean_concl hc_sur ih

theorem bodyScanGo_spec (p : List UInt8) (i f : Nat) (acc : ProducerBodyScan)
    (cpsPre cps : List Nat)
    (hi : i ≤ p.length)
    (hread : escapeCodePoints (p.drop i) = some cps)
    (hnc : acc.nc.isSome = true ↔ HasNonchar cpsPre)
    (hfuel : p.length - i + 1 ≤ f) :
    ((bodyScanGo p f i acc).sur.isSome = true ↔
        acc.sur.isSome = true ∨ HasSurrogate cps) ∧
    ((bodyScanGo p f i acc).sur = none →
      ((bodyScanGo p f i acc).nc.isSome = true ↔
        HasNonchar (cpsPre ++ cps.takeWhile NotSurrogate))) := by
  induction cps generalizing i f acc cpsPre with
  | nil =>
      have hnil : p.drop i = [] := escapeCodePoints_eq_some_nil hread
      have hge : p.length ≤ i := by
        have hlen := congrArg List.length hnil
        simp at hlen
        omega
      have hie : i = p.length := by omega
      subst hie
      cases f with
      | zero =>
          rw [bodyScanGo.eq_1]
          constructor
          · simp [HasSurrogate]
          · intro _
            simpa using hnc
      | succ f =>
          rw [bodyScanGo.eq_2]
          have hfr : findCand p p.length p.length = p.length :=
            findCand_eq_of_le (Nat.le_refl _) p.length
          rw [hfr]
          have hlt : ¬ (p.length < p.length) := by omega
          rw [if_neg hlt]
          constructor
          · simp [HasSurrogate]
          · intro _
            simpa using hnc
  | cons c cps' ih =>
      cases f with
      | zero => omega
      | succ f =>
          cases hdrop : p.drop i with
          | nil =>
              rw [hdrop] at hread
              simp [escapeCodePoints, escapeCodePointsGo] at hread
          | cons b0 t =>
              rw [hdrop] at hread
              obtain ⟨c0, rest, cps'', hd, hread', hcps⟩ := escapeCodePoints_cons_some hread
              simp only [List.cons.injEq] at hcps
              obtain ⟨rfl, rfl⟩ := hcps
              have hin : i < p.length := by
                have hlen := congrArg List.length hdrop
                simp at hlen
                omega
              have hatb : atB p i = b0 := atB_eq_of_drop_cons hdrop
              by_cases h80 : b0 < (0x80 : UInt8)
              · -- one byte
                simp [decodeHead, h80] at hd
                obtain ⟨hc, hr⟩ := hd
                have hdrop1 : p.drop (i + 1) = rest := by
                  rw [atB_drop_succ hdrop, hr]
                have hinL : i + 1 ≤ p.length := by
                  have hlen := congrArg List.length hdrop
                  simp at hlen
                  omega
                have hb0lt : b0.toNat < 0x80 := by
                  have := UInt8.lt_iff_toNat_lt.mp h80
                  simpa using this
                have hc_sur : IsSurrogateCp c = false := by
                  apply isSurrogateCp_false_of_lt_d800
                  rw [← hc]; omega
                have hc_nc : IsNoncharacter c = false := by
                  apply isNoncharacter_false_of_lt_fdd0
                  rw [← hc]; omega
                have hbytes : ∀ k, i ≤ k → k < i + 1 → atB p k < (0xED : UInt8) := by
                  intro k hk1 hk2
                  have hki : k = i := by omega
                  subst hki
                  rw [hatb]
                  exact UInt8.lt_trans h80 (by decide)
                have hread1 : escapeCodePoints (p.drop (i + 1)) = some cps' := by
                  rw [hdrop1]; exact hread'
                have hfuel' : p.length - (i + 1) + 1 ≤ f + 1 := by omega
                have hfind := findCand_skip (i := i) (i' := i + 1) hi hinL (by omega) hbytes
                rw [bodyScanGo_skip hfind]
                have ihres := ih (i := i + 1) (f := f + 1) (acc := acc)
                  (cpsPre := cpsPre ++ [c]) hinL hread1
                  (clean_prefix_nonchar hnc hc_nc) hfuel'
                exact clean_concl hc_sur ihres
              · by_cases hc2 : b0 < (0xC2 : UInt8)
                · exfalso; simpa [decodeHead, h80, hc2] using hd
                · by_cases he0 : b0 < (0xE0 : UInt8)
                  · -- two bytes
                    cases t with
                    | nil => exfalso; simpa [decodeHead, h80, hc2, he0] using hd
                    | cons b1 t1 =>
                        by_cases ht : IsUtf8Tail b1 = true
                        · simp [decodeHead, h80, hc2, he0, ht] at hd
                          obtain ⟨hc, hr⟩ := hd
                          have hdrop1 : p.drop (i + 1) = b1 :: t1 := atB_drop_succ hdrop
                          have hdrop2 : p.drop (i + 2) = rest := by
                            rw [atB_drop_succ hdrop1, hr]
                          have hinL : i + 2 ≤ p.length := by
                            have hlen := congrArg List.length hdrop
                            simp at hlen; omega
                          have hb1r := (isUtf8Tail_iff b1).mp ht
                          have hb0lo0 : (0xC2 : UInt8) ≤ b0 := Nat.not_lt.mp hc2
                          have hb0lo : (0xC2 : Nat) ≤ b0.toNat := UInt8.le_iff_toNat_le.mp hb0lo0
                          have hb0hi : b0.toNat < 0xE0 := by
                            have h := UInt8.lt_iff_toNat_lt.mp he0
                            simpa using h
                          have hc_sur : IsSurrogateCp c = false := by
                            apply isSurrogateCp_false_of_lt_d800
                            rw [← hc]; omega
                          have hc_nc : IsNoncharacter c = false := by
                            apply isNoncharacter_false_of_lt_fdd0
                            rw [← hc]; omega
                          have hb1ltED : b1 < (0xED : UInt8) := by
                            rw [UInt8.lt_iff_toNat_lt]; simp; omega
                          have hatb1 : atB p (i + 1) = b1 := atB_eq_of_drop_cons hdrop1
                          have hbytes : ∀ k, i ≤ k → k < i + 2 → atB p k < (0xED : UInt8) := by
                            intro k hk1 hk2
                            rcases Nat.lt_or_ge k (i + 1) with hk | hk
                            · have hki : k = i := by omega
                              subst hki; rw [hatb]
                              exact UInt8.lt_trans he0 (by decide)
                            · have hki : k = i + 1 := by omega
                              subst hki; rw [hatb1]; exact hb1ltED
                          have hread2 : escapeCodePoints (p.drop (i + 2)) = some cps' := by
                            rw [hdrop2]; exact hread'
                          have hfuel' : p.length - (i + 2) + 1 ≤ f + 1 := by omega
                          have hfind := findCand_skip (i := i) (i' := i + 2) hi hinL (by omega) hbytes
                          rw [bodyScanGo_skip hfind]
                          have ihres := ih (i := i + 2) (f := f + 1) (acc := acc)
                            (cpsPre := cpsPre ++ [c]) hinL hread2
                            (clean_prefix_nonchar hnc hc_nc) hfuel'
                          exact clean_concl hc_sur ihres
                        · exfalso; simpa [decodeHead, h80, hc2, he0, ht] using hd
                  · by_cases hf0 : b0 < (0xF0 : UInt8)
                    · -- three bytes
                      cases t with
                      | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0] using hd
                      | cons b1 t1 =>
                          cases t1 with
                          | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0] using hd
                          | cons b2 t2 =>
                              by_cases ht : (IsUtf8Tail b1 && IsUtf8Tail b2) = true
                              · have ht1 : IsUtf8Tail b1 = true := (Bool.and_eq_true_iff.mp ht).1
                                have ht2 : IsUtf8Tail b2 = true := (Bool.and_eq_true_iff.mp ht).2
                                simp [decodeHead, h80, hc2, he0, hf0, ht1, ht2] at hd
                                obtain ⟨hc, hrest⟩ := hd
                                have hdrop1 : p.drop (i + 1) = b1 :: b2 :: t2 := atB_drop_succ hdrop
                                have hdrop2 : p.drop (i + 2) = b2 :: t2 := atB_drop_succ hdrop1
                                have hdrop3 : p.drop (i + 3) = t2 := atB_drop_succ hdrop2
                                have hread3 : escapeCodePoints (p.drop (i + 3)) = some cps' := by
                                  rw [hdrop3, hrest]; exact hread'
                                have hin3 : i + 3 ≤ p.length := by
                                  have hlen := congrArg List.length hdrop
                                  simp at hlen; omega
                                have hatb1 : atB p (i + 1) = b1 := atB_eq_of_drop_cons hdrop1
                                have hatb2 : atB p (i + 2) = b2 := atB_eq_of_drop_cons hdrop2
                                have hb1r := (isUtf8Tail_iff b1).mp ht1
                                have hb2r := (isUtf8Tail_iff b2).mp ht2
                                have hb0ge0 : (0xE0 : UInt8) ≤ b0 := Nat.not_lt.mp he0
                                have hb0ge : (0xE0 : Nat) ≤ b0.toNat := UInt8.le_iff_toNat_le.mp hb0ge0
                                have hb0le : b0.toNat ≤ 0xEF := by
                                  rw [UInt8.lt_iff_toNat_lt] at hf0; simp at hf0; omega
                                have hcp : c = cp3 b0 b1 b2 := by
                                  rw [← hc]
                                  exact (cp3_eq b0 b1 b2 hb0ge hb0le hb1r.1 hb1r.2 hb2r.1 hb2r.2).symm
                                have hcp3 : producerCp3 b0 b1 b2 = c := by
                                  rw [show producerCp3 b0 b1 b2 = cp3 b0 b1 b2 from rfl, ← hcp]
                                by_cases hlted : b0 < (0xED : UInt8)
                                · -- three-byte lead below 0xED: skipped
                                  have hc_sur : IsSurrogateCp c = false := by
                                    rw [← hc]
                                    apply isSurrogateCp_false_of_lt_d800
                                    have hb0 : b0.toNat ≤ 0xEC := by
                                      rw [UInt8.lt_iff_toNat_lt] at hlted; simp at hlted; omega
                                    omega
                                  have hc_nc : IsNoncharacter c = false := by
                                    rw [← hc]
                                    apply isNoncharacter_false_of_lt_fdd0
                                    have hb0 : b0.toNat ≤ 0xEC := by
                                      rw [UInt8.lt_iff_toNat_lt] at hlted; simp at hlted; omega
                                    omega
                                  have hb1lt : b1 < (0xED : UInt8) := by
                                    rw [UInt8.lt_iff_toNat_lt]; simp; omega
                                  have hb2lt : b2 < (0xED : UInt8) := by
                                    rw [UInt8.lt_iff_toNat_lt]; simp; omega
                                  have hbytes : ∀ k, i ≤ k → k < i + 3 → atB p k < (0xED : UInt8) := by
                                    intro k hk1 hk2
                                    rcases Nat.lt_or_ge k (i + 1) with hk | hk
                                    · have hki : k = i := by omega
                                      subst hki; rw [hatb]; exact hlted
                                    · rcases Nat.lt_or_ge k (i + 2) with hk' | hk'
                                      · have hki : k = i + 1 := by omega
                                        subst hki; rw [hatb1]; exact hb1lt
                                      · have hki : k = i + 2 := by omega
                                        subst hki; rw [hatb2]; exact hb2lt
                                  have hfuel' : p.length - (i + 3) + 1 ≤ f + 1 := by omega
                                  have hfind := findCand_skip (i := i) (i' := i + 3) hi hin3 (by omega) hbytes
                                  rw [bodyScanGo_skip hfind]
                                  have ihres := ih (i := i + 3) (f := f + 1) (acc := acc)
                                    (cpsPre := cpsPre ++ [c]) hin3 hread3
                                    (clean_prefix_nonchar hnc hc_nc) hfuel'
                                  exact clean_concl hc_sur ihres
                                · have hgeed : (0xED : UInt8) ≤ b0 := Nat.not_lt.mp hlted
                                  by_cases heq : b0 = (0xED : UInt8)
                                  · -- 0xED: the surrogate check
                                    have hb0eq : b0.toNat = 0xED := by simp [heq]
                                    by_cases hs : (0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)
                                    · have hs1 : (0xA0 : Nat) ≤ b1.toNat :=
                                        UInt8.le_iff_toNat_le.mp hs.1
                                      have hs2 : b1.toNat ≤ (0xBF : Nat) :=
                                        UInt8.le_iff_toNat_le.mp hs.2
                                      have hsurc : IsSurrogateCp c = true := by
                                        rw [isSurrogateCp_iff, ← hc]; omega
                                      have hdropED : p.drop i = (0xED : UInt8) :: b1 :: b2 :: t2 := by
                                        rw [hdrop, heq]
                                      rw [bsg_ed_sur hdropED hs.1 hs.2]
                                      constructor
                                      · rw [hasSurrogate_cons]; simp [hsurc]
                                      · intro hnone
                                        exact absurd hnone (by simp)
                                    · have hs' : ¬ ((0xA0 : UInt8) ≤ b1 ∧ b1 ≤ (0xBF : UInt8)) := hs
                                      have hltA : ¬ ((0xA0 : UInt8) ≤ b1) := by
                                        intro hle
                                        exact hs' ⟨hle, by
                                          rw [UInt8.le_iff_toNat_le]; simpa using hb1r.2⟩
                                      have hltAn : b1.toNat < 0xA0 := by
                                        rw [UInt8.not_le] at hltA
                                        rw [UInt8.lt_iff_toNat_lt] at hltA
                                        simpa using hltA
                                      have hc_sur : IsSurrogateCp c = false := by
                                        rw [← hc]
                                        apply isSurrogateCp_false_of_lt_d800
                                        omega
                                      have hc_nc : IsNoncharacter c = false := by
                                        rw [← hc]
                                        apply isNoncharacter_false_of_lt_fdd0
                                        omega
                                      have hdropED : p.drop i = (0xED : UInt8) :: b1 :: b2 :: t2 := by
                                        rw [hdrop, heq]
                                      have hfuel' : p.length - (i + 3) + 1 ≤ f := by omega
                                      have ihres := ih (i := i + 3) (f := f) (acc := acc)
                                        (cpsPre := cpsPre ++ [c]) hin3 hread3
                                        (clean_prefix_nonchar hnc hc_nc) hfuel'
                                      exact go_step_clean (bsg_ed_nosur (f := f) hdropED hs') hc_sur ihres
                                  · -- 0xEE..0xEF: the three-byte noncharacter check
                                    have hc_sur : IsSurrogateCp c = false := by
                                      rw [← hc]
                                      apply isSurrogateCp_false_of_ge_e000
                                      have hb0 : 0xEE ≤ b0.toNat := by
                                        rw [UInt8.le_iff_toNat_le] at hgeed; simp at hgeed
                                        have hne : b0.toNat ≠ 0xED := by
                                          intro h
                                          exact heq (by apply UInt8.toNat_inj.mp; simpa using h)
                                        omega
                                      omega
                                    have htest : ((((producerCp3 b0 b1 b2 ≥ 0xFDD0 &&
                                        producerCp3 b0 b1 b2 ≤ 0xFDEF) ||
                                        ((producerCp3 b0 b1 b2 &&& 0xFFFE) = 0xFFFE)) = true) ↔
                                        IsNoncharacter c = true) := by
                                      rw [hcp3]; exact nonchar_test_c_true c
                                    rw [bsg_three hdrop heq hgeed hf0]
                                    by_cases hnc_c : IsNoncharacter c = true
                                    · have ht : ((((producerCp3 b0 b1 b2 ≥ 0xFDD0 &&
                                          producerCp3 b0 b1 b2 ≤ 0xFDEF) ||
                                          ((producerCp3 b0 b1 b2 &&& 0xFFFE) = 0xFFFE)) = true)) :=
                                        htest.mpr hnc_c
                                      rw [if_pos ht]
                                      have hc_sur' : IsSurrogateCp c = false :=
                                        isSurrogateCp_false_of_isNoncharacter hnc_c
                                      have hfuel' : p.length - (i + 3) + 1 ≤ f := by omega
                                      by_cases hsome : acc.nc.isSome = true
                                      · rw [if_pos hsome]
                                        have hnc' : acc.nc.isSome = true ↔
                                            HasNonchar (cpsPre ++ [c]) :=
                                          ⟨fun _ => nonchar_prefix hnc_c, fun _ => hsome⟩
                                        have ihres := ih (i := i + 3) (f := f) (acc := acc)
                                          (cpsPre := cpsPre ++ [c]) hin3 hread3 hnc' hfuel'
                                        exact clean_concl hc_sur' ihres
                                      · rw [if_neg hsome]
                                        have hnc' : ({ acc with nc := some i } : ProducerBodyScan).nc.isSome = true ↔
                                            HasNonchar (cpsPre ++ [c]) :=
                                          ⟨fun _ => nonchar_prefix hnc_c, fun _ => rfl⟩
                                        have ihres := ih (i := i + 3) (f := f)
                                          (acc := { acc with nc := some i })
                                          (cpsPre := cpsPre ++ [c]) hin3 hread3 hnc' hfuel'
                                        exact clean_concl hc_sur' ihres
                                    · have ht : ¬ ((((producerCp3 b0 b1 b2 ≥ 0xFDD0 &&
                                          producerCp3 b0 b1 b2 ≤ 0xFDEF) ||
                                          ((producerCp3 b0 b1 b2 &&& 0xFFFE) = 0xFFFE)) = true)) := by
                                        intro h; exact hnc_c (htest.mp h)
                                      rw [if_neg ht]
                                      have hc_nc : IsNoncharacter c = false := by
                                        cases h : IsNoncharacter c <;> simp_all
                                      have hnc' := clean_prefix_nonchar hnc hc_nc
                                      have hfuel' : p.length - (i + 3) + 1 ≤ f := by omega
                                      have ihres := ih (i := i + 3) (f := f) (acc := acc)
                                        (cpsPre := cpsPre ++ [c]) hin3 hread3 hnc' hfuel'
                                      exact clean_concl hc_sur ihres
                              · exfalso; simpa [decodeHead, h80, hc2, he0, hf0, ht] using hd
                    · have hf5 : b0 < (0xF5 : UInt8) := by
                        by_cases h : b0 < (0xF5 : UInt8)
                        · exact h
                        · exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, h])
                      -- four bytes
                      cases t with
                        | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0, hf5] using hd
                        | cons b1 t1 =>
                            cases t1 with
                            | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0, hf5] using hd
                            | cons b2 t2 =>
                                cases t2 with
                                | nil => exfalso; simpa [decodeHead, h80, hc2, he0, hf0, hf5] using hd
                                | cons b3 t3 =>
                                    have ht1 : IsUtf8Tail b1 = true := by
                                      by_cases h : IsUtf8Tail b1 = true
                                      · exact h
                                      · exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, hf5, h])
                                    have ht2 : IsUtf8Tail b2 = true := by
                                      by_cases h : IsUtf8Tail b2 = true
                                      · exact h
                                      · exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1, h])
                                    have ht3 : IsUtf8Tail b3 = true := by
                                      by_cases h : IsUtf8Tail b3 = true
                                      · exact h
                                      · exact absurd hd (by simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1, ht2, h])
                                    simp [decodeHead, h80, hc2, he0, hf0, hf5, ht1, ht2, ht3] at hd
                                    obtain ⟨hc, hrest⟩ := hd
                                    have hdrop1 : p.drop (i + 1) = b1 :: b2 :: b3 :: t3 :=
                                      atB_drop_succ hdrop
                                    have hdrop2 : p.drop (i + 2) = b2 :: b3 :: t3 :=
                                      atB_drop_succ hdrop1
                                    have hdrop3 : p.drop (i + 3) = b3 :: t3 :=
                                      atB_drop_succ hdrop2
                                    have hdrop4 : p.drop (i + 4) = t3 :=
                                      atB_drop_succ hdrop3
                                    have hread4 : escapeCodePoints (p.drop (i + 4)) = some cps' := by
                                      rw [hdrop4, hrest]; exact hread'
                                    have hin4 : i + 4 ≤ p.length := by
                                      have hlen := congrArg List.length hdrop
                                      simp at hlen; omega
                                    have hb1r := (isUtf8Tail_iff b1).mp ht1
                                    have hb2r := (isUtf8Tail_iff b2).mp ht2
                                    have hb3r := (isUtf8Tail_iff b3).mp ht3
                                    have hb0le : b0.toNat ≤ 0xF4 := by
                                      rw [UInt8.lt_iff_toNat_lt] at hf5; simp at hf5; omega
                                    have hb0ge : 0xF0 ≤ b0.toNat := by
                                      rw [UInt8.lt_iff_toNat_lt] at hf0; simp at hf0; omega
                                    have hcp : c = cp4 b0 b1 b2 b3 := by
                                      rw [← hc]
                                      exact (cp4_eq b0 b1 b2 b3 hb0ge hb0le hb1r.1 hb1r.2
                                        hb2r.1 hb2r.2 hb3r.1 hb3r.2).symm
                                    have hcp4 : producerCp4 b0 b1 b2 b3 = c := by
                                      rw [show producerCp4 b0 b1 b2 b3 = cp4 b0 b1 b2 b3 from rfl,
                                        ← hcp]
                                    have hne4 : b0 ≠ (0xED : UInt8) := by
                                      intro h
                                      rw [h] at hf0
                                      exact absurd (by decide : (0xED : UInt8) < 0xF0) hf0
                                    have hsurtest : ((decide (0xD800 ≤ producerCp4 b0 b1 b2 b3) &&
                                        decide (producerCp4 b0 b1 b2 b3 ≤ 0xDFFF)) = true) ↔
                                        IsSurrogateCp c = true := by
                                      rw [hcp4, surrogate_test_c_eq c]
                                    have htest : ((((producerCp4 b0 b1 b2 b3 ≥ 0xFDD0 &&
                                        producerCp4 b0 b1 b2 b3 ≤ 0xFDEF) ||
                                        ((producerCp4 b0 b1 b2 b3 &&& 0xFFFE) = 0xFFFE)) = true) ↔
                                        IsNoncharacter c = true) := by
                                      rw [hcp4]; exact nonchar_test_c_true c
                                    rw [bsg_four hdrop hne4 hf0 hf5]
                                    by_cases hsurc : IsSurrogateCp c = true
                                    · have ht : ((decide (0xD800 ≤ producerCp4 b0 b1 b2 b3) &&
                                          decide (producerCp4 b0 b1 b2 b3 ≤ 0xDFFF)) = true) := hsurtest.mpr hsurc
                                      rw [if_pos ht]
                                      have hnc_c : IsNoncharacter c = false := by
                                        cases h : IsNoncharacter c with
                                        | false => rfl
                                        | true =>
                                            exact absurd (isSurrogateCp_false_of_isNoncharacter h)
                                              (by simp [hsurc])
                                      have hnc' : ({ acc with sur := some i } : ProducerBodyScan).nc.isSome = true ↔
                                          HasNonchar (cpsPre ++ [c]) :=
                                        clean_prefix_nonchar hnc hnc_c
                                      have hfuel' : p.length - (i + 4) + 1 ≤ f := by omega
                                      have ihres := ih (i := i + 4) (f := f)
                                        (acc := { acc with sur := some i })
                                        (cpsPre := cpsPre ++ [c]) hin4 hread4 hnc' hfuel'
                                      have hmono : (bodyScanGo p f (i + 4)
                                          ({ acc with sur := some i } : ProducerBodyScan)).sur.isSome = true :=
                                        ihres.1.mpr (Or.inl (by simp))
                                      constructor
                                      · constructor
                                        · intro _
                                          exact Or.inr ((hasSurrogate_cons).mpr (Or.inl hsurc))
                                        · intro _
                                          exact hmono
                                      · intro hnone
                                        rw [hnone] at hmono
                                        exact absurd hmono (by simp)
                                    · have hsurnot : ¬ ((decide (0xD800 ≤ producerCp4 b0 b1 b2 b3) &&
                                          decide (producerCp4 b0 b1 b2 b3 ≤ 0xDFFF)) = true) := by
                                        intro h; exact hsurc (hsurtest.mp h)
                                      rw [if_neg hsurnot]
                                      have hc_sur : IsSurrogateCp c = false := by
                                        cases h : IsSurrogateCp c <;> simp_all
                                      by_cases hnc_c : IsNoncharacter c = true
                                      · have ht : ((((producerCp4 b0 b1 b2 b3 ≥ 0xFDD0 &&
                                            producerCp4 b0 b1 b2 b3 ≤ 0xFDEF) ||
                                            ((producerCp4 b0 b1 b2 b3 &&& 0xFFFE) = 0xFFFE)) = true)) := htest.mpr hnc_c
                                        rw [if_pos ht]
                                        have hc_sur' : IsSurrogateCp c = false := isSurrogateCp_false_of_isNoncharacter hnc_c
                                        have hfuel' : p.length - (i + 4) + 1 ≤ f := by omega
                                        by_cases hsome : acc.nc.isSome = true
                                        · rw [if_pos hsome]
                                          have hnc' : acc.nc.isSome = true ↔ HasNonchar (cpsPre ++ [c]) :=
                                            ⟨fun _ => nonchar_prefix hnc_c, fun _ => hsome⟩
                                          have ihres := ih (i := i + 4) (f := f) (acc := acc)
                                            (cpsPre := cpsPre ++ [c]) hin4 hread4 hnc' hfuel'
                                          exact clean_concl hc_sur' ihres
                                        · rw [if_neg hsome]
                                          have hnc' : ({ acc with nc := some i } : ProducerBodyScan).nc.isSome = true ↔
                                              HasNonchar (cpsPre ++ [c]) :=
                                            ⟨fun _ => nonchar_prefix hnc_c, fun _ => rfl⟩
                                          have ihres := ih (i := i + 4) (f := f) (acc := { acc with nc := some i })
                                            (cpsPre := cpsPre ++ [c]) hin4 hread4 hnc' hfuel'
                                          exact clean_concl hc_sur' ihres
                                      · have ht : ¬ ((((producerCp4 b0 b1 b2 b3 ≥ 0xFDD0 &&
                                            producerCp4 b0 b1 b2 b3 ≤ 0xFDEF) ||
                                            ((producerCp4 b0 b1 b2 b3 &&& 0xFFFE) = 0xFFFE)) = true)) := by
                                          intro h; exact hnc_c (htest.mp h)
                                        rw [if_neg ht]
                                        have hc_nc : IsNoncharacter c = false := by
                                          cases h : IsNoncharacter c <;> simp_all
                                        have hnc' := clean_prefix_nonchar hnc hc_nc
                                        have hfuel' : p.length - (i + 4) + 1 ≤ f := by omega
                                        have ihres := ih (i := i + 4) (f := f) (acc := acc)
                                          (cpsPre := cpsPre ++ [c]) hin4 hread4 hnc' hfuel'
                                        exact clean_concl hc_sur ihres

theorem bodyScan_sur_iff {p : List UInt8} {cps : List Nat}
    (h : escapeCodePoints p = some cps) :
    (bodyScan p).sur.isSome = true ↔ HasSurrogate cps := by
  have hspec := bodyScanGo_spec p 0 (p.length + 4) {} [] cps
    (Nat.zero_le _) (by simpa using h) (by simp [HasNonchar]) (by omega)
  simpa [bodyScan] using hspec.1

theorem takeWhile_NotSur_eq_self {cps : List Nat} (h : ¬ HasSurrogate cps) :
    cps.takeWhile NotSurrogate = cps := by
  have hforall : ∀ c ∈ cps, IsSurrogateCp c = false := by
    intro c hc
    cases hv : IsSurrogateCp c with
    | false => rfl
    | true => exact absurd ⟨c, hc, hv⟩ h
  have h1 := takeWhile_NotSur_append_of_clean (a := cps) (b := []) hforall
  simpa using h1

theorem bodyScan_sur_none_iff {p : List UInt8} {cps : List Nat}
    (h : escapeCodePoints p = some cps) :
    (bodyScan p).sur = none ↔ ¬ HasSurrogate cps := by
  have h1 := bodyScan_sur_iff h
  constructor
  · intro hnone hP
    have h2 := h1.mpr hP
    rw [hnone] at h2
    exact absurd h2 (by simp)
  · intro hP
    cases ho : (bodyScan p).sur with
    | none => rfl
    | some v =>
        exfalso
        exact hP (h1.mp (by rw [ho]; rfl))

theorem bodyScan_nc_iff {p : List UInt8} {cps : List Nat}
    (h : escapeCodePoints p = some cps) (hsur : (bodyScan p).sur = none) :
    (bodyScan p).nc.isSome = true ↔ HasNonchar cps := by
  have hspec := bodyScanGo_spec p 0 (p.length + 4) {} [] cps
    (Nat.zero_le _) (by simpa using h) (by simp [HasNonchar]) (by omega)
  have hnc := hspec.2 (by simpa [bodyScan] using hsur)
  have hns : ¬ HasSurrogate cps := (bodyScan_sur_none_iff h).mp hsur
  simpa [bodyScan, takeWhile_NotSur_eq_self hns] using hnc

theorem bodyScan_nc_none_iff {p : List UInt8} {cps : List Nat}
    (h : escapeCodePoints p = some cps) (hsur : (bodyScan p).sur = none) :
    (bodyScan p).nc = none ↔ ¬ HasNonchar cps := by
  have h1 := bodyScan_nc_iff h hsur
  constructor
  · intro hnone hP
    have h2 := h1.mpr hP
    rw [hnone] at h2
    exact absurd h2 (by simp)
  · intro hP
    cases ho : (bodyScan p).nc with
    | none => rfl
    | some v =>
        exfalso
        exact hP (h1.mp (by rw [ho]; rfl))


/-- `AllClean` is "no surrogate and no noncharacter". -/
theorem allClean_iff_no_sur_nonchar {l : List Nat} :
    AllClean l ↔ ¬ HasSurrogate l ∧ ¬ HasNonchar l := by
  unfold AllClean CleanCp HasSurrogate HasNonchar
  constructor
  · intro h
    constructor
    · rintro ⟨c, hc, hb⟩
      rw [(h c hc).1] at hb
      exact absurd hb (by decide)
    · rintro ⟨c, hc, hb⟩
      rw [(h c hc).2] at hb
      exact absurd hb (by decide)
  · rintro ⟨hs, hn⟩ c hc
    constructor
    · cases h : IsSurrogateCp c with
      | false => rfl
      | true => exact absurd ⟨c, hc, h⟩ hs
    · cases h : IsNoncharacter c with
      | false => rfl
      | true => exact absurd ⟨c, hc, h⟩ hn

/-! ### The body's UTF-8 gate from the document's -/

/-- **The body's UTF-8 gate.**  The opening quote and the staged close are ASCII
bytes, so both are character boundaries; `utf8Chars_split_ascii` cuts the
document at each. -/

theorem body_scan_none_of_gates {body : List UInt8}
    (hutf8 : Utf8Chars (ByteString.literal body))
    (hnonchar : ∀ cps, escapeCodePoints body = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false) :
    (bodyScan body).sur = none ∧ (bodyScan body).nc = none := by
  obtain ⟨cps, hread, hscalar⟩ := escapeCodePoints_of_utf8Chars hutf8
  rw [ByteString.data_toList_literal] at hread
  have hnoSur : ¬ HasSurrogate cps := by
    rintro ⟨c, hc, hb⟩
    have hs := hscalar c hc
    exact hs.2 ((isSurrogateCp_iff c).mp hb)
  have hsur := (bodyScan_sur_none_iff hread).mpr hnoSur
  have hnoNc : ¬ HasNonchar cps := by
    rintro ⟨c, hc, hb⟩
    have hf := hnonchar cps hread c hc
    exact absurd hb (by simpa using hf)
  exact ⟨hsur, (bodyScan_nc_none_iff hread hsur).mpr hnoNc⟩

/-! ### The decoded body: scan cleanliness is the policy verdict -/

/-- **The walk's decoded-body scan and the validator's policy agree.**  The decode
decomposes into raw segments and escape encodings
(`escapeDecodeGo_output_decompose`); the raw segments read (`BodyRawClean` from
the body's UTF-8 gate and `hnonchar`); and the reading's cleanliness is the
policy (`policyPositions_iff_visited`). -/
theorem scan_clean_iff_policy {body : List UInt8} {out : List UInt8} {k : Nat}
    (hutf8 : Utf8Chars (ByteString.literal body))
    (hnonchar : ∀ cps, escapeCodePoints body = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false)
    (hd : escapeDecode body (bodyPositions body) = .decoded out k) :
    ((bodyScan out).sur = none ∧ (bodyScan out).nc = none) ↔
      policyPositions body (bodyPositions body) = true := by
  have hraw : BodyRawClean body := bodyRawClean_of_gates body hutf8 hnonchar
  have hd' : escapeDecodeGo body 0 0 (bodyPositions body) [] = .decoded out k := hd
  have hpieces := escapeDecodeGo_output_decompose body (bodyPositions body) 0 0 [] out k hd'
  obtain ⟨all, hcode, hallclean⟩ :=
    escapePieces_reading body (bodyPositions body) 0 hraw
  have hread : escapeCodePoints out = some all := by
    simpa [hpieces] using hcode
  have hscan : ((bodyScan out).sur = none ∧ (bodyScan out).nc = none) ↔ AllClean all := by
    constructor
    · rintro ⟨hs, hn⟩
      exact allClean_iff_no_sur_nonchar.mpr
        ⟨(bodyScan_sur_none_iff hread).mp hs,
         (bodyScan_nc_none_iff hread hs).mp hn⟩
    · intro hc
      obtain ⟨hnoSur, hnoNc⟩ := allClean_iff_no_sur_nonchar.mp hc
      have hs := (bodyScan_sur_none_iff hread).mpr hnoSur
      exact ⟨hs, (bodyScan_nc_none_iff hread hs).mpr hnoNc⟩
  exact hscan.trans
    (hallclean.trans (policyPositions_iff_visited body (bodyPositions body)).symm)

/-! ### G4a: the walk's body check and the body validator -/

/-- **The walk's body check is the body validator's verdict.**  The module's G4a
statement plus `(hclquote : atB bs close = 0x22)`; see the header for why the
module's version without it is false. -/
theorem walkBody_iff_validatePositions
    (bs : List UInt8) (xp : List Nat) (hi : Bool) (p close : Nat)
    (hp : p < close) (hclose : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hclquote : atB bs close = 0x22)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hnonchar : ∀ cps, escapeCodePoints (stringBody bs p close) = some cps →
        ∀ c ∈ cps, IsNoncharacter c = false) :
    walkBody bs xp hi p close = .ok () ↔
      validatePositions (stringBody bs p close) (bodyPositions (stringBody bs p close)) = .ok := by
  let body : List UInt8 := stringBody bs p close
  have hps : bodyEscapes (stagedEscapes bs) p close = bodyPositions body :=
    bodyEscapes_staged_eq_bodyPositions hp hclose hopen houtside
  have hp_bs : p < bs.length := by omega
  have hpq : atB bs p = 0x22 := by
    have hq : IsQuoteB (alignByte bs p) = true := isQuoteB_of_isUnescapedQuote hopen
    rw [IsQuoteB] at hq
    have hb : alignByte bs p = 0x22 := of_decide_eq_true hq
    rw [← alignByte_eq_atB hp_bs]; exact hb
  have hutf8body : Utf8Chars (ByteString.literal body) :=
    utf8Chars_stringBody hutf8 hpq hclquote hp hclose
  have hnonchar' : ∀ cps, escapeCodePoints body = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false := hnonchar
  rw [hxp]
  have hwalk_eq : walkBody bs (stagedEscapes bs) hi p close =
      (if (bodyPositions body).isEmpty then
         (if hi then
            (match (bodyScan body).nc with
             | some ncat =>
                 .error { status := statusInvalid, reason := rNoncharacter,
                          offset := p + 1 + ncat }
             | none => .ok ())
          else .ok ())
       else
         (match escapeDecode body (bodyPositions body) with
          | .refused q _ =>
              .error
                { status := statusInvalid,
                  reason := if atB bs (p + 1 + q) < 0x20 then rControlCharacter else rBadEscape,
                  offset := p + 1 + q }
          | .decoded bytes _ =>
              (match (bodyScan bytes).sur with
               | some sur =>
                   .error { status := statusInvalid, reason := rUnpairedSurrogate,
                            offset := p + 1 + sur }
               | none =>
                   match (bodyScan bytes).nc with
                   | some nc =>
                       .error { status := statusInvalid, reason := rNoncharacter,
                                offset := p + 1 + sourceOffset body nc }
                   | none => .ok ()))) := by
    unfold walkBody
    rw [hps]
    rfl
  rw [hwalk_eq, validateBody_ok_iff (stringBody bs p close)]
  by_cases hempty : (bodyPositions body).isEmpty
  · rw [if_pos hempty]
    have hnil : bodyPositions body = [] := by
      cases hpb : bodyPositions body with
      | nil => rfl
      | cons a as =>
          rw [hpb] at hempty
          simp at hempty
    have hdec : escapeDecode body (bodyPositions body) = .decoded body 0 := by
      rw [escapeDecode, hnil]
      rfl
    have hpol : policyPositions body (bodyPositions body) = true := by
      rw [hnil]
      simp [policyPositions]
    have hscan := body_scan_none_of_gates hutf8body hnonchar'
    rw [hscan.2]
    constructor
    · intro _
      exact ⟨⟨body, 0, hdec⟩, hpol⟩
    · intro _
      cases hi <;> simp
  · rw [if_neg hempty]
    constructor
    · intro hwalk
      cases hd : escapeDecode body (bodyPositions body) with
      | refused q k =>
          rw [hd] at hwalk
          simp at hwalk
      | decoded out k =>
          rw [hd] at hwalk
          simp only at hwalk
          cases hs : (bodyScan out).sur with
          | some s =>
              rw [hs] at hwalk
              simp at hwalk
          | none =>
              cases hn : (bodyScan out).nc with
              | some nn =>
                  rw [hs, hn] at hwalk
                  simp at hwalk
              | none =>
                  exact ⟨⟨out, k, rfl⟩,
                    (scan_clean_iff_policy hutf8body hnonchar' hd).mp ⟨hs, hn⟩⟩
    · intro h
      obtain ⟨⟨out, k, hd⟩, hpol⟩ := h
      have hsc := (scan_clean_iff_policy hutf8body hnonchar' hd).mpr hpol
      rw [hd]
      simp only [hsc.1, hsc.2]


/-! ### Literal algebra (additions to the module's) -/

theorem literal_append (a b : List UInt8) :
    ByteString.literal (a ++ b) = ByteString.literal a ++ ByteString.literal b := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_append, ByteString.toList_literal, ByteString.toList_literal,
    ByteString.toList_literal]

theorem literal_inj {a b : List UInt8} (h : ByteString.literal a = ByteString.literal b) :
    a = b := by
  have := congrArg (fun b : ByteString => b.toList) h
  rwa [ByteString.toList_literal, ByteString.toList_literal] at this

/-- A suffix of a literal is a literal of the corresponding drop. -/
theorem exists_literal_of_append {l : List UInt8} {p mid : ByteString}
    (h : ByteString.literal l = p ++ mid) :
    ∃ l', mid = ByteString.literal l' ∧ l = p.toList ++ l' := by
  have h' : l = p.toList ++ mid.toList := by
    have := congrArg (fun b : ByteString => b.toList) h
    simpa using this
  refine ⟨l.drop p.toList.length, ?_, ?_⟩
  · apply ByteString.eq_of_toList_eq
    rw [ByteString.toList_literal]
    rw [h', List.drop_left]
  · rw [h', List.drop_left]

/-- The document splits at the opening quote and the staged close, and the
document's suffix from `p + 1` is the body, the closing quote, and the rest. -/
theorem drop_p1_eq {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hcl : close < bs.length) (hclquote : atB bs close = 0x22) :
    bs.drop (p + 1) = stringBody bs p close ++ 0x22 :: bs.drop (close + 1) := by
  have hp1 : p + 1 ≤ bs.length := by omega
  have hsplit : bs.drop (p + 1) =
      (bs.drop (p + 1)).take (close - (p + 1)) ++ (bs.drop (p + 1)).drop (close - (p + 1)) := by
    rw [List.take_append_drop]
  rw [hsplit]
  congr 1
  rw [List.drop_drop, show p + 1 + (close - (p + 1)) = close from by omega]
  have heq : bs[close] = 0x22 := by
    rw [← atB_eq_getElem hcl]
    exact hclquote
  rw [List.drop_eq_getElem_cons hcl, heq]

theorem drop_p1_literal {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hcl : close < bs.length) (hclquote : atB bs close = 0x22) :
    (ByteString.literal bs).drop (p + 1) =
      ByteString.literal (stringBody bs p close ++ 0x22 :: bs.drop (close + 1)) := by
  rw [← literal_drop, drop_p1_eq hpc hcl hclquote]

/-! ### Clean code points -/

theorem isSurrogateCp_false_of_scalar {c : Nat} (h : IsScalar c) : IsSurrogateCp c = false := by
  unfold IsSurrogateCp
  by_cases h1 : 0xD800 ≤ c
  · by_cases h2 : c ≤ 0xDFFF
    · exact absurd ⟨h1, h2⟩ h.2
    · simp [h1, h2]
  · simp [h1]

theorem cleanCp_of_scalar_nonchar {c : Nat} (hscalar : IsScalar c)
    (hnc : IsNoncharacter c = false) : CleanCp c :=
  ⟨isSurrogateCp_false_of_scalar hscalar, hnc⟩

/-! ### Lane-free intervals and the cursor list's head -/

theorem isQuoteB_false_of_ne_quote {b : UInt8} (h : b ≠ 0x22) : IsQuoteB b = false := by
  by_cases hv : IsQuoteB b = true
  · exact absurd (of_decide_eq_true hv) h
  · cases hb : IsQuoteB b <;> simp_all

theorem lane_false_facts {b : List UInt8} {st : ClassState} {k : Nat} {bk : UInt8}
    (hcarry : classCarryAt b st k = ⟨true, false⟩)
    (hl : laneAt b st k = false) (hbk : b[k]? = some bk)
    (hq : bk = 0x22 → False) :
    bk ≠ 0x22 ∧ IsControlB bk = false ∧ IsBackslashB bk = false := by
  have hnq : IsQuoteB bk = false := isQuoteB_false_of_ne_quote hq
  unfold laneAt at hl
  rw [hbk, hcarry] at hl
  unfold IsEscapeLane at hl
  simp only [inStringAfter, isUnescapedQuote, hnq, Bool.and_false, Bool.not_false,
    Bool.xor_false, Bool.true_and, Bool.and_true, Bool.or_eq_false_iff] at hl
  exact ⟨hq, hl.1, hl.2⟩

theorem gap_step {b : List UInt8} {k : Nat} {bk : UInt8}
    (hbk : b[k]? = some bk) (hnq : bk ≠ 0x22) (hbsl : IsBackslashB bk = false) :
    classStep (⟨true, false⟩ : ClassState) bk = ⟨true, false⟩ := by
  unfold classStep
  have hq : IsQuoteB bk = false := isQuoteB_false_of_ne_quote hnq
  simp [inStringAfter, isUnescapedQuote, hq, hbsl]

theorem exists_getElem?_of_ne_none {b : List UInt8} {k : Nat} (h : b[k]? ≠ none) :
    ∃ bk, b[k]? = some bk := by
  cases hv : b[k]? with
  | none => exact absurd hv h
  | some bk => exact ⟨bk, rfl⟩

theorem gap_carry {b : List UInt8} {i stop : Nat}
    (hstart : classCarryAt b ⟨true, false⟩ i = ⟨true, false⟩)
    (hlane : ∀ k, i ≤ k → k < stop → laneAt b ⟨true, false⟩ k = false)
    (hquote : ∀ k, i ≤ k → k < stop → b[k]? = some 0x22 → False)
    (hbound : stop ≤ b.length) :
    ∀ k, i ≤ k → k < stop →
      classCarryAt b ⟨true, false⟩ k = ⟨true, false⟩ ∧
      ∃ bk, b[k]? = some bk ∧ bk ≠ 0x22 ∧ IsControlB bk = false ∧
        IsBackslashB bk = false := by
  have main : ∀ d, ∀ k, k - i = d → i ≤ k → k < stop →
      classCarryAt b ⟨true, false⟩ k = ⟨true, false⟩ ∧
      ∃ bk, b[k]? = some bk ∧ bk ≠ 0x22 ∧ IsControlB bk = false ∧
        IsBackslashB bk = false := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro k hkd hik hkend
      by_cases hki : k = i
      · subst hki
        have hlanef : laneAt b ⟨true, false⟩ k = false := hlane k (by omega) hkend
        have hne : b[k]? ≠ none := by
          intro hnone
          have hklen : k < b.length := by omega
          rw [List.getElem?_eq_getElem hklen] at hnone
          cases hnone
        obtain ⟨bk, hbk⟩ := exists_getElem?_of_ne_none hne
        have hfacts := lane_false_facts hstart hlanef hbk
          (fun he => hquote k (by omega) hkend (by rw [hbk, he]))
        exact ⟨hstart, bk, hbk, hfacts⟩
      · have hkprev : i ≤ k - 1 := by omega
        have hprevend : k - 1 < stop := by omega
        have hdprev : (k - 1) - i < d := by omega
        obtain ⟨hcarry, bprev, hbprev, hnqprev, hctlprev, hbslprev⟩ :=
          ih ((k - 1) - i) hdprev (k - 1) rfl hkprev hprevend
        have hsucc : classCarryAt b ⟨true, false⟩ k =
            classStep (classCarryAt b ⟨true, false⟩ (k - 1)) bprev := by
          have hk1 : k - 1 + 1 = k := by omega
          conv => lhs; rw [← hk1]
          rw [classCarryAt_succ, hbprev]
        have hcarryk : classCarryAt b ⟨true, false⟩ k = ⟨true, false⟩ := by
          rw [hsucc, hcarry, gap_step hbprev hnqprev hbslprev]
        have hlanef : laneAt b ⟨true, false⟩ k = false := hlane k hik hkend
        have hne : b[k]? ≠ none := by
          intro hnone
          have hklen : k < b.length := by omega
          rw [List.getElem?_eq_getElem hklen] at hnone
          cases hnone
        obtain ⟨bk, hbk⟩ := exists_getElem?_of_ne_none hne
        have hfacts := lane_false_facts hcarryk hlanef hbk
          (fun he => hquote k hik hkend (by rw [hbk, he]))
        exact ⟨hcarryk, bk, hbk, hfacts⟩
  intro k hik hkend
  exact main (k - i) k rfl hik hkend

theorem escAt_nil_no_lane {b : List UInt8} {st : ClassState} {i : Nat}
    (h : escAt b st i = []) :
    ∀ k, i ≤ k → k < b.length → laneAt b st k = false := by
  intro k hik hklen
  by_cases hl : laneAt b st k = true
  · have hm : k ∈ escAt b st i := mem_escAt.mpr ⟨hik, hklen, hl⟩
    rw [h] at hm
    simp at hm
  · cases hv : laneAt b st k <;> simp_all

theorem escAt_head_min {b : List UInt8} {st : ClassState} {i q : Nat} {qs : List Nat}
    (h : escAt b st i = q :: qs) :
    ∀ k, i ≤ k → k < q → laneAt b st k = false := by
  intro k hik hkq
  have hklen : k < b.length := by
    have := escAt_head_lt h
    omega
  by_cases hl : laneAt b st k = true
  · have hm : k ∈ escAt b st i := mem_escAt.mpr ⟨hik, hklen, hl⟩
    rw [h] at hm
    rcases List.mem_cons.mp hm with hkq' | htin
    · omega
    · have htail := escAt_tail h
      rw [htail] at htin
      have := (mem_escAt.mp htin).1
      omega
  · cases hv : laneAt b st k <;> simp_all

/-! ### The opening quote's byte -/

theorem atB_of_unescaped {bs : List UInt8} {p : Nat} (hp : p < bs.length)
    (h : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true) :
    atB bs p = 0x22 := by
  have hq := isQuoteB_of_isUnescapedQuote h
  rw [IsQuoteB] at hq
  have hb : alignByte bs p = 0x22 := of_decide_eq_true hq
  rw [alignByte_eq_atB hp] at hb
  exact hb

/-! ### S-1: every raw segment of the body reads

The contract's statement lacks the two quote hypotheses and is false (a body that
is a cut through a multi-byte character need not read).  The corrected form below
is the one G4b uses; `utf8Chars_stringBody` then makes the body a complete text
and `rawSegments_clean` gives the segments. -/

theorem rawSegmentsRead {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hclose : close < bs.length)
    (hp : atB bs p = 0x22) (hc : atB bs close = 0x22)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hnonchar : ∀ cps, escapeCodePoints (stringBody bs p close) = some cps →
        ∀ c ∈ cps, IsNoncharacter c = false) :
    ∀ seg ∈ rawSegments (stringBody bs p close) 0
        (bodyPositions (stringBody bs p close)),
      ∃ cps, escapeCodePoints seg = some cps := by
  have hsp : Spaced (stringBody bs p close) 0
      (bodyPositions (stringBody bs p close)) :=
    escapePositionsFrom_spaced (stringBody bs p close)
  have hlane : ∀ q ∈ bodyPositions (stringBody bs p close),
      ∃ b, (stringBody bs p close)[q]? = some b ∧
        IsEscapeLane (classCarryAt (stringBody bs p close) ⟨true, false⟩ q) b = true := by
    intro q hq
    have hq' : q ∈ escAt (stringBody bs p close) ⟨true, false⟩ 0 := hq
    obtain ⟨-, hqlt, hqlane⟩ := mem_escAt.mp hq'
    obtain ⟨b, hb⟩ : ∃ b, (stringBody bs p close)[q]? = some b := by
      cases hv : (stringBody bs p close)[q]? with
      | none => simp [hv, laneAt] at hqlane
      | some b => exact ⟨b, rfl⟩
    unfold laneAt at hqlane
    rw [hb] at hqlane
    exact ⟨b, hb, hqlane⟩
  have hutf8body : Utf8Chars (ByteString.literal (stringBody bs p close)) :=
    utf8Chars_stringBody hutf8 hp hc hpc hclose
  obtain ⟨cps, hcps, hscalar⟩ := escapeCodePoints_of_utf8Chars hutf8body
  rw [ByteString.data_toList_literal] at hcps
  have hclean : AllClean cps := by
    intro c hcin
    exact cleanCp_of_scalar_nonchar (hscalar c hcin)
      (hnonchar cps hcps c hcin)
  have hread : ∃ ci, escapeCodePoints ((stringBody bs p close).drop 0) = some ci ∧
      AllClean ci :=
    ⟨cps, by simpa using hcps, hclean⟩
  intro seg hseg
  obtain ⟨sc, hsc, -⟩ := rawSegments_clean (stringBody bs p close) hsp hlane hread seg hseg
  exact ⟨sc, hsc⟩

/-! ### The scan's stop names a quote

`scanCharsFrom_sound` and `strChars_window` give the byte decomposition of the
scanned prefix: it ends in the unescaped quote at `stop - 1`.  The first two
conjuncts of the stop lemma follow from the decomposition alone. -/

theorem stop_quote_decomp {bs : List UInt8} {p : Nat} {cs : List Nat}
    {stop : { m : Nat // m ≤ (ByteString.literal bs).size }}
    (hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop)) :
    ∃ pre : ByteString,
      ByteString.literal (bs.drop (p + 1)) =
        pre ++ (0x22 +: ByteString.literal (bs.drop stop.val)) := by
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hscan
  rw [← literal_drop] at hfrom
  have hstr : StrChars .strict (ByteString.literal (bs.drop (p + 1))) cs rest :=
    scanCharsFrom_sound hfrom
  obtain ⟨pre, hpre⟩ := strChars_window hstr
  have hrest : rest = ByteString.literal (bs.drop stop.val) := by
    rw [← hdrop, ← literal_drop]
  exact ⟨pre, by rw [hpre, hrest]⟩

theorem stop_ge_and_quote {bs : List UInt8} {p : Nat} {cs : List Nat}
    {stop : { m : Nat // m ≤ (ByteString.literal bs).size }}
    (hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop)) :
    p < stop.val ∧ atB bs (stop.val - 1) = 0x22 := by
  obtain ⟨pre, hpre⟩ := stop_quote_decomp hscan
  have hstop_le : stop.val ≤ bs.length := by
    have hsize : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
    exact hsize ▸ stop.property
  have hlist : bs.drop (p + 1) = pre.toList ++ 0x22 :: bs.drop stop.val := by
    have := congrArg (fun x : ByteString => x.toList) hpre
    simpa using this
  have hlen : (bs.drop (p + 1)).length =
      pre.toList.length + 1 + (bs.drop stop.val).length := by
    rw [hlist, List.length_append, List.length_cons]
    omega
  rw [List.length_drop, List.length_drop] at hlen
  have heq : stop.val = p + 2 + pre.toList.length := by omega
  constructor
  · omega
  · have hidx : stop.val - 1 = p + 1 + pre.toList.length := by omega
    have hlt : p + 1 + pre.toList.length < bs.length := by omega
    have hq : bs[p + 1 + pre.toList.length]? = some 0x22 := by
      have h1 : (bs.drop (p + 1))[pre.toList.length]? = some 0x22 := by
        rw [hlist, List.getElem?_append_right (by omega)]
        simp
      rw [List.getElem?_drop] at h1
      simpa using h1
    rw [hidx, atB, List.getD_eq_getElem?_getD, hq]
    rfl

/-! ### Transport between `bs` and the body suffix -/

theorem atB_drop_add {bs : List UInt8} {p u : Nat} :
    atB (bs.drop p) u = atB bs (p + u) := by
  unfold atB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem alignCarry_eq_carryAt {bs : List UInt8} {j : Nat} (hj : j ≤ bs.length) :
    alignCarry bs j = classCarryAt bs ⟨false, false⟩ j := by
  unfold alignCarry
  exact classCarryAt_padded_of_le hj

theorem classCarryAt_open {bs : List UInt8} {p : Nat} (hp : p < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false) :
    classCarryAt bs ⟨false, false⟩ (p + 1) = ⟨true, false⟩ := by
  have h : alignCarry bs (p + 1) = ⟨true, false⟩ := by
    rw [alignCarry_succ_pub bs hp]
    exact classStep_quote_open_pub (isQuoteB_of_isUnescapedQuote hopen) houtside hopen
  have h2 : alignCarry bs (p + 1) = classCarryAt bs ⟨false, false⟩ (p + 1) :=
    alignCarry_eq_carryAt (by omega)
  rw [← h2]
  exact h

theorem alignCarry_drop {bs : List UInt8} {p u : Nat} (hp : p < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hu : p + 1 + u ≤ bs.length) :
    alignCarry bs (p + 1 + u) =
      classCarryAt (bs.drop (p + 1)) ⟨true, false⟩ u := by
  rw [alignCarry_eq_carryAt hu]
  rw [classCarryAt_drop]
  rw [classCarryAt_open hp hopen houtside]

/-! ### The strict character/body trace

The two lemmas below are the carry-and-quote half of G4b's backward direction and
of G4c-2.  `strChar_trace` is proved from the character constructors; the body
trace is the induction on `StrChars` that composes it.  Statements only for now:
Both are proved; the body trace is the induction on `StrChars` that composes it. -/

theorem uint8_le_trans {a b c : UInt8} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [UInt8.le_iff_toNat_le] at h1 h2 ⊢
  omega

/-- A byte at least `0x80` is neither a quote nor a backslash. -/
theorem quoteB_false_of_ge80 {b : UInt8} (h : (0x80 : UInt8) ≤ b) : IsQuoteB b = false := by
  apply isQuoteB_false_of_ne
  intro hh
  subst hh
  exact absurd h (by decide)

theorem backslashB_false_of_ge80 {b : UInt8} (h : (0x80 : UInt8) ≤ b) :
    IsBackslashB b = false := by
  apply isBackslashB_false_of_ne
  intro hh
  subst hh
  exact absurd h (by decide)

theorem unescaped_false_of_quoteB_false {st : ClassState} {b : UInt8}
    (h : IsQuoteB b = false) : isUnescapedQuote st b = false := by
  unfold isUnescapedQuote
  rw [h]
  simp

theorem classStep_preserve {st : ClassState} {b : UInt8}
    (hins : st.inside = true) (hodd : st.oddRun = false)
    (hq : isUnescapedQuote st b = false) (hbs : IsBackslashB b = false) :
    classStep st b = ⟨true, false⟩ := by
  unfold classStep inStringAfter
  rw [hins, hq, hbs]
  rfl

theorem classStep_after_backslash (b : UInt8) :
    classStep ⟨true, true⟩ b = ⟨true, false⟩ := by
  unfold classStep inStringAfter isUnescapedQuote
  simp

/-- Every digit of a successful `Hex4` is a `hexDigit` value. -/
theorem Hex4_digits {a b c d : UInt8} {v : Nat} (h : Hex4 a b c d = some v) :
    (∃ v0, hexDigit a = some v0) ∧ (∃ v1, hexDigit b = some v1) ∧
    (∃ v2, hexDigit c = some v2) ∧ (∃ v3, hexDigit d = some v3) := by
  unfold Hex4 at h
  split at h
  · rename_i x y z w hx hy hz hw
    exact ⟨⟨x, by rw [hexDigit_eq_HexVal]; exact hx⟩,
      ⟨y, by rw [hexDigit_eq_HexVal]; exact hy⟩,
      ⟨z, by rw [hexDigit_eq_HexVal]; exact hz⟩,
      ⟨w, by rw [hexDigit_eq_HexVal]; exact hw⟩⟩
  · simp at h

/-- A list all of whose bytes are neither a quote nor a backslash keeps the carry
at `⟨true,false⟩` and has no unescaped quote at any index. -/
theorem trace_bytes (pre : List UInt8)
    (hq : ∀ j, j < pre.length → IsQuoteB (atB pre j) = false)
    (hb : ∀ j, j < pre.length → IsBackslashB (atB pre j) = false) :
    (∀ j, j < pre.length →
      isUnescapedQuote (classCarryAt pre ⟨true, false⟩ j) (atB pre j) = false) ∧
    classCarryAt pre ⟨true, false⟩ pre.length = ⟨true, false⟩ := by
  induction pre with
  | nil =>
      constructor
      · intro j hj
        simp at hj
      · rfl
  | cons a t ih =>
      have hq0 : IsQuoteB a = false := by
        have := hq 0 (by simp)
        simpa [atB] using this
      have hb0 : IsBackslashB a = false := by
        have := hb 0 (by simp)
        simpa [atB] using this
      have hq' : ∀ j, j < t.length → IsQuoteB (atB t j) = false := by
        intro j hj
        have := hq (j + 1) (by simp [hj])
        simpa [atB] using this
      have hb' : ∀ j, j < t.length → IsBackslashB (atB t j) = false := by
        intro j hj
        have := hb (j + 1) (by simp [hj])
        simpa [atB] using this
      obtain ⟨ihq, ihc⟩ := ih hq' hb'
      have hstep : classStep ⟨true, false⟩ a = ⟨true, false⟩ :=
        classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq0) hb0
      constructor
      · intro j hj
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          simpa [classCarryAt, atB] using
            (unescaped_false_of_quoteB_false (st := (⟨true, false⟩ : ClassState)) hq0)
        · have hjne : j ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
          obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hjne
          subst hu
          have hcarry : classCarryAt (a :: t) ⟨true, false⟩ (u + 1) =
              classCarryAt t ⟨true, false⟩ u := by
            rw [show u + 1 = 1 + u from by omega, classCarryAt_drop]
            rw [show classCarryAt (a :: t) ⟨true, false⟩ 1 =
              classStep ⟨true, false⟩ a from rfl]
            rw [hstep]
            rfl
          have hbyte : atB (a :: t) (u + 1) = atB t u := by simp [atB]
          have hju : u < t.length := by simpa using hj
          rw [hcarry, hbyte]
          exact ihq u hju
      · rw [List.length_cons]
        rw [show t.length + 1 = 1 + t.length from by omega, classCarryAt_drop]
        rw [show classCarryAt (a :: t) ⟨true, false⟩ 1 = classStep ⟨true, false⟩ a from rfl]
        rw [hstep]
        exact ihc

/-- One strict character consumes a nonempty byte prefix and returns the carry to
`⟨true,false⟩`; no byte of it is an unescaped quote at the carry it is read with. -/
theorem strChar_trace {b : ByteString} {c : Nat} {mid : ByteString}
    (h : StrChar .strict b c mid) :
    ∃ pre : List UInt8,
      b.toList = pre ++ mid.toList ∧
      1 ≤ pre.length ∧
      (∀ j, j < pre.length →
        isUnescapedQuote (classCarryAt pre ⟨true, false⟩ j) (atB pre j) = false) ∧
      classCarryAt pre ⟨true, false⟩ pre.length = ⟨true, false⟩ := by
  cases h with
  | unescaped hutf hctrl hq hb hm =>
      cases hutf with
      | one hlt =>
          rename_i x
          have hqB : IsQuoteB x = false :=
            isQuoteB_false_of_ne (by intro hh; exact hq (by simp [hh]))
          have hbB : IsBackslashB x = false :=
            isBackslashB_false_of_ne (by intro hh; exact hb (by simp [hh]))
          refine ⟨[x], by simp, by simp, ?_, ?_⟩
          · intro j hj
            have hj1 : j < 1 := by simpa using hj
            rcases (show j = 0 from by omega) with rfl
            simpa [classCarryAt, atB] using
              (unescaped_false_of_quoteB_false (st := (⟨true, false⟩ : ClassState)) hqB)
          · simp [classCarryAt, classStep, inStringAfter, isUnescapedQuote, hqB, hbB]
      | two h0 h0' h1 h1' =>
          rename_i x0 x1
          have hqpre : ∀ j, j < [x0, x1].length → IsQuoteB (atB [x0, x1] j) = false := by
            intro j hj
            have hj2 : j < 2 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
            · simpa [atB] using quoteB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using quoteB_false_of_ge80 h1
          have hbpre : ∀ j, j < [x0, x1].length → IsBackslashB (atB [x0, x1] j) = false := by
            intro j hj
            have hj2 : j < 2 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
            · simpa [atB] using backslashB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using backslashB_false_of_ge80 h1
          exact ⟨[x0, x1], by simp, by simp,
            (trace_bytes [x0, x1] hqpre hbpre).1, (trace_bytes [x0, x1] hqpre hbpre).2⟩
      | three₀ h1 h1' h2 h2' =>
          rename_i x1 x2
          have hqpre : ∀ j, j < [0xE0, x1, x2].length →
              IsQuoteB (atB [0xE0, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using quoteB_false_of_ge80 (uint8_le_trans (by decide) h1)
            · simpa [atB] using quoteB_false_of_ge80 h2
          have hbpre : ∀ j, j < [0xE0, x1, x2].length →
              IsBackslashB (atB [0xE0, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using backslashB_false_of_ge80 (uint8_le_trans (by decide) h1)
            · simpa [atB] using backslashB_false_of_ge80 h2
          exact ⟨[0xE0, x1, x2], by simp, by simp,
            (trace_bytes [0xE0, x1, x2] hqpre hbpre).1,
            (trace_bytes [0xE0, x1, x2] hqpre hbpre).2⟩
      | three₁ h0 h0' h1 h1' h2 h2' =>
          rename_i x0 x1 x2
          have hqpre : ∀ j, j < [x0, x1, x2].length →
              IsQuoteB (atB [x0, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simpa [atB] using quoteB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using quoteB_false_of_ge80 h1
            · simpa [atB] using quoteB_false_of_ge80 h2
          have hbpre : ∀ j, j < [x0, x1, x2].length →
              IsBackslashB (atB [x0, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simpa [atB] using backslashB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using backslashB_false_of_ge80 h1
            · simpa [atB] using backslashB_false_of_ge80 h2
          exact ⟨[x0, x1, x2], by simp, by simp,
            (trace_bytes [x0, x1, x2] hqpre hbpre).1,
            (trace_bytes [x0, x1, x2] hqpre hbpre).2⟩
      | three₂ h1 h1' h2 h2' =>
          rename_i x1 x2
          have hqpre : ∀ j, j < [0xED, x1, x2].length →
              IsQuoteB (atB [0xED, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using quoteB_false_of_ge80 h1
            · simpa [atB] using quoteB_false_of_ge80 h2
          have hbpre : ∀ j, j < [0xED, x1, x2].length →
              IsBackslashB (atB [0xED, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using backslashB_false_of_ge80 h1
            · simpa [atB] using backslashB_false_of_ge80 h2
          exact ⟨[0xED, x1, x2], by simp, by simp,
            (trace_bytes [0xED, x1, x2] hqpre hbpre).1,
            (trace_bytes [0xED, x1, x2] hqpre hbpre).2⟩
      | three₃ h0 h0' h1 h1' h2 h2' =>
          rename_i x0 x1 x2
          have hqpre : ∀ j, j < [x0, x1, x2].length →
              IsQuoteB (atB [x0, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simpa [atB] using quoteB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using quoteB_false_of_ge80 h1
            · simpa [atB] using quoteB_false_of_ge80 h2
          have hbpre : ∀ j, j < [x0, x1, x2].length →
              IsBackslashB (atB [x0, x1, x2] j) = false := by
            intro j hj
            have hj3 : j < 3 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
            · simpa [atB] using backslashB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using backslashB_false_of_ge80 h1
            · simpa [atB] using backslashB_false_of_ge80 h2
          exact ⟨[x0, x1, x2], by simp, by simp,
            (trace_bytes [x0, x1, x2] hqpre hbpre).1,
            (trace_bytes [x0, x1, x2] hqpre hbpre).2⟩
      | four₀ h1 h1' h2 h2' h3 h3' =>
          rename_i x1 x2 x3
          have hqpre : ∀ j, j < [0xF0, x1, x2, x3].length →
              IsQuoteB (atB [0xF0, x1, x2, x3] j) = false := by
            intro j hj
            have hj4 : j < 4 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
              with rfl | rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using quoteB_false_of_ge80 (uint8_le_trans (by decide) h1)
            · simpa [atB] using quoteB_false_of_ge80 h2
            · simpa [atB] using quoteB_false_of_ge80 h3
          have hbpre : ∀ j, j < [0xF0, x1, x2, x3].length →
              IsBackslashB (atB [0xF0, x1, x2, x3] j) = false := by
            intro j hj
            have hj4 : j < 4 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
              with rfl | rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using backslashB_false_of_ge80 (uint8_le_trans (by decide) h1)
            · simpa [atB] using backslashB_false_of_ge80 h2
            · simpa [atB] using backslashB_false_of_ge80 h3
          exact ⟨[0xF0, x1, x2, x3], by simp, by simp,
            (trace_bytes [0xF0, x1, x2, x3] hqpre hbpre).1,
            (trace_bytes [0xF0, x1, x2, x3] hqpre hbpre).2⟩
      | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
          rename_i x0 x1 x2 x3
          have hqpre : ∀ j, j < [x0, x1, x2, x3].length →
              IsQuoteB (atB [x0, x1, x2, x3] j) = false := by
            intro j hj
            have hj4 : j < 4 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
              with rfl | rfl | rfl | rfl
            · simpa [atB] using quoteB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using quoteB_false_of_ge80 h1
            · simpa [atB] using quoteB_false_of_ge80 h2
            · simpa [atB] using quoteB_false_of_ge80 h3
          have hbpre : ∀ j, j < [x0, x1, x2, x3].length →
              IsBackslashB (atB [x0, x1, x2, x3] j) = false := by
            intro j hj
            have hj4 : j < 4 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
              with rfl | rfl | rfl | rfl
            · simpa [atB] using backslashB_false_of_ge80 (uint8_le_trans (by decide) h0)
            · simpa [atB] using backslashB_false_of_ge80 h1
            · simpa [atB] using backslashB_false_of_ge80 h2
            · simpa [atB] using backslashB_false_of_ge80 h3
          exact ⟨[x0, x1, x2, x3], by simp, by simp,
            (trace_bytes [x0, x1, x2, x3] hqpre hbpre).1,
            (trace_bytes [x0, x1, x2, x3] hqpre hbpre).2⟩
      | four₂ h1 h1' h2 h2' h3 h3' =>
          rename_i x1 x2 x3
          have hqpre : ∀ j, j < [0xF4, x1, x2, x3].length →
              IsQuoteB (atB [0xF4, x1, x2, x3] j) = false := by
            intro j hj
            have hj4 : j < 4 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
              with rfl | rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using quoteB_false_of_ge80 h1
            · simpa [atB] using quoteB_false_of_ge80 h2
            · simpa [atB] using quoteB_false_of_ge80 h3
          have hbpre : ∀ j, j < [0xF4, x1, x2, x3].length →
              IsBackslashB (atB [0xF4, x1, x2, x3] j) = false := by
            intro j hj
            have hj4 : j < 4 := by simpa using hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
              with rfl | rfl | rfl | rfl
            · simp [atB]
              decide
            · simpa [atB] using backslashB_false_of_ge80 h1
            · simpa [atB] using backslashB_false_of_ge80 h2
            · simpa [atB] using backslashB_false_of_ge80 h3
          exact ⟨[0xF4, x1, x2, x3], by simp, by simp,
            (trace_bytes [0xF4, x1, x2, x3] hqpre hbpre).1,
            (trace_bytes [0xF4, x1, x2, x3] hqpre hbpre).2⟩
  | short hv =>
      rename_i e
      have hstep1 : classCarryAt [0x5C, e] ⟨true, false⟩ 1 = ⟨true, true⟩ := by
        unfold classCarryAt
        rw [show [0x5C, e].take 1 = [0x5C] from rfl]
        decide
      have hstep2 : classCarryAt [0x5C, e] ⟨true, false⟩ 2 =
          classStep (classCarryAt [0x5C, e] ⟨true, false⟩ 1) e := by
        rw [show 2 = 1 + 1 from rfl, classCarryAt_succ]
        simp
      refine ⟨[0x5C, e], by simp, by simp, ?_, ?_⟩
      · intro j hj
        have hj2 : j < 2 := by simpa using hj
        rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
        · simp [classCarryAt, atB, isUnescapedQuote, IsQuoteB]
        · rw [show atB [0x5C, e] 1 = e from by simp [atB], hstep1]
          unfold isUnescapedQuote
          simp
      · rw [show [0x5C, e].length = 2 from rfl, hstep2, hstep1]
        exact classStep_after_backslash e
  | escU hx hs hm =>
      rename_i x0 x1 x2 x3
      have hq0 : IsQuoteB x0 = false := by
        apply isQuoteB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hq1 : IsQuoteB x1 = false := by
        apply isQuoteB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hq2 : IsQuoteB x2 = false := by
        apply isQuoteB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hq3 : IsQuoteB x3 = false := by
        apply isQuoteB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hb0 : IsBackslashB x0 = false := by
        apply isBackslashB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hb1 : IsBackslashB x1 = false := by
        apply isBackslashB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hb2 : IsBackslashB x2 = false := by
        apply isBackslashB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hb3 : IsBackslashB x3 = false := by
        apply isBackslashB_false_of_ne
        intro hh; subst hh
        unfold Hex4 HexVal at hx
        simp [IsDigitB] at hx
      have hqpre : ∀ j, j < [0x5C, 0x75, x0, x1, x2, x3].length →
          IsQuoteB (atB [0x5C, 0x75, x0, x1, x2, x3] j) = false := by
        intro j hj
        have hj6 : j < 6 := by simpa using hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 from by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [atB]
          decide
        · simp [atB]
          decide
        · simpa [atB] using hq0
        · simpa [atB] using hq1
        · simpa [atB] using hq2
        · simpa [atB] using hq3
      have hcarry : classCarryAt [0x5C, 0x75, x0, x1, x2, x3] ⟨true, false⟩ 6 =
          ⟨true, false⟩ := by
        have s1 : classStep (⟨true, false⟩ : ClassState) (0x5C : UInt8) = ⟨true, true⟩ := by
          decide
        have s2 : classStep (⟨true, true⟩ : ClassState) (0x75 : UInt8) = ⟨true, false⟩ :=
          classStep_after_backslash _
        have s3 : classStep (⟨true, false⟩ : ClassState) x0 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq0) hb0
        have s4 : classStep (⟨true, false⟩ : ClassState) x1 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq1) hb1
        have s5 : classStep (⟨true, false⟩ : ClassState) x2 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq2) hb2
        have s6 : classStep (⟨true, false⟩ : ClassState) x3 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq3) hb3
        unfold classCarryAt
        rw [show [0x5C, 0x75, x0, x1, x2, x3].take 6 =
          [0x5C, 0x75, x0, x1, x2, x3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, s1, s2, s3, s4, s5, s6]
      exact ⟨[0x5C, 0x75, x0, x1, x2, x3], by simp, by simp,
        fun j hj => unescaped_false_of_quoteB_false (hqpre j hj), hcarry⟩
  | escPair hhi hlo hh hl hc hm =>
      rename_i x0 x1 x2 x3 x4 x5 x6 x7 hi lo
      have hq0 : IsQuoteB x0 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hq1 : IsQuoteB x1 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hq2 : IsQuoteB x2 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hq3 : IsQuoteB x3 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hq4 : IsQuoteB x4 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hq5 : IsQuoteB x5 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hq6 : IsQuoteB x6 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hq7 : IsQuoteB x7 = false := by
        apply isQuoteB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hb0 : IsBackslashB x0 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hb1 : IsBackslashB x1 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hb2 : IsBackslashB x2 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hb3 : IsBackslashB x3 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hhi
        simp [IsDigitB] at hhi
      have hb4 : IsBackslashB x4 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hb5 : IsBackslashB x5 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hb6 : IsBackslashB x6 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hb7 : IsBackslashB x7 = false := by
        apply isBackslashB_false_of_ne
        intro hh'; subst hh'
        unfold Hex4 HexVal at hlo
        simp [IsDigitB] at hlo
      have hqpre : ∀ j, j < [0x5C, 0x75, x0, x1, x2, x3, 0x5C, 0x75, x4, x5, x6, x7].length →
          IsQuoteB (atB [0x5C, 0x75, x0, x1, x2, x3, 0x5C, 0x75, x4, x5, x6, x7] j) = false := by
        intro j hj
        have hj12 : j < 12 := by simpa using hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
            j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 from by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [atB]; decide
        · simp [atB]; decide
        · simpa [atB] using hq0
        · simpa [atB] using hq1
        · simpa [atB] using hq2
        · simpa [atB] using hq3
        · simp [atB]; decide
        · simp [atB]; decide
        · simpa [atB] using hq4
        · simpa [atB] using hq5
        · simpa [atB] using hq6
        · simpa [atB] using hq7
      have hcarry : classCarryAt [0x5C, 0x75, x0, x1, x2, x3, 0x5C, 0x75, x4, x5, x6, x7]
          ⟨true, false⟩ 12 = ⟨true, false⟩ := by
        have s1 : classStep (⟨true, false⟩ : ClassState) (0x5C : UInt8) = ⟨true, true⟩ := by
          decide
        have s2 : classStep (⟨true, true⟩ : ClassState) (0x75 : UInt8) = ⟨true, false⟩ :=
          classStep_after_backslash _
        have s3 : classStep (⟨true, false⟩ : ClassState) x0 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq0) hb0
        have s4 : classStep (⟨true, false⟩ : ClassState) x1 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq1) hb1
        have s5 : classStep (⟨true, false⟩ : ClassState) x2 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq2) hb2
        have s6 : classStep (⟨true, false⟩ : ClassState) x3 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq3) hb3
        have s7 : classStep (⟨true, false⟩ : ClassState) x4 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq4) hb4
        have s8 : classStep (⟨true, false⟩ : ClassState) x5 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq5) hb5
        have s9 : classStep (⟨true, false⟩ : ClassState) x6 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq6) hb6
        have s10 : classStep (⟨true, false⟩ : ClassState) x7 = ⟨true, false⟩ :=
          classStep_preserve rfl rfl (unescaped_false_of_quoteB_false hq7) hb7
        unfold classCarryAt
        rw [show [0x5C, 0x75, x0, x1, x2, x3, 0x5C, 0x75, x4, x5, x6, x7].take 12 =
          [0x5C, 0x75, x0, x1, x2, x3, 0x5C, 0x75, x4, x5, x6, x7] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, s1, s2, s3, s4, s5, s6,
          s7, s8, s9, s10]
      exact ⟨[0x5C, 0x75, x0, x1, x2, x3, 0x5C, 0x75, x4, x5, x6, x7], by simp, by simp,
        fun j hj => unescaped_false_of_quoteB_false (hqpre j hj), hcarry⟩
  | escLone hm _ _ => cases hm

/-- **The trace of a strict body.**  A `StrChars` derivation from the cursor `i`
ends at an unescaped quote `atB l (k - 1)`, at every earlier byte it read the
carry with no unescaped quote, and the carry at character boundaries is
`⟨true,false⟩`. -/
theorem strChars_trace (l : List UInt8) :
    ∀ (n i : Nat), l.length - i ≤ n →
      classCarryAt l ⟨true, false⟩ i = ⟨true, false⟩ →
      (∀ j, j < i →
        isUnescapedQuote (classCarryAt l ⟨true, false⟩ j) (atB l j) = false) →
      ∀ (cs : List Nat) (rest : ByteString),
        StrChars .strict (ByteString.literal (l.drop i)) cs rest →
        ∃ k, i < k ∧ k ≤ l.length ∧
          rest = ByteString.literal (l.drop k) ∧
          (∀ j, j < k - 1 →
            isUnescapedQuote (classCarryAt l ⟨true, false⟩ j) (atB l j) = false) ∧
          atB l (k - 1) = 0x22 ∧
          classCarryAt l ⟨true, false⟩ (k - 1) = ⟨true, false⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i hni hcarry hprev cs rest hstr
    cases hL : l.drop i with
    | nil =>
        exfalso
        have hs := strChars_suffix_lt hstr
        rw [hL] at hs
        simp at hs
    | cons b l' =>
        have hi_lt : i < l.length := by
          have hpos : 0 < (l.drop i).length := by rw [hL]; simp
          rw [List.length_drop] at hpos
          omega
        rw [hL, ByteString.literal_cons] at hstr
        cases hstr with
        | nil =>
            have hstep : l.drop (i + 1) = rest.data.toList := by
              rw [show l.drop (i + 1) = (l.drop i).drop 1 from by rw [List.drop_drop], hL]
              rfl
            have hrest : rest = ByteString.literal (l.drop (i + 1)) := by
              rw [← ByteString.literal_data_toList (bs := rest)]
              congr 1
              exact hstep.symm
            have hget : l[i]? = some 0x22 := by
              have h0 : (l.drop i)[0]? = some 0x22 := by rw [hL]; rfl
              rwa [List.getElem?_drop, Nat.add_zero] at h0
            refine ⟨i + 1, by omega, by omega, hrest, ?_, ?_, ?_⟩
            · intro j hj
              have hj' : j < i := by omega
              exact hprev j hj'
            · rw [show i + 1 - 1 = i from by omega, atB_eq_getElem hi_lt]
              exact (List.getElem?_eq_some_iff.mp hget).2
            · rw [show i + 1 - 1 = i from by omega]
              exact hcarry
        | cons hch hr =>
            rename_i c0 mid0 cs0
            obtain ⟨pre, hpreb, hprepos, hpreq, hprecarry⟩ := strChar_trace hch
            simp only [ByteString.toList_cons, ByteString.toList_literal] at hpreb
            have hprelen : pre.length ≤ (b :: l').length := by
              rw [hpreb, List.length_append]
              omega
            have hi'le : i + pre.length ≤ l.length := by
              have hple : pre.length ≤ (l.drop i).length := by
                rw [hL]
                exact hprelen
              rw [List.length_drop] at hple
              omega
            have hdrop1 : (b :: l').drop pre.length = mid0.toList := by
              rw [hpreb]
              exact List.drop_left
            have hmidlist : mid0.toList = l.drop (i + pre.length) := by
              rw [← List.drop_drop, hL]
              exact hdrop1.symm
            have hmid : mid0 = ByteString.literal (l.drop (i + pre.length)) := by
              rw [← ByteString.literal_data_toList (bs := mid0)]
              congr 1
              rw [← ByteString.toList_eq_data_toList]
              exact hmidlist
            have hr' : StrChars .strict (ByteString.literal (l.drop (i + pre.length)))
                cs0 rest := by
              rw [← hmid]
              exact hr
            have hcarry' : classCarryAt l ⟨true, false⟩ (i + pre.length) =
                ⟨true, false⟩ := by
              rw [classCarryAt_drop, hcarry]
              rw [show l.drop i = pre ++ mid0.toList from by rw [hL]; exact hpreb]
              have htake : (pre ++ mid0.toList).take pre.length = pre := by
                rw [List.take_append_of_le_length (Nat.le_refl pre.length), List.take_length]
              unfold classCarryAt
              rw [htake]
              simpa [classCarryAt, List.take_length] using hprecarry
            have hprev' : ∀ j, j < i + pre.length →
                isUnescapedQuote (classCarryAt l ⟨true, false⟩ j) (atB l j) = false := by
              intro j hj
              by_cases hji : j < i
              · exact hprev j hji
              · have hji' : i ≤ j := by omega
                obtain ⟨u, hu⟩ : ∃ u, j = i + u := ⟨j - i, by omega⟩
                subst hu
                have hu_lt : u < pre.length := by omega
                have hld : l.drop i = pre ++ mid0.toList := by rw [hL]; exact hpreb
                have hcarryj : classCarryAt l ⟨true, false⟩ (i + u) =
                    classCarryAt pre ⟨true, false⟩ u := by
                  rw [classCarryAt_drop, hcarry, hld]
                  unfold classCarryAt
                  rw [List.take_append_of_le_length (Nat.le_of_lt hu_lt)]
                have hbytej : atB l (i + u) = atB pre u := by
                  rw [← atB_drop_add (bs := l) (p := i) (u := u), hld]
                  unfold atB
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append]
                  simp [hu_lt]
                rw [hcarryj, hbytej]
                exact hpreq u hu_lt
            have hni' : l.length - (i + pre.length) < n := by
              have hpos : i < i + pre.length := by omega
              omega
            obtain ⟨k, hkpos, hkle, hrest, hnoq, hatq, hcarryk⟩ :=
              ih (l.length - (i + pre.length)) hni' (i + pre.length)
                (Nat.le_refl _) hcarry' hprev' cs0 rest hr'
            refine ⟨k, by omega, hkle, hrest, ?_, hatq, hcarryk⟩
            intro j hj
            by_cases hji : j < i + pre.length
            · exact hprev' j hji
            · exact hnoq j (by omega)

/-! ### G4c: the string-phase bridge facts

The public glue for the string phase: the take-while collapse, the producer's
quote prefilter, and the source noncharacter facts the walk's acceptance supplies.
-/

/-! ### The block's quote lane

`quoteWord bs i` is the classifier's unescaped-quote mask over block `i`.  Its
lane `k` is the document's unescaped-quote decision at byte `64 * i + k`. -/

theorem classCarryAt_ofFn_blockLo (bs : List UInt8) {i : Nat}
    (hi : i < blocksOf bs.length) (k : Nat) (hk : k ≤ 32) :
    classCarryAt (List.ofFn (blockLo (padded bs) i))
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) k =
      classCarryAt (padded bs) ⟨false, false⟩ (64 * i + k) := by
  rw [← take32_blockLo bs hi]
  calc classCarryAt (((padded bs).drop (64 * i)).take 32)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) k
      = classCarryAt (((padded bs).drop (64 * i)).take k)
          (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) k := by
        unfold classCarryAt
        rw [List.take_take, Nat.min_eq_left hk, List.take_take, Nat.min_self]
    _ = classCarryAt ((padded bs).drop (64 * i))
          (classCarryAt (padded bs) ⟨false, false⟩ (64 * i)) k :=
        classCarryAt_take _ _ k
    _ = classCarryAt (padded bs) ⟨false, false⟩ (64 * i + k) :=
        (classCarryAt_drop (padded bs) ⟨false, false⟩ (64 * i) k).symm

theorem classCarryAt_ofFn_blockHi (bs : List UInt8) {i : Nat}
    (hi : i < blocksOf bs.length) (m : Nat) (hm : m ≤ 32) :
    classCarryAt (List.ofFn (blockHi (padded bs) i))
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i + 32)) m =
      classCarryAt (padded bs) ⟨false, false⟩ (64 * i + 32 + m) := by
  rw [← take32_blockHi bs hi]
  calc classCarryAt (((padded bs).drop (64 * i + 32)).take 32)
        (classCarryAt (padded bs) ⟨false, false⟩ (64 * i + 32)) m
      = classCarryAt (((padded bs).drop (64 * i + 32)).take m)
          (classCarryAt (padded bs) ⟨false, false⟩ (64 * i + 32)) m := by
        unfold classCarryAt
        rw [List.take_take, Nat.min_eq_left hm, List.take_take, Nat.min_self]
    _ = classCarryAt ((padded bs).drop (64 * i + 32))
          (classCarryAt (padded bs) ⟨false, false⟩ (64 * i + 32)) m :=
        classCarryAt_take _ _ m
    _ = classCarryAt (padded bs) ⟨false, false⟩ (64 * i + 32 + m) :=
        (classCarryAt_drop (padded bs) ⟨false, false⟩ (64 * i + 32) m).symm

theorem ofFn_blockLo_getElem? (bs : List UInt8) {i : Nat} (k : Nat) (hk : k < 32) :
    (List.ofFn (blockLo (padded bs) i))[k]? = some ((padded bs).getD (64 * i + k) 0) := by
  rw [List.getElem?_ofFn]
  simp only [hk, dite_true]
  congr 1
  unfold blockLo
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem ofFn_blockHi_getElem? (bs : List UInt8) {i : Nat} (m : Nat) (hm : m < 32) :
    (List.ofFn (blockHi (padded bs) i))[m]? =
      some ((padded bs).getD (64 * i + 32 + m) 0) := by
  rw [List.getElem?_ofFn]
  simp only [hm, dite_true]
  congr 1
  unfold blockHi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Bit `k` of the block's unescaped-quote word, as the document's decision at
lane `64 * i + k`. -/
theorem quoteWord_getLsbD (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    (k : Nat) (hk : k < 64) :
    (quoteWord bs i).getLsbD k =
      isUnescapedQuote (alignCarry bs (64 * i + k)) (alignByte bs (64 * i + k)) := by
  unfold quoteWord alignCarry alignByte
  by_cases hk32 : k < 32
  · unfold specQuote64
    rw [classMask64_getLsbD_lo quoteMask _ _ _ hk32,
      quoteMask_getLsbD hk32 (ofFn_blockLo_getElem? bs k hk32),
      classCarryAt_ofFn_blockLo bs hi k (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 32 := ⟨k - 32, by omega⟩
    unfold specQuote64
    rw [classMask64_getLsbD_hi quoteMask _ _ _ (by omega : m < 32),
      quoteMask_getLsbD (by omega : m < 32) (ofFn_blockHi_getElem? bs m (by omega)),
      classWindow_carry,
      classCarryAt_ofFn_blockLo bs hi 32 (by omega),
      classCarryAt_ofFn_blockHi bs hi m (by omega)]
    congr 2 <;> omega

theorem block_index_lt (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    j / 64 < blocksOf bs.length := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]
  exact Nat.lt_of_lt_of_le hj (by rw [Nat.mul_comm]; exact blocksOf_le bs.length)

/-- A nonzero quote word at the block of an unescaped-quote byte. -/
theorem quoteWord_ne_zero_of_unescaped {bs : List UInt8} {j : Nat}
    (hj : j < bs.length)
    (hq : isUnescapedQuote (alignCarry bs j) (alignByte bs j) = true) :
    quoteWord bs (j / 64) ≠ 0 := by
  intro hzero
  have hi : j / 64 < blocksOf bs.length := block_index_lt bs hj
  have hk : j % 64 < 64 := Nat.mod_lt _ (by decide)
  have hlanes := quoteWord_getLsbD bs hi (j % 64) hk
  have hidx : 64 * (j / 64) + j % 64 = j := by
    simpa [Nat.mul_comm] using Nat.div_add_mod j 64
  have hfalse : (quoteWord bs (j / 64)).getLsbD (j % 64) = false := by
    rw [hzero]
    simp
  rw [hlanes, hidx] at hfalse
  rw [hfalse] at hq
  exact Bool.noConfusion hq

/-- The producer's prefilter refuses the byte census when it has no quote lane. -/
theorem anyHi_false_no_b7bf {bs : List UInt8} {j : Nat}
    (hj : j < bs.length)
    (hq : isUnescapedQuote (alignCarry bs j) (alignByte bs j) = true)
    (hhi : anyHi bs = false) :
    bs.any (fun b => b = 0xB7 || b = 0xBF) = false := by
  have hqword := quoteWord_ne_zero_of_unescaped hj hq
  have hquote : (List.range (blocksOf bs.length)).any
      (fun i => decide (quoteWord bs i ≠ 0)) = true := by
    rw [List.any_eq_true]
    refine ⟨j / 64, List.mem_range.mpr (block_index_lt bs hj), ?_⟩
    simpa only [decide_eq_true_eq] using hqword
  unfold anyHi at hhi
  rw [hquote] at hhi
  simpa using hhi

/-! ### Noncharacters and the `0xB7`/`0xBF` census

Every UTF-8 encoding of a noncharacter carries a `0xB7` or a `0xBF`: the
`U+FDD0..U+FDEF` range has `EF B7 xx`, and `U+nFFFE`/`U+nFFFF` end in `BF BE` or
`BF BF`.  The per-character facts are proved once, then the reading is peeled. -/

/-- A three-byte noncharacter's second byte is `0xB7` (the `FDD0..FDEF` range)
or `0xBF` (the `FFFE`/`FFFF` range). -/
theorem three_nonchar_byte {b0 b1 b2 : UInt8} {c : Nat}
    (hb0 : (0xE0 : Nat) ≤ b0.toNat) (hb0' : b0.toNat < 0xF0)
    (hb1 : (0x80 : Nat) ≤ b1.toNat) (hb1' : b1.toNat ≤ 0xBF)
    (hb2 : (0x80 : Nat) ≤ b2.toNat) (hb2' : b2.toNat ≤ 0xBF)
    (hc : c = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
      (b2.toNat - 0x80))
    (hnc : IsNoncharacter c = true) : b1 = 0xB7 ∨ b1 = 0xBF := by
  have hc_lt : c < 0x10000 := by omega
  have hb7 : (0xB7 : UInt8).toNat = 0xB7 := by decide
  have hbf : (0xBF : UInt8).toNat = 0xBF := by decide
  rcases isNoncharacter_true_imp hnc with ⟨hlo, hhi⟩ | hm | hm
  · have hu : b1.toNat - 0x80 = 0x37 := by omega
    left
    apply UInt8.toNat_inj.mp
    rw [hb7]
    omega
  · have hc' : c = 0xFFFE := by
      have hmod : c % 0x10000 = c := Nat.mod_eq_of_lt hc_lt
      omega
    have hu : b1.toNat - 0x80 = 0x3F := by omega
    right
    apply UInt8.toNat_inj.mp
    rw [hbf]
    omega
  · have hc' : c = 0xFFFF := by
      have hmod : c % 0x10000 = c := Nat.mod_eq_of_lt hc_lt
      omega
    have hu : b1.toNat - 0x80 = 0x3F := by omega
    right
    apply UInt8.toNat_inj.mp
    rw [hbf]
    omega

/-- A four-byte noncharacter's third byte is `0xB7` or `0xBF`. -/
theorem four_nonchar_byte {b0 b1 b2 b3 : UInt8} {c : Nat}
    (hb0 : (0xF0 : Nat) ≤ b0.toNat) (hb0' : b0.toNat < 0xF5)
    (hb1 : (0x80 : Nat) ≤ b1.toNat) (hb1' : b1.toNat ≤ 0xBF)
    (hb2 : (0x80 : Nat) ≤ b2.toNat) (hb2' : b2.toNat ≤ 0xBF)
    (hb3 : (0x80 : Nat) ≤ b3.toNat) (hb3' : b3.toNat ≤ 0xBF)
    (hc : c = (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80))
    (hnc : IsNoncharacter c = true) : b2 = 0xB7 ∨ b2 = 0xBF := by
  have hb7 : (0xB7 : UInt8).toNat = 0xB7 := by decide
  have hbf : (0xBF : UInt8).toNat = 0xBF := by decide
  rcases isNoncharacter_true_imp hnc with ⟨hlo, hhi⟩ | hm | hm
  · have hu : b2.toNat - 0x80 = 0x37 := by omega
    left
    apply UInt8.toNat_inj.mp
    rw [hb7]
    omega
  · have hu : b2.toNat - 0x80 = 0x3F := by omega
    right
    apply UInt8.toNat_inj.mp
    rw [hbf]
    omega
  · have hu : b2.toNat - 0x80 = 0x3F := by omega
    right
    apply UInt8.toNat_inj.mp
    rw [hbf]
    omega

/-- A completed `decodeHead` of a noncharacter has a `0xB7` or `0xBF` byte. -/
theorem no_nonchar_of_decodeHead_nil {x : List UInt8} {c : Nat}
    (hd : decodeHead x = some (c, []))
    (hno : ∀ b ∈ x, (b = 0xB7 || b = 0xBF) = false) :
    IsNoncharacter c = false := by
  obtain ⟨b0, pre, hx, hprelen, hpre, hd2⟩ := decodeHead_decompose hd
  have hx' : x = b0 :: pre := by simpa using hx
  have hmem : ∀ y ∈ b0 :: pre, (y = 0xB7 || y = 0xBF) = false := by
    intro y hy
    exact hno y (by rw [hx']; exact hy)
  cases pre with
  | nil =>
      have h0 : b0 < 0x80 := by
        by_cases h : b0 < 0x80
        · exact h
        · exfalso
          simp [decodeHead, h] at hd2
      have hc : (b0.toNat, ([] : List UInt8)) = (c, []) := by
        simpa [decodeHead, h0] using hd2
      have hc' : b0.toNat = c := (Prod.mk.injEq ..).mp hc |>.1
      rw [← hc']
      apply isNoncharacter_false_of_lt_fdd0
      have := UInt8.lt_iff_toNat_lt.mp h0
      simp only [UInt8.toNat_ofNat] at this
      omega
  | cons b1 pre1 =>
      cases pre1 with
      | nil =>
          by_cases h0 : b0 < 0x80
          · simp [decodeHead, h0] at hd2
          by_cases h1 : b0 < 0xC2
          · simp [decodeHead, h0, h1] at hd2
          by_cases h2 : b0 < 0xE0
          · by_cases ht : IsUtf8Tail b1 = true
            · simp [decodeHead, h0, h1, h2, ht] at hd2
              have hb1 := (isUtf8Tail_iff b1).mp ht
              have hc : (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80) = c := hd2
              apply isNoncharacter_false_of_lt_fdd0
              have h0lo : (0xC2 : Nat) ≤ b0.toNat := by
                have := UInt8.not_lt.mp h1
                simpa using (UInt8.le_iff_toNat_le.mp this)
              have h0hi : b0.toNat < 0xE0 := by
                simpa using (UInt8.lt_iff_toNat_lt.mp h2)
              omega
            · simp [decodeHead, h0, h1, h2, ht] at hd2
          · simp [decodeHead, h0, h1, h2] at hd2
      | cons b2 pre2 =>
          cases pre2 with
          | nil =>
              by_cases h0 : b0 < 0x80
              · simp [decodeHead, h0] at hd2
              by_cases h1 : b0 < 0xC2
              · simp [decodeHead, h0, h1] at hd2
              by_cases h2 : b0 < 0xE0
              · simp [decodeHead, h0, h1, h2] at hd2
              by_cases h3 : b0 < 0xF0
              · by_cases ht : (IsUtf8Tail b1 && IsUtf8Tail b2) = true
                · simp [decodeHead, h0, h1, h2, h3, ht] at hd2
                  have ht1 : IsUtf8Tail b1 = true := (Bool.and_eq_true ..).mp ht |>.1
                  have ht2 : IsUtf8Tail b2 = true := (Bool.and_eq_true ..).mp ht |>.2
                  have hb1 := (isUtf8Tail_iff b1).mp ht1
                  have hb2 := (isUtf8Tail_iff b2).mp ht2
                  have h0lo : (0xE0 : Nat) ≤ b0.toNat := by
                    have := UInt8.not_lt.mp h2
                    simpa using (UInt8.le_iff_toNat_le.mp this)
                  have h0hi : b0.toNat < 0xF0 := by
                    simpa using (UInt8.lt_iff_toNat_lt.mp h3)
                  have hc : c = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                      (b2.toNat - 0x80) := hd2.symm
                  cases hnc : IsNoncharacter c with
                  | false => rfl
                  | true =>
                      exfalso
                      have hbyte := three_nonchar_byte h0lo h0hi hb1.1 hb1.2 hb2.1 hb2.2 hc hnc
                      have hno1 : (b1 = 0xB7 || b1 = 0xBF) = false := by
                        exact hmem b1 (by simp)
                      rcases hbyte with rfl | rfl <;> simp at hno1
                · simp [decodeHead, h0, h1, h2, h3, ht] at hd2
              · simp [decodeHead, h0, h1, h2, h3] at hd2
          | cons b3 pre3 =>
              have h3nil : pre3 = [] := by
                have := hprelen
                rw [List.length_cons, List.length_cons, List.length_cons] at this
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst h3nil
              by_cases h0 : b0 < 0x80
              · simp [decodeHead, h0] at hd2
              by_cases h1 : b0 < 0xC2
              · simp [decodeHead, h0, h1] at hd2
              by_cases h2 : b0 < 0xE0
              · simp [decodeHead, h0, h1, h2] at hd2
              by_cases h3 : b0 < 0xF0
              · simp [decodeHead, h0, h1, h2, h3] at hd2
              by_cases h4 : b0 < 0xF5
              · by_cases ht : (IsUtf8Tail b1 && IsUtf8Tail b2 && IsUtf8Tail b3) = true
                · simp [decodeHead, h0, h1, h2, h3, h4, ht] at hd2
                  have ht12 : (IsUtf8Tail b1 && IsUtf8Tail b2) = true :=
                    (Bool.and_eq_true ..).mp ht |>.1
                  have ht3 : IsUtf8Tail b3 = true := (Bool.and_eq_true ..).mp ht |>.2
                  have ht1 : IsUtf8Tail b1 = true := (Bool.and_eq_true ..).mp ht12 |>.1
                  have ht2 : IsUtf8Tail b2 = true := (Bool.and_eq_true ..).mp ht12 |>.2
                  have hb1 := (isUtf8Tail_iff b1).mp ht1
                  have hb2 := (isUtf8Tail_iff b2).mp ht2
                  have hb3 := (isUtf8Tail_iff b3).mp ht3
                  have h0lo : (0xF0 : Nat) ≤ b0.toNat := by
                    have := UInt8.not_lt.mp h3
                    simpa using (UInt8.le_iff_toNat_le.mp this)
                  have h0hi : b0.toNat < 0xF5 := by
                    simpa using (UInt8.lt_iff_toNat_lt.mp h4)
                  have hc : c = (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := hd2.symm
                  cases hnc : IsNoncharacter c with
                  | false => rfl
                  | true =>
                      exfalso
                      have hbyte := four_nonchar_byte h0lo h0hi hb1.1 hb1.2 hb2.1 hb2.2
                        hb3.1 hb3.2 hc hnc
                      have hno2 : (b2 = 0xB7 || b2 = 0xBF) = false := by
                        exact hmem b2 (by simp)
                      rcases hbyte with rfl | rfl <;> simp at hno2
                · simp [decodeHead, h0, h1, h2, h3, h4, ht] at hd2
              · simp [decodeHead, h0, h1, h2, h3, h4] at hd2

/-- A reading with no `0xB7`/`0xBF` byte has no noncharacter. -/
theorem escapeCodePoints_no_nonchar_of_no_b7bf :
    ∀ (bs : List UInt8) (cps : List Nat), escapeCodePoints bs = some cps →
      (∀ b ∈ bs, (b = 0xB7 || b = 0xBF) = false) →
      ∀ c ∈ cps, IsNoncharacter c = false := by
  suffices h : ∀ (n : Nat) (bs : List UInt8), bs.length = n →
      ∀ (cps : List Nat), escapeCodePoints bs = some cps →
      (∀ b ∈ bs, (b = 0xB7 || b = 0xBF) = false) →
      ∀ c ∈ cps, IsNoncharacter c = false by
    intro bs cps hread hno c hc
    exact h bs.length bs rfl cps hread hno c hc
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro bs hlen cps hread hno c hc
      cases bs with
      | nil =>
          have hnil : cps = [] := by
            simpa [escapeCodePoints, escapeCodePointsGo] using hread
          subst hnil
          simp at hc
      | cons b t =>
          obtain ⟨c0, rest, cps', hdec, hread_rest, hcps⟩ := escapeCodePoints_cons_some hread
          subst hcps
          obtain ⟨b0, pre, hsplit, hprelen, hpre, hd2⟩ := decodeHead_decompose hdec
          have hno_rest : ∀ y ∈ rest, (y = 0xB7 || y = 0xBF) = false := by
            intro y hy
            exact hno y (by rw [hsplit]; exact List.mem_append.mpr (Or.inr hy))
          have hno_char : ∀ y ∈ b0 :: pre, (y = 0xB7 || y = 0xBF) = false := by
            intro y hy
            exact hno y (by rw [hsplit]; exact List.mem_append.mpr (Or.inl hy))
          rcases List.mem_cons.mp hc with rfl | hc
          · exact no_nonchar_of_decodeHead_nil hd2 hno_char
          · have hrest_lt : rest.length < n := by
              have hlt := decodeHead_length_lt hdec
              omega
            exact ih rest.length hrest_lt rest rfl cps' hread_rest hno_rest c hc

/-- The source noncharacter refusal from the `0xB7`/`0xBF` census. -/
theorem not_hasNonchar_of_no_b7bf {body : List UInt8} {cps : List Nat}
    (hread : escapeCodePoints body = some cps)
    (hno : body.any (fun b => b = 0xB7 || b = 0xBF) = false) :
    ¬ HasNonchar cps := by
  have hforall : ∀ b ∈ body, (b = 0xB7 || b = 0xBF) = false := by
    intro b hb
    simpa only [Bool.eq_false_iff] using List.any_eq_false.mp hno b hb
  rintro ⟨c, hc, hnc⟩
  have hfalse := escapeCodePoints_no_nonchar_of_no_b7bf body cps hread hforall c hc
  rw [hfalse] at hnc
  exact Bool.noConfusion hnc

/-- A code point of a list with no noncharacter is not a noncharacter. -/
theorem isNoncharacter_false_of_not_hasNonchar {cps : List Nat}
    (h : ¬ HasNonchar cps) {c : Nat} (hc : c ∈ cps) : IsNoncharacter c = false := by
  cases hh : IsNoncharacter c with
  | false => rfl
  | true => exact absurd ⟨c, hc, hh⟩ h

/-! ### The escape's decoding, and the readings of the pieces -/

/-- A one-byte reading: an ASCII byte reads as its own code point. -/
theorem escapeCodePoints_singleton_ascii {b : UInt8} (hb : b < 0x80) :
    escapeCodePoints [b] = some [b.toNat] := by
  rw [escapeCodePoints_eq_map_of_decodeHead (decodeHead_ascii hb)]
  simp [escapeCodePoints, escapeCodePointsGo]

/-- A code point's encoding reads back as that code point. -/
theorem escapeCodePoints_utf8Encode_single {cp : Nat} (h : cp ≤ 0x10FFFF) :
    escapeCodePoints (utf8Encode cp) = some [cp] := by
  have henc := escapeCodePoints_encode [cp] (by
    intro c hc
    simp only [List.mem_singleton] at hc
    omega)
  simpa using henc

/-- Every escape's output bytes read as code points. -/
theorem escapeAt_reads {bs : List UInt8} {q : Nat} {bytes : List UInt8} {adv : Nat}
    (h : escapeAt bs q = some (bytes, adv)) :
    ∃ ec, escapeCodePoints bytes = some ec := by
  rcases escapeAt_cases h with ⟨c1, b, h1, hs, hb, had⟩
    | ⟨cp, h1, hx, ht, hb, had⟩
    | ⟨cp, cp', a, h1, hx, ht, hb, had⟩
  · subst hb
    subst adv
    have hlt : b < 0x80 := by
      rcases simpleEscape_literal hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (simp_all [simpleEscape]; subst b; decide)
    exact ⟨[b.toNat], escapeCodePoints_singleton_ascii hlt⟩
  · subst hb
    subst adv
    exact ⟨[cp], escapeCodePoints_utf8Encode_single
      (Nat.le_trans (hex4_le bs (q + 2) hx) (by decide))⟩
  · subst hb
    subst adv
    exact ⟨[cp'], escapeCodePoints_utf8Encode_single (surrogateTail_le bs q cp cp' a ht)⟩

/-- Dropping a run of ASCII bytes drops the same number of code points, and the
dropped prefix reads as ASCII code points. -/
theorem escapeCodePoints_drop_ascii_run_lt (x : List UInt8) (ci : List Nat) (n : Nat)
    (hread : escapeCodePoints x = some ci)
    (hbytes : ∀ j, j < n → ∃ b, x[j]? = some b ∧ b < 0x80) :
    ∃ as ci', ci = as ++ ci' ∧ as.length = n ∧
      (∀ c ∈ as, c < 0x80) ∧ escapeCodePoints (x.drop n) = some ci' := by
  induction n generalizing x ci with
  | zero =>
      exact ⟨[], ci, by simp, by simp, by simp, by simpa using hread⟩
  | succ n ih =>
      obtain ⟨b, hb0, hblt⟩ := hbytes 0 (by omega)
      cases x with
      | nil => simp at hb0
      | cons b' t =>
          have hb0' : b' = b := Option.some.inj hb0
          subst hb0'
          have hdec : decodeHead (b' :: t) = some (b'.toNat, t) := decodeHead_ascii hblt
          have hmap := escapeCodePoints_eq_map_of_decodeHead hdec
          rw [hmap] at hread
          cases hr : escapeCodePoints t with
          | none => simp [hr] at hread
          | some ci0 =>
              rw [hr] at hread
              simp only [Option.map_some] at hread
              obtain hci := Option.some.inj hread
              change b'.toNat :: ci0 = ci at hci
              obtain ⟨as, ci', hci0, hlen, hasAscii, hdrop⟩ :=
                ih t ci0 hr (by
                  intro j hj
                  obtain ⟨b2, hb2, hl⟩ := hbytes (j + 1) (by omega)
                  exact ⟨b2, by simpa using hb2, hl⟩)
              refine ⟨b'.toNat :: as, ci', ?_, ?_, ?_, ?_⟩
              · rw [← hci, hci0]
                rfl
              · simp [hlen]
              · intro c hc
                rcases List.mem_cons.mp hc with rfl | hc
                · have := UInt8.lt_iff_toNat_lt.mp hblt
                  simpa only [UInt8.toNat_ofNat] using this
                · exact hasAscii c hc
              · simpa using hdrop

/-! ### The decode's source/output reading transfer

The output is the interleaving of the raw copies and the escapes' encodings; the
source is the same interleaving with each encoding replaced by the escape's ASCII
source bytes.  A noncharacter in the source reading therefore came from a raw
copy, whose bytes the output also carries verbatim. -/

theorem source_out_transfer (bs : List UInt8) :
    ∀ (i : Nat) (ps : List Nat), Spaced bs i ps →
      (∀ q ∈ ps, ∃ b, bs[q]? = some b ∧
        IsEscapeLane (classCarryAt bs ⟨true, false⟩ q) b = true) →
      ∀ (pos : Nat) (out out' : List UInt8) (ks : Nat) (ci oc : List Nat),
        escapeCodePoints (bs.drop i) = some ci →
        escapeCodePoints out = some oc →
        escapeDecodeGo bs i pos ps out = .decoded out' ks →
        ∃ oc', escapeCodePoints out' = some oc' ∧
          (∀ c ∈ oc, c ∈ oc') ∧
          (∀ c ∈ ci, IsNoncharacter c = true → c ∈ oc') := by
  intro i ps hsp
  induction hsp with
  | nil i =>
      intro hlane pos out out' ks ci oc hci hoc hrun
      have hrun' : out ++ bs.drop i = out' ∧ pos = ks := by
        simpa [escapeDecodeGo] using hrun
      obtain ⟨rfl, rfl⟩ := hrun'
      refine ⟨oc ++ ci, ?_, ?_, ?_⟩
      · exact escapeCodePoints_append hoc hci
      · intro c hc
        exact List.mem_append.mpr (Or.inl hc)
      · intro c hc _
        exact List.mem_append.mpr (Or.inr hc)
  | control i q qs b hi hb hctl =>
      intro hlane pos out out' ks ci oc hci hoc hrun
      exfalso
      have hlt := lt_length_of_getElem?_eq_some hb
      have hrun' := hrun
      simp only [escapeDecodeGo, if_neg (show ¬ bs.length ≤ q from by omega), hb, hctl]
        at hrun'
      cases hrun'
  | refuse i q qs hi hlt href =>
      intro hlane pos out out' ks ci oc hci hoc hrun
      exfalso
      have hrun' := hrun
      simp only [escapeDecodeGo, if_neg (show ¬ bs.length ≤ q from by omega),
        List.getElem?_eq_getElem hlt] at hrun'
      split at hrun' <;> simp_all
  | step i q qs adv bytes b hiq hb hctl hesc hlen hadv ihsp ih =>
      intro hlane pos out out' ks ci oc hci hoc hrun
      have hlt : q < bs.length := lt_length_of_getElem?_eq_some hb
      obtain ⟨b0, hb0, hlaneq⟩ := hlane q (by simp)
      have hbeq : b = b0 := by
        rw [hb] at hb0
        exact Option.some.inj hb0
      subst hbeq
      have hbAscii : b < 0x80 := isEscapeLane_lt hlaneq
      have hb5C : b = 0x5C := isEscapeLane_backslash hlaneq hctl
      have hq5C : bs[q]? = some 0x5C := by
        simpa [hb5C] using hb
      have hrun' : escapeDecodeGo bs (q + adv) (if adv = 12 then pos + 2 else pos + 1)
          (if adv = 12 then qs.drop 1 else qs)
          ((out ++ (bs.drop i).take (q - i)) ++ bytes) = .decoded out' ks := by
        by_cases h12 : adv = 12
        · rw [if_pos h12]
          cases qs with
          | nil =>
              simpa [escapeDecodeGo, show ¬ bs.length ≤ q from by omega, hb, hctl,
                hesc, if_pos h12] using hrun
          | cons q' qs' =>
              simpa [escapeDecodeGo, show ¬ bs.length ≤ q from by omega, hb, hctl,
                hesc, if_pos h12] using hrun
        · rw [if_neg h12]
          simpa [escapeDecodeGo, show ¬ bs.length ≤ q from by omega, hb, hctl,
            hesc, if_neg h12] using hrun
      have hget : (bs.drop i)[q - i]? = some b := by
        rw [List.getElem?_drop, show i + (q - i) = q from by omega]
        exact hb
      obtain ⟨a, c, hci_eq, hraw, hcdrop⟩ :=
        escapeCodePoints_split_ascii (bs.drop i) ci (q - i) b hci hget hbAscii
      have hqread : escapeCodePoints (bs.drop q) = some c := by
        rw [List.drop_drop, show i + (q - i) = q from by omega] at hcdrop
        exact hcdrop
      have hsrcAscii : ∀ j, j < adv → ∃ b2, (bs.drop q)[j]? = some b2 ∧ b2 < 0x80 := by
        intro j hj
        obtain ⟨b2, hbj, hlt2⟩ := escapeAt_source_ascii hesc hq5C j hj
        exact ⟨b2, by rw [List.getElem?_drop]; exact hbj, hlt2⟩
      obtain ⟨as, ci', hc_eq, haslen, hasAscii, hsrcTail0⟩ :=
        escapeCodePoints_drop_ascii_run_lt (bs.drop q) c adv hqread hsrcAscii
      have hsrcTail : escapeCodePoints (bs.drop (q + adv)) = some ci' := by
        rw [List.drop_drop] at hsrcTail0
        exact hsrcTail0
      obtain ⟨ec, hecRead⟩ := escapeAt_reads hesc
      have hoc1 : escapeCodePoints ((out ++ (bs.drop i).take (q - i)) ++ bytes) =
          some ((oc ++ a) ++ ec) :=
        escapeCodePoints_append (escapeCodePoints_append hoc hraw) hecRead
      have hlane_tail : ∀ q' ∈ (if adv = 12 then qs.drop 1 else qs),
          ∃ b', bs[q']? = some b' ∧
            IsEscapeLane (classCarryAt bs ⟨true, false⟩ q') b' = true := by
        intro q' hq'
        apply hlane q'
        by_cases h12 : adv = 12
        · rw [if_pos h12] at hq'
          exact List.mem_cons_of_mem q (List.mem_of_mem_drop hq')
        · rw [if_neg h12] at hq'
          exact List.mem_cons_of_mem q hq'
      obtain ⟨oc', hoc', hoc_sub, hci_trans⟩ :=
        ih hlane_tail (if adv = 12 then pos + 2 else pos + 1) _ out' ks ci'
          ((oc ++ a) ++ ec) hsrcTail hoc1 hrun'
      refine ⟨oc', hoc', ?_, ?_⟩
      · intro c hc
        exact hoc_sub c
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
      · intro c hc hnc
        rw [hci_eq] at hc
        rcases List.mem_append.mp hc with hca | hcrest
        · exact hoc_sub c
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hca))))
        · rw [hc_eq] at hcrest
          rcases List.mem_append.mp hcrest with hcas | hcci
          · have hltA := hasAscii c hcas
            have hf := isNoncharacter_false_of_lt_fdd0
              (Nat.lt_trans hltA (by decide : (0x80 : Nat) < 0xFDD0))
            rw [hf] at hnc
            exact Bool.noConfusion hnc
          · exact hci_trans c hcci hnc

/-! ### The source noncharacter refusal from the decode -/

theorem source_nonchar_of_decoded {body out : List UInt8} {k : Nat}
    (hdec : escapeDecode body (bodyPositions body) = .decoded out k)
    (hnc : ∀ cps, escapeCodePoints out = some cps → ∀ c ∈ cps, IsNoncharacter c = false) :
    ∀ cps, escapeCodePoints body = some cps → ∀ c ∈ cps, IsNoncharacter c = false := by
  intro cps hread
  have hsp : Spaced body 0 (bodyPositions body) := escapePositionsFrom_spaced body
  have hlane : ∀ q ∈ bodyPositions body, ∃ b, body[q]? = some b ∧
      IsEscapeLane (classCarryAt body ⟨true, false⟩ q) b = true := by
    intro q hq
    exact escapePositionsFrom_mem.mp hq
  have hrun : escapeDecodeGo body 0 0 (bodyPositions body) [] = .decoded out k := by
    simpa [escapeDecode] using hdec
  obtain ⟨oc', hoc', hoc_sub, htrans⟩ :=
    source_out_transfer body 0 (bodyPositions body) hsp hlane 0 [] out k cps []
      hread (by simp [escapeCodePoints, escapeCodePointsGo]) hrun
  have hclean := hnc oc' hoc'
  intro c hc
  cases hsur : IsNoncharacter c with
  | false => rfl
  | true =>
      have hf := hclean c (htrans c hc hsur)
      rw [hf] at hsur
      exact Bool.noConfusion hsur

/-! ### The walk's acceptance supplies the source noncharacter refusal -/

theorem source_nonchar_of_walk_ok (bs : List UInt8) (xp : List Nat) (hi : Bool)
    (p close : Nat)
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hclquote : atB bs close = 0x22)
    (hnoentry : ∀ j, p < j → j < close → entryAt bs j = false)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hwalk : walkBody bs xp hi p close = .ok ()) :
    ∀ cps, escapeCodePoints (stringBody bs p close) = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false := by
  intro cps hread
  have hp_lt : p < bs.length := by omega
  have hps : bodyEscapes xp p close = bodyPositions (stringBody bs p close) := by
    rw [hxp]
    exact bodyEscapes_staged_eq_bodyPositions hpc hcl hopen houtside
  have hbytep : atB bs p = 0x22 := by
    have h := isQuoteB_of_isUnescapedQuote hopen
    rw [IsQuoteB] at h
    have hb : alignByte bs p = 0x22 := of_decide_eq_true h
    rw [alignByte_eq_atB hp_lt] at hb
    exact hb
  rw [walkBody] at hwalk
  dsimp only at hwalk
  rw [hps] at hwalk
  rw [show (bs.drop (p + 1)).take (close - (p + 1)) = stringBody bs p close from rfl]
    at hwalk
  by_cases hempty : (bodyPositions (stringBody bs p close)).isEmpty
  · rw [if_pos hempty] at hwalk
    by_cases hhit : hi = true
    · rw [if_pos hhit] at hwalk
      have hnc_none : (bodyScan (stringBody bs p close)).nc = none := by
        cases hnc : (bodyScan (stringBody bs p close)).nc with
        | none => rfl
        | some ncat =>
            simp only [hnc] at hwalk
            cases hwalk
      have hutf8body : Utf8Chars (ByteString.literal (stringBody bs p close)) :=
        utf8Chars_stringBody hutf8 hbytep hclquote hpc hcl
      obtain ⟨cps0, hread0, hscalar0⟩ := escapeCodePoints_of_utf8Chars hutf8body
      have hcps_eq : cps = cps0 := by
        apply Option.some.inj
        rw [← hread]
        exact hread0
      have hns : ¬ HasSurrogate cps := by
        rintro ⟨c, hc, hsur⟩
        have hs := hscalar0 c (by rwa [hcps_eq] at hc)
        exact hs.2 ((isSurrogateCp_iff c).mp hsur)
      have hsur_none := (bodyScan_sur_none_iff hread).mpr hns
      have hnot := (bodyScan_nc_none_iff hread hsur_none).mp hnc_none
      intro c hc
      exact isNoncharacter_false_of_not_hasNonchar hnot hc
    · have hhif : hi = false := by
        cases hi with
        | false => rfl
        | true => exact absurd rfl hhit
      rw [if_neg hhit] at hwalk
      have hany : anyHi bs = false := by
        rw [← hhi]
        exact hhif
      have hno := anyHi_false_no_b7bf hp_lt hopen hany
      have hno_body :
          (stringBody bs p close).any (fun b => b = 0xB7 || b = 0xBF) = false := by
        apply List.any_eq_false.mpr
        intro b hb
        have hb_bs : b ∈ bs := by
          unfold stringBody at hb
          exact List.mem_of_mem_drop (List.mem_of_mem_take hb)
        simpa only [Bool.eq_false_iff] using (List.any_eq_false.mp hno) b hb_bs
      have hnot := not_hasNonchar_of_no_b7bf hread hno_body
      intro c hc
      exact isNoncharacter_false_of_not_hasNonchar hnot hc
  · rw [if_neg hempty] at hwalk
    cases hdecv : escapeDecode (stringBody bs p close)
        (bodyPositions (stringBody bs p close)) with
    | refused q k =>
        rw [hdecv] at hwalk
        simp at hwalk
    | decoded bytes k =>
        rw [hdecv] at hwalk
        dsimp only at hwalk
        have hsur_none : (bodyScan bytes).sur = none := by
          cases hs : (bodyScan bytes).sur with
          | none => rfl
          | some sur =>
              simp only [hs] at hwalk
              cases hwalk
        rw [hsur_none] at hwalk
        have hnc_none : (bodyScan bytes).nc = none := by
          cases hn : (bodyScan bytes).nc with
          | none => rfl
          | some ncs =>
              simp only [hn] at hwalk
              cases hwalk
        have hnc_out : ∀ cps0, escapeCodePoints bytes = some cps0 →
            ∀ c ∈ cps0, IsNoncharacter c = false := by
          intro cps0 hread0 c hc
          have hnot := (bodyScan_nc_none_iff hread0 hsur_none).mp hnc_none
          exact isNoncharacter_false_of_not_hasNonchar hnot hc
        exact source_nonchar_of_decoded hdecv hnc_out cps hread


/-! ### Source bytes and their readings

The permissive reading of a byte list (`escapeCodePoints`) is the reading of the
same bytes a string body is scanned with, before escapes are interpreted.  The
pieces of the scan each read cleanly: a raw character reads as its code point
(which a strict scan admits, hence is no noncharacter), and an escape's source
bytes are ASCII.  This file assembles those pieces into the body's reading. -/

/-! #### The escape source's ASCII bytes -/

/-- The byte of a two-character escape is ASCII. -/
theorem EscVal_literal {e : UInt8} {c : Nat} (h : EscVal e = some c) :
    e = 0x22 ∨ e = 0x5C ∨ e = 0x2F ∨ e = 0x62 ∨ e = 0x66 ∨ e = 0x6E ∨ e = 0x72 ∨
      e = 0x74 := by
  by_cases h1 : e = 0x22
  · exact Or.inl h1
  by_cases h2 : e = 0x5C
  · exact Or.inr (Or.inl h2)
  by_cases h3 : e = 0x2F
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : e = 0x62
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : e = 0x66
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases h6 : e = 0x6E
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  by_cases h7 : e = 0x72
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  by_cases h8 : e = 0x74
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))))
  · exfalso
    unfold EscVal at h
    simp at h

/-- The byte of a two-character escape is ASCII. -/
theorem EscVal_lt_80 {e : UInt8} {c : Nat} (h : EscVal e = some c) : e < 0x80 := by
  rcases EscVal_literal h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The four bytes of a `Hex4` read are ASCII. -/
theorem Hex4_digits_lt {h0 h1 h2 h3 : UInt8} {c : Nat}
    (h : Hex4 h0 h1 h2 h3 = some c) :
    h0 < 0x80 ∧ h1 < 0x80 ∧ h2 < 0x80 ∧ h3 < 0x80 := by
  unfold Hex4 at h
  split at h
  · rename_i x y z w gx gy gz gw
    have e0 : hexDigit h0 = some x := by rw [hexDigit_eq_HexVal]; exact gx
    have e1 : hexDigit h1 = some y := by rw [hexDigit_eq_HexVal]; exact gy
    have e2 : hexDigit h2 = some z := by rw [hexDigit_eq_HexVal]; exact gz
    have e3 : hexDigit h3 = some w := by rw [hexDigit_eq_HexVal]; exact gw
    exact ⟨hexDigit_lt e0, hexDigit_lt e1, hexDigit_lt e2, hexDigit_lt e3⟩
  · simp at h

/-! #### Readings of ASCII bytes -/

/-- A byte list of ASCII bytes reads as its code points. -/
theorem escapeCodePoints_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 0x80) :
    escapeCodePoints l = some (l.map UInt8.toNat) := by
  induction l with
  | nil => simp [escapeCodePoints, escapeCodePointsGo]
  | cons b t ih =>
      have hb : b < 0x80 := h b (by simp)
      have ht : ∀ y ∈ t, y < 0x80 := fun y hy => h y (by simp [hy])
      rw [escapeCodePoints_eq_map_of_decodeHead (decodeHead_ascii hb), ih ht]
      simp

/-- An ASCII byte list reads cleanly: every code point is below `U+FDD0`. -/
theorem escapeCodePoints_ascii_clean (l : List UInt8) (hl : ∀ b ∈ l, b < 0x80) :
    ∃ cps, escapeCodePoints l = some cps ∧ ∀ c ∈ cps, IsNoncharacter c = false := by
  refine ⟨l.map UInt8.toNat, escapeCodePoints_ascii l hl, ?_⟩
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  apply isNoncharacter_false_of_lt_fdd0
  have hlt : b.toNat < 0x80 := by
    have := UInt8.lt_iff_toNat_lt.mp (hl b hb)
    simpa using this
  omega

/-! #### A reading splits at a successful prefix -/

/-- If a byte list reads, and a prefix of it reads, the suffix reads too and the
readings concatenate.  The prefix's own reading is the boundary condition. -/
theorem escapeCodePoints_append_cancel_left {a b : List UInt8} {ca c : List Nat}
    (ha : escapeCodePoints a = some ca)
    (hc : escapeCodePoints (a ++ b) = some c) :
    ∃ cb, escapeCodePoints b = some cb ∧ c = ca ++ cb := by
  have happ := escapeCodePointsGo_append_aux (a.length + 1) a [] ca ha b
  have hmono := escapeCodePointsGo_mono_ge (bs := a ++ b) (acc := [])
    (k := (a ++ b).length + 1) (by omega) 1
  have hgo : escapeCodePointsGo (b.length + 1) b ca.reverse = some c := by
    rw [← happ]
    rw [show a.length + 1 + b.length + 1 = (a ++ b).length + 1 + 1 by
      simp only [List.length_append] at *; omega]
    rw [hmono]
    simpa [escapeCodePoints] using hc
  rw [escapeCodePointsGo_seed] at hgo
  have hseed : escapeCodePointsGo (b.length + 1) b [] = escapeCodePoints b := rfl
  rw [hseed] at hgo
  simp only [List.reverse_reverse] at hgo
  cases hb : escapeCodePoints b with
  | none => rw [hb] at hgo; simp at hgo
  | some cb =>
      rw [hb] at hgo
      simp only [Option.map_some, Option.some.injEq] at hgo
      exact ⟨cb, rfl, hgo.symm⟩

/-! #### Each strict character's source bytes read cleanly -/

/-- A strict character's source bytes are a prefix of its byte string whose
reading has no noncharacter. -/
theorem strChar_reads {b : ByteString} {c : Nat} {mid : ByteString}
    (h : StrChar .strict b c mid) :
    ∃ pre : List UInt8, b.toList = pre ++ mid.toList ∧
      ∃ pc : List Nat, escapeCodePoints pre = some pc ∧
        ∀ d ∈ pc, IsNoncharacter d = false := by
  cases h with
  | unescaped hutf hctrl hq hb hm =>
      obtain ⟨p, hpb, hchar, _hlead, _htail⟩ := utf8Char_prefix hutf
      refine ⟨p.toList, ?_, ?_⟩
      · rw [hpb, ByteString.toList_append]
      · have hchar0 : Utf8Char p c ByteString.empty := by
          have := hchar ByteString.empty
          rwa [ByteString.append_empty] at this
        have hdec : decodeHead p.toList = some (c, []) := by
          rw [ByteString.toList_eq_data_toList]
          simpa [ByteString.data_toList_empty] using decodeHead_of_utf8Char hchar0
        refine ⟨[c], ?_, ?_⟩
        · rw [escapeCodePoints_eq_map_of_decodeHead hdec]
          simp [escapeCodePoints, escapeCodePointsGo]
        · intro d hd
          simp only [List.mem_singleton] at hd
          subst hd
          exact hm.2
  | short hv =>
      rename_i e
      refine ⟨[0x5C, e], ?_, ?_⟩
      · simp
      · exact escapeCodePoints_ascii_clean [0x5C, e] (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h
          · exact h ▸ (by decide : (0x5C : UInt8) < 0x80)
          · exact h ▸ EscVal_lt_80 hv)
  | escU hx hs hm =>
      rename_i h0 h1 h2 h3
      refine ⟨[0x5C, 0x75, h0, h1, h2, h3], ?_, ?_⟩
      · simp
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := Hex4_digits_lt hx
        exact escapeCodePoints_ascii_clean [0x5C, 0x75, h0, h1, h2, h3] (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h | h
          · exact h ▸ (by decide : (0x5C : UInt8) < 0x80)
          · exact h ▸ (by decide : (0x75 : UInt8) < 0x80)
          · exact h ▸ hd0
          · exact h ▸ hd1
          · exact h ▸ hd2
          · exact h ▸ hd3)
  | escPair hhi hlo hh hl hc hm =>
      rename_i h0 h1 h2 h3 l0 l1 l2 l3 hi lo
      refine ⟨[0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75, l0, l1, l2, l3], ?_, ?_⟩
      · simp
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := Hex4_digits_lt hhi
        obtain ⟨le0, le1, le2, le3⟩ := Hex4_digits_lt hlo
        exact escapeCodePoints_ascii_clean
          [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75, l0, l1, l2, l3] (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h | h | h | h | h | h | h | h
          · exact h ▸ (by decide : (0x5C : UInt8) < 0x80)
          · exact h ▸ (by decide : (0x75 : UInt8) < 0x80)
          · exact h ▸ hd0
          · exact h ▸ hd1
          · exact h ▸ hd2
          · exact h ▸ hd3
          · exact h ▸ (by decide : (0x5C : UInt8) < 0x80)
          · exact h ▸ (by decide : (0x75 : UInt8) < 0x80)
          · exact h ▸ le0
          · exact h ▸ le1
          · exact h ▸ le2
          · exact h ▸ le3)
  | escLone hm _ _ => exact absurd hm (by decide)

/-! #### The body's reading -/

/-- A strict `StrChars` derivation whose terminator follows the body `body` reads
`body` cleanly: the characters before the terminator are a prefix of the byte
string, and each reads cleanly. -/
theorem strChars_body_clean_aux {b : ByteString} {cs : List Nat} {rest : ByteString}
    (h : StrChars .strict b cs rest) :
    ∀ (body : List UInt8), b.toList = body ++ 0x22 :: rest.toList →
      ∀ cps, escapeCodePoints body = some cps →
        ∀ d ∈ cps, IsNoncharacter d = false := by
  induction h with
  | nil =>
      intro body hb cps hc d hd
      have hlen : body.length = 0 := by
        have := congrArg List.length hb
        simp only [ByteString.toList_cons, List.length_cons, List.length_append] at this
        omega
      have hbody : body = [] := List.eq_nil_of_length_eq_zero hlen
      subst hbody
      have hc0 : cps = [] := by
        simpa [escapeCodePoints, escapeCodePointsGo] using hc
      subst hc0
      simp at hd
  | @cons b0 c0 mid rest0 cs0 hch hr ih =>
      intro body hb cps hc d hd
      obtain ⟨pre, hpreb, pc, hpre_read, hpre_clean⟩ := strChar_reads hch
      have hsplit : body ++ 0x22 :: rest0.toList = pre ++ mid.toList := by
        rw [← hb, hpreb]
      by_cases hle : body.length ≤ pre.length
      · have hbody_eq : body = pre.take body.length := by
          have htake := congrArg (List.take body.length) hsplit
          rw [List.take_append, List.take_append, Nat.sub_self,
            Nat.sub_eq_zero_of_le hle] at htake
          simpa using htake
        have hpre_split : pre = body ++ pre.drop body.length := by
          have h := (List.take_append_drop body.length pre).symm
          rw [← hbody_eq] at h
          exact h
        rw [hpre_split] at hpre_read
        obtain ⟨cs2, _hcs2, hpc⟩ := escapeCodePoints_append_cancel_left hc hpre_read
        exact hpre_clean d (hpc ▸ List.mem_append_left cs2 hd)
      · have hlt : pre.length < body.length := Nat.lt_of_not_le hle
        have hpre_eq : body.take pre.length = pre := by
          have htake := congrArg (List.take pre.length) hsplit
          rw [List.take_append, List.take_append, Nat.sub_self,
            Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] at htake
          simpa using htake
        have hbody_split : body = pre ++ body.drop pre.length := by
          have h := (List.take_append_drop pre.length body).symm
          rw [hpre_eq] at h
          exact h
        have hmid : mid.toList = body.drop pre.length ++ 0x22 :: rest0.toList := by
          have h' := hsplit
          rw [hbody_split, List.append_assoc] at h'
          exact (List.append_cancel_left h').symm
        have hbody_read : escapeCodePoints (pre ++ body.drop pre.length) = some cps := by
          rw [← hbody_split]
          exact hc
        obtain ⟨cps', hcps', hc_eq⟩ :=
          escapeCodePoints_append_cancel_left hpre_read hbody_read
        rw [hc_eq] at hd
        rcases List.mem_append.mp hd with hpcm | hcsm
        · exact hpre_clean d hpcm
        · exact ih (body.drop pre.length) hmid cps' hcps' d hcsm

/-- **The scan's strictness refuses noncharacters in the raw body.**  A strict
string scan of a body followed by its closing quote leaves a code-point list with
no noncharacter; the permissive reading of the raw body accordingly has none. -/
theorem source_nonchar_of_strChars
    (B : List UInt8) (T : ByteString) (cs : List Nat)
    (hstr : StrChars .strict (ByteString.literal (B ++ 0x22 :: T.toList)) cs T) :
    ∀ cps, escapeCodePoints B = some cps → ∀ c ∈ cps, IsNoncharacter c = false := by
  intro cps hread c hc
  have hbody : (ByteString.literal (B ++ 0x22 :: T.toList)).toList =
      B ++ 0x22 :: T.toList := by simp
  exact strChars_body_clean_aux hstr B hbody cps hread c hc

/-- No interior byte of the body is an unescaped quote. -/
theorem body_no_unescaped_quote {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hnoentry : ∀ j, p < j → j < close → entryAt bs j = false) :
    ∀ u, u < (stringBody bs p close).length →
      isUnescapedQuote (classCarryAt (stringBody bs p close) ⟨true, false⟩ u)
        (atB (stringBody bs p close) u) = false := by
  intro u hu
  have hcl' : close ≤ bs.length := Nat.le_of_lt hcl
  have hulen : u < close - (p + 1) := by
    have := hu
    rw [length_stringBody hcl'] at this
    exact this
  have hj1 : p < p + 1 + u := by omega
  have hj2 : p + 1 + u < close := by omega
  have he := hnoentry (p + 1 + u) hj1 hj2
  unfold entryAt at he
  simp only [Bool.or_eq_false_iff] at he
  have huch : isUnescapedQuote (alignCarry bs (p + 1 + u)) (alignByte bs (p + 1 + u)) = false :=
    he.1.1
  have hcarry := classCarryAt_stringBody hpc hcl' houtside hopen (Nat.le_of_lt hulen)
  have hbyte : atB (stringBody bs p close) u = atB bs (p + 1 + u) := by
    unfold atB
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      stringBody_getElem?_of_lt (bs := bs) (p := p) (close := close) (u := u) hulen]
  have hbyte2 : atB bs (p + 1 + u) = alignByte bs (p + 1 + u) :=
    (alignByte_eq_atB (by omega)).symm
  rw [hcarry, hbyte, hbyte2]
  exact huch

/-! ### Assembly helpers -/

/-- The document's UTF-8 gate at the body slice. -/
theorem utf8_body_slice {bs : List UInt8} {p close : Nat}
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (hclquote : atB bs close = 0x22)
    (hutf8 : Utf8Chars (ByteString.literal bs)) :
    Utf8Chars (ByteString.literal
      (stringBody bs p close ++ 0x22 :: bs.drop (close + 1))) := by
  have hp_lt : p < bs.length := by omega
  have hbytep : atB bs p = 0x22 := by
    have hq : IsQuoteB (alignByte bs p) = true := isQuoteB_of_isUnescapedQuote hopen
    rw [IsQuoteB] at hq
    have hb : alignByte bs p = 0x22 := of_decide_eq_true hq
    rwa [alignByte_eq_atB hp_lt] at hb
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hp_lt, hbytep]
  obtain ⟨-, hdrop⟩ := utf8Chars_split_ascii hutf8 p 0x22 hget (by decide)
  rw [drop_p1_literal hpc hcl hclquote] at hdrop
  exact hdrop

theorem source_nonchar_of_scan_ok (bs : List UInt8) (p close : Nat)
    (hpc : p < close) (hcl : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hscan : ∃ cs : List Nat, ∃ stop : { m : Nat // m ≤ (ByteString.literal bs).size },
        scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop) ∧
          stop.val = close + 1) :
    ∀ cps, escapeCodePoints (stringBody bs p close) = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false := by
  obtain ⟨cs, stop, hsc, hstop⟩ := hscan
  obtain ⟨-, hqstop⟩ := stop_ge_and_quote hsc
  have hclquote : atB bs close = 0x22 := by
    have hidx : stop.val - 1 = close := by omega
    rwa [hidx] at hqstop
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
  rw [drop_p1_literal hpc hcl hclquote] at hfrom
  have hrest : rest = ByteString.literal (bs.drop (close + 1)) := by
    rw [hstop] at hdrop
    rw [← hdrop, ← literal_drop]
  rw [hrest] at hfrom
  have hBT : stringBody bs p close ++ 0x22 :: bs.drop (close + 1) =
      stringBody bs p close ++ 0x22 ::
        (ByteString.literal (bs.drop (close + 1))).toList := by
    simp [ByteString.toList_literal]
  rw [hBT] at hfrom
  exact source_nonchar_of_strChars (stringBody bs p close)
    (ByteString.literal (bs.drop (close + 1))) cs (scanCharsFrom_sound hfrom)

/-! ### Bridge assembly (walkBody iff scanCharsEnd) -/

/-! ## The backward half of the string scan bridge -/

private abbrev bodySt0 : ClassState := ⟨true, false⟩

/-! ### Byte transport -/

theorem body_atB_take_lt {l : List UInt8} {n j : Nat} (hj : j < n) :
    atB (l.take n) j = atB l j := by
  unfold atB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos hj]

theorem body_atB_append_left {a b : List UInt8} {j : Nat} (hj : j < a.length) :
    atB (a ++ b) j = atB a j := by
  unfold atB
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-! ### The escape-lane predicates -/

theorem body_isControlB_false_of_ge20 {b : UInt8} (h : (0x20 : UInt8) ≤ b) :
    IsControlB b = false := by
  apply isControlB_false_of_not_le
  intro hle
  rw [UInt8.le_iff_toNat_le] at h hle
  have h32 : (0x20 : UInt8).toNat = 32 := by decide
  have h31 : (0x1F : UInt8).toNat = 31 := by decide
  rw [h32] at h
  rw [h31] at hle
  omega

theorem body_ctrl_bsl_false_of_ge80 {b : UInt8} (h : (0x80 : UInt8) ≤ b) :
    IsControlB b = false ∧ IsBackslashB b = false :=
  ⟨body_isControlB_false_of_ge20 (uint8_le_trans (by decide) h),
    backslashB_false_of_ge80 h⟩

theorem body_lane_false_of_ctrl_bsl {st : ClassState} {b : UInt8}
    (hc : IsControlB b = false) (hb : IsBackslashB b = false) :
    IsEscapeLane st b = false := by
  unfold IsEscapeLane
  rw [hc, hb]
  simp

/-! ### `escAt` at or past the end -/

theorem body_escAt_nil_of_ge {bs : List UInt8} {st : ClassState} {i : Nat}
    (h : bs.length ≤ i) : escAt bs st i = [] := by
  cases he : escAt bs st i with
  | nil => rfl
  | cons q qs =>
      exfalso
      have hm : q ∈ escAt bs st i := by rw [he]; exact List.mem_cons_self ..
      obtain ⟨hik, hklt, -⟩ := mem_escAt.mp hm
      omega

/-! ### The common length/drop facts -/

theorem body_common {B : List UInt8} {T : ByteString} {S : List UInt8} {i : Nat}
    {pre : List UInt8} {mid : ByteString}
    (hSdef : S = B.drop i ++ 0x22 :: T.toList)
    (hSpre : S = pre ++ mid.toList)
    (hmid : mid = ByteString.literal (S.drop pre.length))
    (hTlt : (T.toList).length < (mid.toList).length) :
    pre.length ≤ B.length - i ∧
      S.drop pre.length = B.drop (i + pre.length) ++ 0x22 :: T.toList ∧
      (B.drop i).take pre.length = pre := by
  have hSlen : S.length = (B.length - i) + 1 + (T.toList).length := by
    rw [hSdef, List.length_append, List.length_cons, List.length_drop]
    omega
  have hmidlen : (mid.toList).length = S.length - pre.length := by
    have h := congrArg List.length hSpre
    rw [List.length_append] at h
    omega
  have hpre_le : pre.length ≤ B.length - i := by omega
  have hSdrop : S.drop pre.length = B.drop (i + pre.length) ++ 0x22 :: T.toList := by
    rw [hSdef, List.drop_append_of_le_length (by rw [List.length_drop]; exact hpre_le),
      List.drop_drop]
  have htake : (B.drop i).take pre.length = pre := by
    have hBd : B.drop i = S.take (B.length - i) := by
      have h1 : S.take (B.length - i) = B.drop i := by
        rw [hSdef, ← List.length_drop (l := B) (i := i), List.take_left]
      exact h1.symm
    rw [hBd, List.take_take, Nat.min_eq_left hpre_le, hSpre, List.take_left]
  exact ⟨hpre_le, hSdrop, htake⟩

/-! ### Surrogate tails -/

theorem body_surrogateTail_none_of_scalar {bs : List UInt8} {q c : Nat}
    (hs : IsScalar c) : surrogateTail bs q c = none := by
  unfold surrogateTail
  split
  · rename_i hc
    exact absurd ⟨hc.1, by omega⟩ hs.2
  · rfl

theorem body_surrogateTail_some_pair {bs : List UInt8} {q cp lo cp' : Nat}
    (hg1 : 0xD800 ≤ cp) (hg2 : cp ≤ 0xDBFF) (hg3 : q + 12 ≤ bs.length)
    (hg4 : bs[q + 6]? = some 0x5C) (hg5 : bs[q + 7]? = some 0x75)
    (hlo : hex4 bs (q + 8) = some lo) (hl1 : 0xDC00 ≤ lo) (hl2 : lo ≤ 0xDFFF)
    (hcp : cp' = 0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) :
    surrogateTail bs q cp = some (cp', 12) := by
  unfold surrogateTail
  rw [if_pos ⟨hg1, hg2, hg3, hg4, hg5⟩, hlo]
  dsimp only
  rw [if_pos ⟨hl1, hl2⟩, hcp]


/-! ### The prefix of an unescaped character

For the unescaped constructor the source is a UTF-8 encoding of `c` with
`0x20 ≤ c` and `c` neither the quote nor the backslash; every byte of the
encoding is then neither a control byte nor a backslash, so the validator's lane
predicate is false throughout. -/

theorem body_utf8_data {L : ByteString} {c : Nat} {mid : ByteString}
    {pre : List UInt8}
    (hutf : Utf8Char L c mid)
    (hpreb : L.toList = pre ++ mid.toList)
    (hctrl : 0x20 ≤ c) (hb : c ≠ 0x5C) :
    ∃ preU : List UInt8, pre = preU ∧ 1 ≤ preU.length ∧
      (∀ j, j < preU.length →
        IsControlB (atB preU j) = false ∧ IsBackslashB (atB preU j) = false) := by
  cases hutf with
  | one hlt =>
      rename_i x
      have hpreb' : x :: mid.toList = pre ++ mid.toList := by simpa using hpreb
      have hpre : pre = [x] := by
        apply (List.append_cancel_right_eq pre mid.toList [x]).mp
        rw [← hpreb']; rfl
      have hge : (0x20 : UInt8) ≤ x := by
        rw [UInt8.le_iff_toNat_le]; simpa using hctrl
      have hxne : x ≠ 0x5C := by
        intro hx; apply hb; rw [hx]; decide
      refine ⟨[x], hpre, by simp, ?_⟩
      intro j hj
      have hj1 : j < 1 := by simpa using hj
      rcases (show j = 0 from by omega) with rfl
      simpa [atB] using
        (show IsControlB (atB [x] 0) = false ∧ IsBackslashB (atB [x] 0) = false from
          ⟨body_isControlB_false_of_ge20 hge, isBackslashB_false_of_ne hxne⟩)
  | two h0 h0' h1 h1' =>
      rename_i x0 x1
      have hpreb' : x0 :: x1 :: mid.toList = pre ++ mid.toList := by simpa using hpreb
      have hpre : pre = [x0, x1] := by
        apply (List.append_cancel_right_eq pre mid.toList [x0, x1]).mp
        rw [← hpreb']; rfl
      refine ⟨[x0, x1], hpre, by simp, ?_⟩
      intro j hj
      have hj2 : j < 2 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl
      · simpa [atB] using
          body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h0)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h1
  | three₀ h1 h1' h2 h2' =>
      rename_i x1 x2
      have hpreb' : 0xE0 :: x1 :: x2 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [0xE0, x1, x2] := by
        apply (List.append_cancel_right_eq pre mid.toList [0xE0, x1, x2]).mp
        rw [← hpreb']; rfl
      refine ⟨[0xE0, x1, x2], hpre, by simp, ?_⟩
      intro j hj
      have hj3 : j < 3 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xE0)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h1)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i x0 x1 x2
      have hpreb' : x0 :: x1 :: x2 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [x0, x1, x2] := by
        apply (List.append_cancel_right_eq pre mid.toList [x0, x1, x2]).mp
        rw [← hpreb']; rfl
      refine ⟨[x0, x1, x2], hpre, by simp, ?_⟩
      intro j hj
      have hj3 : j < 3 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h0)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h1
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
  | three₂ h1 h1' h2 h2' =>
      rename_i x1 x2
      have hpreb' : 0xED :: x1 :: x2 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [0xED, x1, x2] := by
        apply (List.append_cancel_right_eq pre mid.toList [0xED, x1, x2]).mp
        rw [← hpreb']; rfl
      refine ⟨[0xED, x1, x2], hpre, by simp, ?_⟩
      intro j hj
      have hj3 : j < 3 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xED)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h1)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i x0 x1 x2
      have hpreb' : x0 :: x1 :: x2 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [x0, x1, x2] := by
        apply (List.append_cancel_right_eq pre mid.toList [x0, x1, x2]).mp
        rw [← hpreb']; rfl
      refine ⟨[x0, x1, x2], hpre, by simp, ?_⟩
      intro j hj
      have hj3 : j < 3 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by omega) with rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h0)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h1
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i x1 x2 x3
      have hpreb' : 0xF0 :: x1 :: x2 :: x3 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [0xF0, x1, x2, x3] := by
        apply (List.append_cancel_right_eq pre mid.toList [0xF0, x1, x2, x3]).mp
        rw [← hpreb']; rfl
      refine ⟨[0xF0, x1, x2, x3], hpre, by simp, ?_⟩
      intro j hj
      have hj4 : j < 4 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
        with rfl | rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xF0)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h1)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h3
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i x0 x1 x2 x3
      have hpreb' : x0 :: x1 :: x2 :: x3 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [x0, x1, x2, x3] := by
        apply (List.append_cancel_right_eq pre mid.toList [x0, x1, x2, x3]).mp
        rw [← hpreb']; rfl
      refine ⟨[x0, x1, x2, x3], hpre, by simp, ?_⟩
      intro j hj
      have hj4 : j < 4 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
        with rfl | rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (uint8_le_trans (by decide) h0)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h1
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h3
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i x1 x2 x3
      have hpreb' : 0xF4 :: x1 :: x2 :: x3 :: mid.toList = pre ++ mid.toList := by
        simpa using hpreb
      have hpre : pre = [0xF4, x1, x2, x3] := by
        apply (List.append_cancel_right_eq pre mid.toList [0xF4, x1, x2, x3]).mp
        rw [← hpreb']; rfl
      refine ⟨[0xF4, x1, x2, x3], hpre, by simp, ?_⟩
      intro j hj
      have hj4 : j < 4 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega)
        with rfl | rfl | rfl | rfl
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 (by decide : (0x80 : UInt8) ≤ 0xF4)
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h1
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h2
      · simpa [atB] using body_ctrl_bsl_false_of_ge80 h3

/-! ### The induction -/

theorem body_scan_ok_imp_validate_aux (B : List UInt8) (T : ByteString) :
    ∀ n (i : Nat), B.length - i ≤ n →
      classCarryAt B bodySt0 i = bodySt0 →
      ∀ (cs : List Nat),
        StrChars .strict (ByteString.literal (B.drop i ++ 0x22 :: T.toList)) cs T →
        validatePositions B (escAt B bodySt0 i) = .ok := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i hni hcarry cs hstr
    by_cases hi : i < B.length
    · -- the scan is still inside `B`
      generalize hSdef : B.drop i ++ 0x22 :: T.toList = S at hstr
      generalize hL : ByteString.literal S = L at hstr
      cases hstr with
      | nil =>
          exfalso
          have hLeq : S = 0x22 :: T.toList := by
            have := congrArg (fun (x : ByteString) => x.toList) hL
            simpa using this
          have hsrc : S.length = (B.length - i) + 1 + (T.toList).length := by
            rw [← hSdef, List.length_append, List.length_cons, List.length_drop]
            omega
          have hlen : S.length = (0x22 :: T.toList).length := congrArg List.length hLeq
          have hl : (0x22 :: T.toList).length = 1 + (T.toList).length := by
            rw [List.length_cons]; omega
          omega
      | cons hch hr =>
          obtain ⟨pre, hpreb, hprelen1, hpreq, hprecarry⟩ := strChar_trace hch
          cases hch with
          | unescaped hutf hctrl hq hb hm =>
              rename_i c mid cs0
              obtain ⟨preU, hpre_eq, hpreUlen, hcfU⟩ :=
                body_utf8_data hutf hpreb hctrl hb
              have hSpre : S = pre ++ mid.toList := by
                have h1 := congrArg (fun (x : ByteString) => x.toList) hL
                rw [ByteString.toList_literal] at h1
                rw [h1, hpreb]
              have hcf : ∀ j, j < pre.length →
                  IsControlB (atB pre j) = false ∧ IsBackslashB (atB pre j) = false := by
                intro j hj
                rw [hpre_eq] at hj ⊢
                exact hcfU j hj
              have hmid : mid = ByteString.literal (S.drop pre.length) := by
                apply ByteString.eq_of_toList_eq
                rw [ByteString.toList_literal, hSpre, List.drop_left]
              have hTlt : (T.toList).length < (mid.toList).length := by
                have h := strChars_suffix_lt hr
                simpa [ByteString.length, ByteString.toList_length] using h
              obtain ⟨hpre_le, hSdrop_eq, htake⟩ :=
                body_common hSdef.symm hSpre hmid hTlt
              have hcarry_pre : classCarryAt pre bodySt0 pre.length = bodySt0 := hprecarry
              have hcarry' : classCarryAt B bodySt0 (i + pre.length) = bodySt0 := by
                rw [classCarryAt_drop, hcarry]
                have htake' : classCarryAt (B.drop i) bodySt0 pre.length =
                    classCarryAt pre bodySt0 pre.length := by
                  unfold classCarryAt
                  rw [htake, List.take_length]
                rw [htake']
                exact hcarry_pre
              have hrec : validatePositions B (escAt B bodySt0 (i + pre.length)) = .ok :=
                ih (B.length - (i + pre.length)) (by omega) (i + pre.length)
                  (Nat.le_refl _) hcarry' cs0 (by
                    rw [← hSdrop_eq, ← hmid]; exact hr)
              have hat : ∀ j, j < pre.length → atB B (i + j) = atB pre j := by
                intro j hj
                rw [← atB_drop_add]
                have hBd : B.drop i = S.take (B.length - i) := by
                  have h1 : S.take (B.length - i) = B.drop i := by
                    rw [← hSdef, ← List.length_drop (l := B) (i := i), List.take_left]
                  exact h1.symm
                rw [hBd, body_atB_take_lt (by omega : j < B.length - i)]
                rw [hSpre, body_atB_append_left hj]
              have hBbyte : ∀ j, j < pre.length → B[i + j]? = some (atB pre j) := by
                intro j hj
                have hk : i + j < B.length := by omega
                rw [List.getElem?_eq_getElem hk, ← atB_eq_getElem hk, hat j hj]
              have hnone : ∀ k, i ≤ k → k < i + pre.length →
                  laneAt B bodySt0 k = false := by
                intro k hik hklt
                have hj : k - i < pre.length := by omega
                have hkeq : k = i + (k - i) := by omega
                have hbyte : B[k]? = some (atB pre (k - i)) := by
                  have h := hBbyte (k - i) hj
                  rw [← hkeq] at h
                  exact h
                unfold laneAt
                rw [hbyte]
                exact body_lane_false_of_ctrl_bsl (hcf (k - i) hj).1 (hcf (k - i) hj).2
              have hcongr : escAt B bodySt0 i = escAt B bodySt0 (i + pre.length) :=
                escAt_congr (by omega) hnone
              rw [hcongr]
              exact hrec
          | short hv =>
              rename_i c mid cs0 e
              have hSto : S = 0x5C :: e :: mid.toList := by
                have := congrArg (fun (x : ByteString) => x.toList) hL
                simpa using this
              have hpreb' : 0x5C :: e :: mid.toList = pre ++ mid.toList := by
                simpa using hpreb
              have hSpre : S = pre ++ mid.toList := hSto.trans hpreb'
              have hpre_eq : pre = [0x5C, e] := by
                apply (List.append_cancel_right_eq pre mid.toList [0x5C, e]).mp
                rw [← hpreb']
                rfl
              have hprelen : pre.length = 2 := by rw [hpre_eq]; rfl
              have hmid : mid = ByteString.literal (S.drop pre.length) := by
                apply ByteString.eq_of_toList_eq
                rw [ByteString.toList_literal, hSpre, List.drop_left]
              have hTlt : (T.toList).length < (mid.toList).length := by
                have h := strChars_suffix_lt hr
                simpa [ByteString.length, ByteString.toList_length] using h
              obtain ⟨hpre_le, hSdrop_eq, htake⟩ :=
                body_common hSdef.symm hSpre hmid hTlt
              have hcarry_pre : classCarryAt pre bodySt0 pre.length = bodySt0 := hprecarry
              have hcarry' : classCarryAt B bodySt0 (i + pre.length) = bodySt0 := by
                rw [classCarryAt_drop, hcarry]
                have htake' : classCarryAt (B.drop i) bodySt0 pre.length =
                    classCarryAt pre bodySt0 pre.length := by
                  unfold classCarryAt
                  rw [htake, List.take_length]
                rw [htake']
                exact hcarry_pre
              have hrec : validatePositions B (escAt B bodySt0 (i + pre.length)) = .ok :=
                ih (B.length - (i + pre.length)) (by omega) (i + pre.length)
                  (Nat.le_refl _) hcarry' cs0 (by
                    rw [← hSdrop_eq, ← hmid]; exact hr)
              have hidx : i + pre.length = i + 2 := by omega
              have hrec2 : validatePositions B (escAt B bodySt0 (i + 2)) = .ok := by
                rw [← hidx]; exact hrec
              have hat : ∀ j, j < pre.length → atB B (i + j) = atB pre j := by
                intro j hj
                rw [← atB_drop_add]
                have hBd : B.drop i = S.take (B.length - i) := by
                  have h1 : S.take (B.length - i) = B.drop i := by
                    rw [← hSdef, ← List.length_drop (l := B) (i := i), List.take_left]
                  exact h1.symm
                rw [hBd, body_atB_take_lt (by omega : j < B.length - i)]
                rw [hSpre, body_atB_append_left hj]
              have hBbyte : ∀ j, j < pre.length → B[i + j]? = some (atB pre j) := by
                intro j hj
                have hk : i + j < B.length := by omega
                rw [List.getElem?_eq_getElem hk, ← atB_eq_getElem hk, hat j hj]
              have hB0 : B[i]? = some 0x5C := by
                have h := hBbyte 0 (by omega)
                rw [show i + 0 = i from rfl, hpre_eq] at h
                simpa [atB] using h
              have hB1 : B[i + 1]? = some e := by
                have h := hBbyte 1 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hse : ∃ b : UInt8, simpleEscape e = some b := by
                have hne : simpleEscape e ≠ none := by
                  intro hnone
                  have hc0 := escVal_none_of_simpleEscape hnone
                  rw [hv] at hc0
                  simp at hc0
                cases hse' : simpleEscape e with
                | none => exact absurd hse' hne
                | some b => exact ⟨b, rfl⟩
              obtain ⟨b, hbse⟩ := hse
              have hbc : b.toNat = c := by
                have h1 := escVal_of_simpleEscape hbse
                rw [hv] at h1
                injection h1 with h
                exact h.symm
              have hescp : escapeAtCp B i = some (c, 2) := by
                unfold escapeAtCp
                simp only [hB1, hbse, hbc]
              have hctl : IsControlB (0x5C : UInt8) = false := by decide
              have hca : CharAllowed c := escVal_charAllowed hv
              have hsur : IsSurrogateCp c = false := isSurrogateCp_false_of_scalar hca.1
              have hnc : IsNoncharacter c = false := hca.2
              have hesc : escAt B bodySt0 i = i :: escAt B bodySt0 (i + 2) := by
                rw [← hidx]
                refine escAt_cons (by omega) (by omega) ?_ ?_
                · unfold laneAt
                  rw [hB0, hcarry]
                  decide
                · intro k hik hklt hkne
                  have hk : k = i + 1 := by omega
                  subst hk
                  have hodd : (classCarryAt B bodySt0 i).oddRun = false := by rw [hcarry]
                  exact no_lane_simple hB0 hodd hB1 hbse
              have hstep : validatePositions B (i :: escAt B bodySt0 (i + 2)) =
                  validatePositions B (escAt B bodySt0 (i + 2)) := by
                simp only [validatePositions]
                rw [if_neg (by omega), hB0]
                simp [hctl, hescp, hsur, hnc]
              rw [hesc, hstep]
              exact hrec2
          | escU hx hs hm =>
              rename_i c mid cs0 h0 h1 h2 h3
              have hcon : S = [0x5C, 0x75, h0, h1, h2, h3] ++ mid.toList := by
                have h1' := congrArg (fun (x : ByteString) => x.toList) hL
                rw [ByteString.toList_literal] at h1'
                simpa using h1'
              have hpreb' : [0x5C, 0x75, h0, h1, h2, h3] ++ mid.toList =
                  pre ++ mid.toList := by
                simpa using hpreb
              have hSpre : S = pre ++ mid.toList := by
                rw [hcon, hpreb']
              have hpre_eq : pre = [0x5C, 0x75, h0, h1, h2, h3] := by
                apply (List.append_cancel_right_eq pre mid.toList
                  [0x5C, 0x75, h0, h1, h2, h3]).mp
                rw [← hpreb']
              have hprelen : pre.length = 6 := by rw [hpre_eq]; rfl
              have hmid : mid = ByteString.literal (S.drop pre.length) := by
                apply ByteString.eq_of_toList_eq
                rw [ByteString.toList_literal, hSpre, List.drop_left]
              have hTlt : (T.toList).length < (mid.toList).length := by
                have h := strChars_suffix_lt hr
                simpa [ByteString.length, ByteString.toList_length] using h
              obtain ⟨hpre_le, hSdrop_eq, htake⟩ :=
                body_common hSdef.symm hSpre hmid hTlt
              have hcarry_pre : classCarryAt pre bodySt0 pre.length = bodySt0 := hprecarry
              have hcarry' : classCarryAt B bodySt0 (i + pre.length) = bodySt0 := by
                rw [classCarryAt_drop, hcarry]
                have htake' : classCarryAt (B.drop i) bodySt0 pre.length =
                    classCarryAt pre bodySt0 pre.length := by
                  unfold classCarryAt
                  rw [htake, List.take_length]
                rw [htake']; exact hcarry_pre
              have hrec : validatePositions B (escAt B bodySt0 (i + pre.length)) = .ok :=
                ih (B.length - (i + pre.length)) (by omega) (i + pre.length)
                  (Nat.le_refl _) hcarry' cs0 (by
                    rw [← hSdrop_eq, ← hmid]; exact hr)
              have hidx : i + pre.length = i + 6 := by omega
              have hrec2 : validatePositions B (escAt B bodySt0 (i + 6)) = .ok := by
                rw [← hidx]; exact hrec
              have hat : ∀ j, j < pre.length → atB B (i + j) = atB pre j := by
                intro j hj
                rw [← atB_drop_add]
                have hBd : B.drop i = S.take (B.length - i) := by
                  have h1 : S.take (B.length - i) = B.drop i := by
                    rw [← hSdef, ← List.length_drop (l := B) (i := i), List.take_left]
                  exact h1.symm
                rw [hBd, body_atB_take_lt (by omega : j < B.length - i)]
                rw [hSpre, body_atB_append_left hj]
              have hBbyte : ∀ j, j < pre.length → B[i + j]? = some (atB pre j) := by
                intro j hj
                have hk : i + j < B.length := by omega
                rw [List.getElem?_eq_getElem hk, ← atB_eq_getElem hk, hat j hj]
              have hB0 : B[i]? = some 0x5C := by
                have h := hBbyte 0 (by omega)
                rw [show i + 0 = i from rfl, hpre_eq] at h
                simpa [atB] using h
              have hB1 : B[i + 1]? = some 0x75 := by
                have h := hBbyte 1 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB2 : B[i + 2]? = some h0 := by
                have h := hBbyte 2 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB3 : B[i + 3]? = some h1 := by
                have h := hBbyte 3 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB4 : B[i + 4]? = some h2 := by
                have h := hBbyte 4 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB5 : B[i + 5]? = some h3 := by
                have h := hBbyte 5 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hx4 : hex4 B (i + 2) = some c := by
                have h := hex4_eq_Hex4 (q := i) hB2 hB3 hB4 hB5
                rw [h]; exact hx
              have hse75 : simpleEscape (0x75 : UInt8) = none := by decide
              have htail : surrogateTail B i c = none := body_surrogateTail_none_of_scalar hs
              have hescp : escapeAtCp B i = some (c, 6) := by
                unfold escapeAtCp
                simp [hB1, hse75, hx4, htail]
              have hctl : IsControlB (0x5C : UInt8) = false := by decide
              have hca : CharAllowed c := by simpa [ModeAllows] using hm
              have hsur : IsSurrogateCp c = false := isSurrogateCp_false_of_scalar hca.1
              have hnc : IsNoncharacter c = false := hca.2
              have hesc : escAt B bodySt0 i = i :: escAt B bodySt0 (i + 6) := by
                rw [← hidx]
                refine escAt_cons (by omega) (by omega) ?_ ?_
                · unfold laneAt
                  rw [hB0, hcarry]
                  decide
                · intro k hik hklt hkne
                  exact no_lane_six hB1 hx4 k (by omega) (by omega)
              have hstep : validatePositions B (i :: escAt B bodySt0 (i + 6)) =
                  validatePositions B (escAt B bodySt0 (i + 6)) := by
                simp only [validatePositions]
                rw [if_neg (by omega), hB0]
                simp [hctl, hescp, hsur, hnc]
              rw [hesc, hstep]
              exact hrec2
          | escPair hhi hlo hh hl hc hm =>
              rename_i c mid cs0 h0 h1 h2 h3 l0 l1 l2 l3 hi lo
              have hcon : S = [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75,
                  l0, l1, l2, l3] ++ mid.toList := by
                have h1' := congrArg (fun (x : ByteString) => x.toList) hL
                rw [ByteString.toList_literal] at h1'
                simpa using h1'
              have hpreb' : [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75,
                  l0, l1, l2, l3] ++ mid.toList = pre ++ mid.toList := by
                simpa using hpreb
              have hSpre : S = pre ++ mid.toList := by rw [hcon, hpreb']
              have hpre_eq : pre = [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75,
                  l0, l1, l2, l3] := by
                apply (List.append_cancel_right_eq pre mid.toList
                  [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75, l0, l1, l2, l3]).mp
                rw [← hpreb']
              have hprelen : pre.length = 12 := by rw [hpre_eq]; rfl
              have hmid : mid = ByteString.literal (S.drop pre.length) := by
                apply ByteString.eq_of_toList_eq
                rw [ByteString.toList_literal, hSpre, List.drop_left]
              have hTlt : (T.toList).length < (mid.toList).length := by
                have h := strChars_suffix_lt hr
                simpa [ByteString.length, ByteString.toList_length] using h
              obtain ⟨hpre_le, hSdrop_eq, htake⟩ :=
                body_common hSdef.symm hSpre hmid hTlt
              have hcarry_pre : classCarryAt pre bodySt0 pre.length = bodySt0 := hprecarry
              have hcarry' : classCarryAt B bodySt0 (i + pre.length) = bodySt0 := by
                rw [classCarryAt_drop, hcarry]
                have htake' : classCarryAt (B.drop i) bodySt0 pre.length =
                    classCarryAt pre bodySt0 pre.length := by
                  unfold classCarryAt
                  rw [htake, List.take_length]
                rw [htake']; exact hcarry_pre
              have hrec : validatePositions B (escAt B bodySt0 (i + pre.length)) = .ok :=
                ih (B.length - (i + pre.length)) (by omega) (i + pre.length)
                  (Nat.le_refl _) hcarry' cs0 (by
                    rw [← hSdrop_eq, ← hmid]; exact hr)
              have hidx : i + pre.length = i + 12 := by omega
              have hrec2 : validatePositions B (escAt B bodySt0 (i + 12)) = .ok := by
                rw [← hidx]; exact hrec
              have hat : ∀ j, j < pre.length → atB B (i + j) = atB pre j := by
                intro j hj
                rw [← atB_drop_add]
                have hBd : B.drop i = S.take (B.length - i) := by
                  have h1 : S.take (B.length - i) = B.drop i := by
                    rw [← hSdef, ← List.length_drop (l := B) (i := i), List.take_left]
                  exact h1.symm
                rw [hBd, body_atB_take_lt (by omega : j < B.length - i)]
                rw [hSpre, body_atB_append_left hj]
              have hBbyte : ∀ j, j < pre.length → B[i + j]? = some (atB pre j) := by
                intro j hj
                have hk : i + j < B.length := by omega
                rw [List.getElem?_eq_getElem hk, ← atB_eq_getElem hk, hat j hj]
              have hB0 : B[i]? = some 0x5C := by
                have h := hBbyte 0 (by omega)
                rw [show i + 0 = i from rfl, hpre_eq] at h
                simpa [atB] using h
              have hB1 : B[i + 1]? = some 0x75 := by
                have h := hBbyte 1 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB2 : B[i + 2]? = some h0 := by
                have h := hBbyte 2 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB3 : B[i + 3]? = some h1 := by
                have h := hBbyte 3 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB4 : B[i + 4]? = some h2 := by
                have h := hBbyte 4 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB5 : B[i + 5]? = some h3 := by
                have h := hBbyte 5 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB6 : B[i + 6]? = some 0x5C := by
                have h := hBbyte 6 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB7 : B[i + 7]? = some 0x75 := by
                have h := hBbyte 7 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB8 : B[i + 8]? = some l0 := by
                have h := hBbyte 8 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB9 : B[i + 9]? = some l1 := by
                have h := hBbyte 9 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB10 : B[i + 10]? = some l2 := by
                have h := hBbyte 10 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hB11 : B[i + 11]? = some l3 := by
                have h := hBbyte 11 (by omega)
                rw [hpre_eq] at h
                simpa [atB] using h
              have hx4 : hex4 B (i + 2) = some hi := by
                have h := hex4_eq_Hex4 (q := i) hB2 hB3 hB4 hB5
                rw [h]; exact hhi
              have hl4 : hex4 B (i + 8) = some lo := by
                have h := hex4_eq_Hex4 (q := i + 6) hB8 hB9 hB10 hB11
                rw [show (i + 6) + 2 = i + 8 from by omega] at h
                rw [h]; exact hlo
              have htail : surrogateTail B i hi = some (c, 12) :=
                body_surrogateTail_some_pair hh.1 hh.2 (by omega) hB6 hB7 hl4
                  hl.1 hl.2 hc
              have hse75 : simpleEscape (0x75 : UInt8) = none := by decide
              have hescp : escapeAtCp B i = some (c, 12) := by
                unfold escapeAtCp
                simp [hB1, hse75, hx4, htail]
              have hctl : IsControlB (0x5C : UInt8) = false := by decide
              have hca : CharAllowed c := by simpa [ModeAllows] using hm
              have hsur : IsSurrogateCp c = false := isSurrogateCp_false_of_scalar hca.1
              have hnc : IsNoncharacter c = false := hca.2
              have hins : (classCarryAt B bodySt0 i).inside = true := by rw [hcarry]
              have hesc1 : escAt B bodySt0 i = i :: escAt B bodySt0 (i + 6) := by
                refine escAt_cons (by omega) (by omega) ?_ ?_
                · unfold laneAt
                  rw [hB0, hcarry]
                  decide
                · intro k hik hklt hkne
                  exact no_lane_six hB1 hx4 k (by omega) (by omega)
              have hesc2 : escAt B bodySt0 (i + 6) = (i + 6) :: escAt B bodySt0 (i + 12) := by
                refine escAt_cons (by omega) (by omega) ?_ ?_
                · exact lane_pair_sixth hB0 hins hB1 hx4 hB6
                · intro k hik hklt hkne
                  exact no_lane_twelve hB1 hx4 htail k (by omega) (by omega) hkne
              have hesc : escAt B bodySt0 i = i :: (i + 6) :: escAt B bodySt0 (i + 12) := by
                rw [hesc1, hesc2]
              have hstep : validatePositions B (i :: (i + 6) :: escAt B bodySt0 (i + 12)) =
                  validatePositions B (escAt B bodySt0 (i + 12)) := by
                simp only [validatePositions]
                rw [if_neg (by omega), hB0]
                simp [hctl, hescp, hsur, hnc]
              rw [hesc, hstep]
              exact hrec2
          | escLone hm _ _ => cases hm
    · -- already at the end of `B`: no positions remain
      have hnil : escAt B bodySt0 i = [] := body_escAt_nil_of_ge (by omega)
      rw [hnil]
      simp [validatePositions]

/-- **The backward half of the string scan bridge.** -/
theorem scan_ok_imp_validate
    (B : List UInt8) (T : ByteString) (cs : List Nat)
    (hstr : StrChars .strict (ByteString.literal (B ++ 0x22 :: T.toList)) cs T) :
    validatePositions B (bodyPositions B) = .ok := by
  have h := body_scan_ok_imp_validate_aux B T B.length 0 (by omega) rfl cs (by
    simpa using hstr)
  simpa [bodyPositions, escapePositionsFrom_eq_escAt, bodySt0] using h


/-!
The unamended statement (no `hnoq`) is false.  Counterexample, retained here as a
record and not as a delivered theorem: at `B = [0x22]`, `T = empty`,
`Utf8Chars (literal [0x22,0x22])` holds, `bodyPositions [0x22] = []`, so
`validatePositions [0x22] (bodyPositions [0x22]) = .ok`, and `hnonchar` holds for
the reading `[0x22]`; but no `StrChars .strict (literal [0x22,0x22]) cs empty`
exists, because `scanCharsFrom_quote` leaves `[0x22]` as the remainder.
The amended statement below adds `hnoq` (no unescaped quote inside `B`).
-/

/-! ### Dropping an ASCII prefix of a valid literal -/

/-- Dropping an ASCII prefix of a valid literal leaves a valid literal. -/
theorem utf8Chars_drop_ascii_prefix (pre rest : List UInt8)
    (hpre : ∀ b ∈ pre, b < 0x80)
    (hutf : Utf8Chars (ByteString.literal (pre ++ rest))) :
    Utf8Chars (ByteString.literal rest) := by
  induction pre with
  | nil => simpa using hutf
  | cons a pre ih =>
      have ha : a < 0x80 := hpre a (by simp)
      have htail : ∀ b ∈ pre, b < 0x80 := fun b hb => hpre b (by simp [hb])
      have hlit : ByteString.literal ((a :: pre) ++ rest) =
          a +: ByteString.literal (pre ++ rest) := by
        rw [literal_append (a :: pre) rest, ByteString.literal_cons,
          ByteString.cons_append, ← literal_append pre rest]
      rw [hlit] at hutf
      have hbyte : (a +: ByteString.literal (pre ++ rest))[0]? = some a := by
        rw [← ByteString.toList_getElem?_eq_getElem?, ByteString.toList_cons]
        rfl
      obtain ⟨-, hsuf⟩ := utf8Chars_split_ascii hutf 0 a hbyte ha
      have hdrop : (a +: ByteString.literal (pre ++ rest)).drop 1 =
          ByteString.literal (pre ++ rest) := by
        apply ByteString.eq_of_toList_eq
        rw [ByteString.toList_drop, ByteString.toList_cons]
        simp
      rw [hdrop] at hsuf
      exact ih htail hsuf

/-! ### The in-string state stays true when no byte is an unescaped quote -/

theorem inside_const_of_noq {B : List UInt8} {st : ClassState}
    (hnoq : ∀ j, j < B.length →
      isUnescapedQuote (classCarryAt B st j) (atB B j) = false) :
    ∀ j, j ≤ B.length → (classCarryAt B st j).inside = st.inside := by
  intro j
  induction j with
  | zero => intro _; simp [classCarryAt]
  | succ j ih =>
      intro hj
      have hjlt : j < B.length := by omega
      have hb : B[j]? = some (atB B j) := by
        rw [atB_eq_getElem hjlt, List.getElem?_eq_getElem hjlt]
      rw [classCarryAt_succ, hb]
      simp only [classStep, inStringAfter, hnoq j hjlt, Bool.xor_false]
      exact ih (by omega)

/-- A byte whose run parity is odd at its own index is preceded by a run-start
lane: the previous byte is the backslash that opened the run. -/
theorem laneAt_prev_of_oddRun {B : List UInt8} {st : ClassState} {j : Nat}
    (hj : 0 < j) (hjle : j ≤ B.length)
    (hodd : (classCarryAt B st j).oddRun = true)
    (hins : (classCarryAt B st (j - 1)).inside = true) :
    laneAt B st (j - 1) = true := by
  have hprev : j - 1 < B.length := by omega
  have hb : B[j - 1]? = some (atB B (j - 1)) := by
    rw [atB_eq_getElem hprev, List.getElem?_eq_getElem hprev]
  have hstep : classCarryAt B st j =
      classStep (classCarryAt B st (j - 1)) (atB B (j - 1)) := by
    have := classCarryAt_succ (bs := B) (st := st) (k := j - 1)
    rw [hb, show j - 1 + 1 = j from by omega] at this
    exact this
  have hbs : IsBackslashB (atB B (j - 1)) = true := by
    by_cases hbl : IsBackslashB (atB B (j - 1)) = true
    · exact hbl
    · have hfalse : IsBackslashB (atB B (j - 1)) = false := by
        cases hv : IsBackslashB (atB B (j - 1)) <;> simp_all
      rw [hstep, classStep, hfalse] at hodd
      simp at hodd
  have hoddprev : (classCarryAt B st (j - 1)).oddRun = false := by
    by_cases ho : (classCarryAt B st (j - 1)).oddRun = true
    · rw [hstep, classStep, hbs] at hodd
      simp [ho] at hodd
    · cases hv : (classCarryAt B st (j - 1)).oddRun <;> simp_all
  unfold laneAt
  rw [hb]
  have hb5c : atB B (j - 1) = 0x5C := by simpa [IsBackslashB] using hbs
  unfold IsEscapeLane inStringAfter isUnescapedQuote
  rw [hb5c, hins, hoddprev]
  decide

/-- A step at the in-string, even-run carry leaves it there when the byte is
neither a quote nor a backslash. -/
theorem classStep_st0_of_not {b : UInt8}
    (hq : IsQuoteB b = false) (hbs : IsBackslashB b = false) :
    classStep (⟨true, false⟩ : ClassState) b = ⟨true, false⟩ := by
  unfold classStep inStringAfter isUnescapedQuote
  simp [hq, hbs]

/-- A byte of a gap bounded by positions is a raw allowed character's source
byte: not a control, not a quote, not a backslash. -/
theorem raw_safe_of_no_lane {B : List UInt8} {i stop : Nat}
    (hnoq : ∀ j, j < B.length →
      isUnescapedQuote (classCarryAt B ⟨true, false⟩ j) (atB B j) = false)
    (hins : (classCarryAt B ⟨true, false⟩ i).inside = true)
    (hodd : (classCarryAt B ⟨true, false⟩ i).oddRun = false)
    (hnl : ∀ j, i ≤ j → j < stop → laneAt B ⟨true, false⟩ j = false)
    (hstop : stop ≤ B.length) :
    ∀ j, i ≤ j → j < stop →
      0x20 ≤ (atB B j).toNat ∧ atB B j ≠ 0x22 ∧ atB B j ≠ 0x5C := by
  have hcarry : ∀ d, ∀ j, j - i = d → i ≤ j → j ≤ stop →
      classCarryAt B ⟨true, false⟩ j = ⟨true, false⟩ := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro j hd hij hjs
      by_cases hji : j = i
      · rw [hji]
        cases hc : classCarryAt B ⟨true, false⟩ i with
        | mk ins odd =>
          rw [hc] at hins hodd
          change ins = true at hins
          change odd = false at hodd
          rw [hins, hodd]
      · have hjpos : i < j := by omega
        have hprev := ih (d - 1) (by omega) (j - 1) (by omega) (by omega) (by omega)
        have hprevlt : j - 1 < B.length := by omega
        have hbprev : B[j - 1]? = some (atB B (j - 1)) := by
          rw [atB_eq_getElem hprevlt, List.getElem?_eq_getElem hprevlt]
        have hins_prev : (classCarryAt B ⟨true, false⟩ (j - 1)).inside = true := by
          rw [hprev]
        have hodd_prev : (classCarryAt B ⟨true, false⟩ (j - 1)).oddRun = false := by
          rw [hprev]
        have hnotbsl : IsBackslashB (atB B (j - 1)) = false := by
          by_cases hb : IsBackslashB (atB B (j - 1)) = true
          · exfalso
            have hb5c : atB B (j - 1) = 0x5C := by
              have := hb
              unfold IsBackslashB at this
              exact of_decide_eq_true this
            have hlane : laneAt B ⟨true, false⟩ (j - 1) = true := by
              simp only [laneAt, hbprev]
              unfold IsEscapeLane inStringAfter isUnescapedQuote
              rw [hins_prev, hodd_prev, hb5c]
              decide
            have hf := hnl (j - 1) (by omega) (by omega)
            rw [hlane] at hf
            exact Bool.noConfusion hf
          · cases hv : IsBackslashB (atB B (j - 1)) <;> simp_all
        have hnotq : IsQuoteB (atB B (j - 1)) = false := by
          have hh := hnoq (j - 1) (by omega)
          simp only [isUnescapedQuote] at hh
          rw [hodd_prev] at hh
          simpa using hh
        have hstep : classCarryAt B ⟨true, false⟩ j =
            classStep (classCarryAt B ⟨true, false⟩ (j - 1)) (atB B (j - 1)) := by
          have := classCarryAt_succ (bs := B) (st := ⟨true, false⟩) (k := j - 1)
          rw [hbprev, show j - 1 + 1 = j from by omega] at this
          exact this
        rw [hstep, hprev]
        exact classStep_st0_of_not hnotq hnotbsl
  intro j hij hjt
  have hjstop : j ≤ stop := by omega
  have hcarryj : classCarryAt B ⟨true, false⟩ j = ⟨true, false⟩ :=
    hcarry (j - i) j rfl hij hjstop
  have hinsj : (classCarryAt B ⟨true, false⟩ j).inside = true := by rw [hcarryj]
  have hoddj : (classCarryAt B ⟨true, false⟩ j).oddRun = false := by rw [hcarryj]
  have hjlt : j < B.length := by omega
  have hb : B[j]? = some (atB B j) := by
    rw [atB_eq_getElem hjlt, List.getElem?_eq_getElem hjlt]
  have hnotlane : laneAt B ⟨true, false⟩ j = false := hnl j hij hjt
  have hnoqj := hnoq j hjlt
  have hne : atB B j ≠ 0x22 := by
    intro hq
    have htrue : isUnescapedQuote (classCarryAt B ⟨true, false⟩ j) (atB B j) = true := by
      rw [hq]
      simp only [isUnescapedQuote, IsQuoteB]
      rw [hoddj]
      simp
    rw [hnoqj] at htrue
    exact Bool.noConfusion htrue
  have hbsl : atB B j ≠ 0x5C := by
    intro hb5
    have hlane : laneAt B ⟨true, false⟩ j = true := by
      simp only [laneAt, hb]
      unfold IsEscapeLane inStringAfter isUnescapedQuote
      rw [hinsj, hoddj, hb5]
      decide
    rw [hlane] at hnotlane
    exact Bool.noConfusion hnotlane
  have hctl : IsControlB (atB B j) = false := by
    by_cases hc : IsControlB (atB B j) = true
    · exfalso
      have hle : atB B j ≤ (0x1F : UInt8) := by
        have := hc
        unfold IsControlB at this
        exact of_decide_eq_true this
      have hqf : IsQuoteB (atB B j) = false := by
        apply isQuoteB_false_of_ne_quote
        intro h22
        rw [h22] at hle
        exact absurd hle (by decide)
      have hlane : laneAt B ⟨true, false⟩ j = true := by
        simp only [laneAt, hb]
        unfold IsEscapeLane inStringAfter isUnescapedQuote
        rw [hinsj, hc, hqf]
        simp
      rw [hlane] at hnotlane
      exact Bool.noConfusion hnotlane
    · cases hv : IsControlB (atB B j) <;> simp_all
  have hge : 0x20 ≤ (atB B j).toNat := by
    have hle : ¬ (atB B j ≤ (0x1F : UInt8)) := by
      intro hle
      have htrue : IsControlB (atB B j) = true := by
        unfold IsControlB
        exact decide_eq_true hle
      rw [hctl] at htrue
      exact Bool.noConfusion htrue
    have h1f : (0x1F : UInt8).toNat = 0x1F := by decide
    have h2 : ¬ (atB B j).toNat ≤ (0x1F : UInt8).toNat :=
      fun h => hle (UInt8.le_iff_toNat_le.mpr h)
    omega
  exact ⟨hge, hne, hbsl⟩

/-! ### A code point's raw-character facts from its first byte -/

theorem utf8Char_cp_facts {b b' : ByteString} {c : Nat}
    (h : Utf8Char b c b')
    (hraw : ∀ j, j < b.length → ∃ x, b[j]? = some x ∧
      0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C) :
    0x20 ≤ c ∧ c ≠ 0x22 ∧ c ≠ 0x5C := by
  cases h with
  | one hb =>
      rename_i x
      have hb0 : (x +: b')[0]? = some x := by
        rw [← ByteString.toList_getElem?_eq_getElem?, ByteString.toList_cons]
        rfl
      obtain ⟨y, hy, hge, hq, hbs⟩ :=
        hraw 0 (by rw [ByteString.length_eq_size, ByteString.size_cons]; omega)
      rw [hb0] at hy
      injection hy with hyx
      subst hyx
      exact ⟨hge, fun hc => hq (UInt8.toNat_inj.mp hc),
        fun hc => hbs (UInt8.toNat_inj.mp hc)⟩
  | two h0 h0' h1 h1' =>
      rename_i b0 b1
      have h0n : (0xC2 : Nat) ≤ b0.toNat := UInt8.le_iff_toNat_le.mp h0
      have h1n : (0x80 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have hge : 0x80 ≤ (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80) := by omega
      omega
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      have h1n : (0xA0 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have hge : 0x80 ≤ (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by omega
      omega
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      have h0n : (0xE1 : Nat) ≤ b0.toNat := UInt8.le_iff_toNat_le.mp h0
      have h1n : (0x80 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have hge : 0x80 ≤ (b0.toNat - 0xE0) * 0x1000 +
          (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by omega
      omega
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      have h1n : (0x80 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have hge : 0x80 ≤ 0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by omega
      omega
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      have h0n : (0xEE : Nat) ≤ b0.toNat := UInt8.le_iff_toNat_le.mp h0
      have h1n : (0x80 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have hge : 0x80 ≤ (b0.toNat - 0xE0) * 0x1000 +
          (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by omega
      omega
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have h1n : (0x90 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have h3n : (0x80 : Nat) ≤ b3.toNat := UInt8.le_iff_toNat_le.mp h3
      have hge : 0x80 ≤ (b1.toNat - 0x80) * 0x1000 +
          (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by omega
      omega
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i b0 b1 b2 b3
      have h0n : (0xF1 : Nat) ≤ b0.toNat := UInt8.le_iff_toNat_le.mp h0
      have h1n : (0x80 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have h3n : (0x80 : Nat) ≤ b3.toNat := UInt8.le_iff_toNat_le.mp h3
      have hge : 0x80 ≤ (b0.toNat - 0xF0) * 0x40000 +
          (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
          (b3.toNat - 0x80) := by omega
      omega
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have h1n : (0x80 : Nat) ≤ b1.toNat := UInt8.le_iff_toNat_le.mp h1
      have h2n : (0x80 : Nat) ≤ b2.toNat := UInt8.le_iff_toNat_le.mp h2
      have h3n : (0x80 : Nat) ≤ b3.toNat := UInt8.le_iff_toNat_le.mp h3
      have hge : 0x80 ≤ 0x100000 + (b1.toNat - 0x80) * 0x1000 +
          (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by omega
      omega

/-! ### Local transport and reading helpers -/

/-- A byte list is a source list followed by its own drop, when the lookups agree
with the source. -/
theorem body_drop_eq_append_of_getElem {B src : List UInt8} {q : Nat}
    (hb : ∀ j, j < src.length → B[q + j]? = some (src.getD j 0)) :
    B.drop q = src ++ B.drop (q + src.length) := by
  induction src generalizing q with
  | nil => simp
  | cons a t ih =>
      have h0 : B[q]? = some a := by simpa using hb 0 (by simp)
      have hq : q < B.length := (List.getElem?_eq_some_iff.mp h0).1
      have ht : ∀ j, j < t.length → B[(q + 1) + j]? = some (t.getD j 0) := by
        intro j hj
        have hj' := hb (j + 1) (by simp [hj])
        rwa [show q + (j + 1) = (q + 1) + j from by omega] at hj'
      rw [List.drop_eq_getElem_cons hq, (List.getElem?_eq_some_iff.mp h0).2, ih ht,
        List.length_cons, List.cons_append]
      rw [show q + (t.length + 1) = (q + 1) + t.length from by omega]

/-- An all-ASCII byte list reads as its code points. -/
theorem body_escapeCodePoints_ascii (l : List UInt8) (h : ∀ b ∈ l, b < 0x80) :
    escapeCodePoints l = some (l.map UInt8.toNat) := by
  induction l with
  | nil => simp [escapeCodePoints, escapeCodePointsGo]
  | cons b t ih =>
      have hb : b < 0x80 := h b (by simp)
      have ht : ∀ y ∈ t, y < 0x80 := fun y hy => h y (by simp [hy])
      rw [escapeCodePoints_eq_map_of_decodeHead (decodeHead_ascii hb), ih ht]
      simp

/-- A byte list whose lookups are all ASCII reads as its code points. -/
theorem body_escapeCodePoints_ascii_idx (l : List UInt8)
    (h : ∀ j, j < l.length → ∃ b, l[j]? = some b ∧ b < 0x80) :
    escapeCodePoints l = some (l.map UInt8.toNat) := by
  apply body_escapeCodePoints_ascii
  intro b hb
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨x, hx, hlt⟩ := h j hj
  have hjb : l[j]? = some b := by
    rw [List.getElem?_eq_getElem hj, hje]
  rw [hjb] at hx
  injection hx with hxb
  subst hxb
  exact hlt

/-- A reading with a successful prefix splits, and the prefix's reading is a
prefix of the whole. -/
theorem body_escapeCodePoints_append_cancel_left {a b : List UInt8} {ca c : List Nat}
    (ha : escapeCodePoints a = some ca)
    (hc : escapeCodePoints (a ++ b) = some c) :
    ∃ cb, escapeCodePoints b = some cb ∧ c = ca ++ cb := by
  have happ := escapeCodePointsGo_append_aux (a.length + 1) a [] ca ha b
  have hmono := escapeCodePointsGo_mono_ge (bs := a ++ b) (acc := [])
    (k := (a ++ b).length + 1) (by omega) 1
  have hgo : escapeCodePointsGo (b.length + 1) b ca.reverse = some c := by
    rw [← happ]
    rw [show a.length + 1 + b.length + 1 = (a ++ b).length + 1 + 1 by
      simp only [List.length_append] at *; omega]
    rw [hmono]
    simpa [escapeCodePoints] using hc
  rw [escapeCodePointsGo_seed] at hgo
  have hseed : escapeCodePointsGo (b.length + 1) b [] = escapeCodePoints b := rfl
  rw [hseed] at hgo
  simp only [List.reverse_reverse] at hgo
  cases hb : escapeCodePoints b with
  | none => rw [hb] at hgo; simp at hgo
  | some cb =>
      rw [hb] at hgo
      simp only [Option.map_some, Option.some.injEq] at hgo
      exact ⟨cb, rfl, hgo.symm⟩

/-- A character survives having a tail appended to its byte string. -/
theorem body_utf8Char_append {b : ByteString} {c : Nat} {rest : ByteString}
    (h : Utf8Char b c rest) (x : ByteString) :
    Utf8Char (b ++ x) c (rest ++ x) := by
  obtain ⟨p, hpb, hchar, -, -⟩ := utf8Char_prefix h
  have hh := hchar (rest ++ x)
  rw [← ByteString.append_assoc, ← hpb] at hh
  exact hh

/-- The parts of a joined surrogate pair. -/
theorem body_surrogateTail_pair_facts {bs : List UInt8} {q cp cp' a : Nat}
    (h : surrogateTail bs q cp = some (cp', a)) :
    (0xD800 ≤ cp ∧ cp ≤ 0xDBFF) ∧
    (∃ lo, hex4 bs (q + 8) = some lo ∧ 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF ∧
      cp' = 0x10000 + (cp - 0xD800) * 0x400 + (lo - 0xDC00)) ∧ a = 12 := by
  unfold surrogateTail at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    split at h
    · rename_i hx
      split at h
      · rename_i hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨⟨h1, h2⟩, ⟨_, hx, hr.1, hr.2, h.1.symm⟩, h.2.symm⟩
      · simp at h
    · simp at h
  · simp at h


/-! ### A raw run of source bytes is a chain of strict characters -/

/-- A UTF-8-valid, policy-clean, quote-and-backslash-free byte run is a chain of
strict characters, whatever follows it. -/
theorem body_strChars_raw_prefix (g : List UInt8) :
    ∀ (M T : ByteString),
      (∀ j, j < g.length → ∃ x, g[j]? = some x ∧
        0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C) →
      (∃ cps, escapeCodePoints g = some cps ∧ AllClean cps) →
      Utf8Chars (ByteString.literal g) →
      (∃ cs, StrChars .strict M cs T) →
      ∃ cs, StrChars .strict (ByteString.literal g ++ M) cs T := by
  have main : ∀ n (g : List UInt8), g.length ≤ n → ∀ (M T : ByteString),
      (∀ j, j < g.length → ∃ x, g[j]? = some x ∧
        0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C) →
      (∃ cps, escapeCodePoints g = some cps ∧ AllClean cps) →
      Utf8Chars (ByteString.literal g) →
      (∃ cs, StrChars .strict M cs T) →
      ∃ cs, StrChars .strict (ByteString.literal g ++ M) cs T := by
    intro n
    induction n with
    | zero =>
        intro g hg M T hbyte hclean hutf hrest
        have hnil : g = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        have hlit : ByteString.literal ([] : List UInt8) ++ M = M := by
          apply ByteString.eq_of_toList_eq
          simp
        rw [hlit]
        exact hrest
    | succ n ih =>
        intro g hg M T hbyte hclean hutf hrest
        cases g with
        | nil =>
            have hlit : ByteString.literal ([] : List UInt8) ++ M = M := by
              apply ByteString.eq_of_toList_eq
              simp
            rw [hlit]
            exact hrest
        | cons a g' =>
            obtain ⟨cps, hread_all, hclean_all⟩ := hclean
            rcases utf8Spans_cases hutf with hemp | ⟨b', c, hchar, hsp⟩
            · exfalso
              have h : ByteString.empty = ByteString.literal (a :: g') := hemp
              have hh := congrArg (fun x : ByteString => x.toList) h
              simp at hh
            · obtain ⟨p, hpb, hchar_all, hplead, -⟩ := utf8Char_prefix hchar
              have hg_eq : (a :: g') = p.toList ++ b'.toList := by
                have hh := congrArg (fun x : ByteString => x.toList) hpb
                simpa using hh
              have hk_pos : 0 < p.toList.length := by
                rcases hplead with h1 | ⟨y, hy, -⟩
                · have hp1 : p.length = 1 := h1
                  simpa using (show 0 < p.length by omega)
                · have := (ByteString.getElem?_eq_some_iff.mp hy).1
                  simpa using this
              have hb'_toList : b'.toList = (a :: g').drop p.toList.length := by
                rw [hg_eq, List.drop_left]
              have hb'_lit : b' = ByteString.literal ((a :: g').drop p.toList.length) := by
                rw [← ByteString.literal_toList (bs := b'), hb'_toList]
              have hbyte' : ∀ j, j < ((a :: g').drop p.toList.length).length →
                  ∃ x, ((a :: g').drop p.toList.length)[j]? = some x ∧
                    0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C := by
                intro j hj
                have hk : p.toList.length + j < (a :: g').length := by
                  rw [List.length_drop] at hj; omega
                obtain ⟨x, hx, hge, hq, hbs⟩ := hbyte (p.toList.length + j) hk
                exact ⟨x, by rw [List.getElem?_drop]; simpa using hx, hge, hq, hbs⟩
              have hdec : decodeHead (a :: g') = some (c, b'.toList) := by
                have h := decodeHead_of_utf8Char hchar
                rw [ByteString.data_toList_literal] at h
                rw [← ByteString.toList_eq_data_toList (bs := b')] at h
                exact h
              have hmap := escapeCodePoints_eq_map_of_decodeHead hdec
              rw [hmap] at hread_all
              obtain ⟨rs, hrest_read, hcps_eq⟩ :
                  ∃ rs, escapeCodePoints b'.toList = some rs ∧ cps = c :: rs := by
                cases hr : escapeCodePoints b'.toList with
                | none => rw [hr] at hread_all; simp at hread_all
                | some rs =>
                    rw [hr] at hread_all
                    simp only [Option.map_some, Option.some.injEq] at hread_all
                    exact ⟨rs, rfl, hread_all.symm⟩
              have hclean' : ∃ cps, escapeCodePoints ((a :: g').drop p.toList.length) = some cps
                  ∧ AllClean cps := by
                refine ⟨rs, ?_, ?_⟩
                · rw [← hb'_toList]; exact hrest_read
                · have : AllClean (c :: rs) := by rw [← hcps_eq]; exact hclean_all
                  exact (allClean_cons.mp this).2
              have hnc : IsNoncharacter c = false := by
                have : AllClean (c :: rs) := by rw [← hcps_eq]; exact hclean_all
                exact (allClean_cons.mp this).1.2
              have hrawc : ∀ j, j < (ByteString.literal (a :: g')).length →
                  ∃ x, (ByteString.literal (a :: g'))[j]? = some x ∧
                    0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C := by
                intro j hj
                have hj' : j < (a :: g').length := by simpa using hj
                obtain ⟨x, hx, hge, hq, hbs⟩ := hbyte j hj'
                exact ⟨x, by rw [literal_getElem?_eq]; exact hx, hge, hq, hbs⟩
              obtain ⟨hcge, hcq, hcbs⟩ := utf8Char_cp_facts hchar hrawc
              have hca : CharAllowed c := ⟨utf8_scalar hchar, hnc⟩
              have hsc : StrChar .strict (ByteString.literal (a :: g') ++ M) c (b' ++ M) :=
                StrChar.unescaped (body_utf8Char_append hchar M) hcge hcq hcbs hca
              have hsuf : ∃ cs, StrChars .strict (b' ++ M) cs T := by
                obtain ⟨cs, hcs⟩ := ih ((a :: g').drop p.toList.length) (by
                  rw [List.length_drop]
                  have hg' : g'.length ≤ n := by
                    rw [List.length_cons] at hg
                    omega
                  omega) M T hbyte' hclean' (by rw [← hb'_lit]; exact hsp) hrest
                exact ⟨cs, by rwa [hb'_lit]⟩
              obtain ⟨cs, hcs⟩ := hsuf
              exact ⟨c :: cs, StrChars.cons hsc hcs⟩
  intro M T hbyte hclean hutf hrest
  exact main g.length g (Nat.le_refl _) M T hbyte hclean hutf hrest


/-! ### The escape source's extent and the character it spells -/

theorem body_escapeAt_adv_bound {B : List UInt8} {bytes : List UInt8} {adv q : Nat}
    (h : escapeAt B q = some (bytes, adv)) : q + adv ≤ B.length := by
  rcases escapeAt_cases h with h1 | h2 | h3
  · obtain ⟨c1, b, hq1, hs, hbytes, hadv⟩ := h1
    subst hadv
    have := (List.getElem?_eq_some_iff.mp hq1).1
    omega
  · obtain ⟨cp, hq1, hx, ht, hbytes, hadv⟩ := h2
    subst hadv
    have := hex4_lt hx
    omega
  · obtain ⟨cp, cp', a, hq1, hx, ht, hbytes, hadv⟩ := h3
    have ha : a = 12 := surrogateTail_snd ht
    have hb := surrogateTail_bounds ht
    omega

/-- The strict character an accepted escape spells, with a body-relative cursor. -/
theorem body_strChar_escape {B : List UInt8} {T : ByteString} {q cp adv : Nat}
    (hcp : escapeAtCp B q = some (cp, adv))
    (hsur : IsSurrogateCp cp = false)
    (hnc : IsNoncharacter cp = false)
    (hq5C : B[q]? = some 0x5C) :
    StrChar .strict (ByteString.literal (B.drop q ++ 0x22 :: T.toList)) cp
      (ByteString.literal (B.drop (q + adv) ++ 0x22 :: T.toList)) := by
  have hesc : escapeAt B q = some (utf8Encode cp, adv) := by
    have h := escapeAtCp_spec B q
    rw [hcp] at h
    simpa using h
  have hadv_le : q + adv ≤ B.length := body_escapeAt_adv_bound hesc
  unfold escapeAtCp at hcp
  cases h1 : B[q + 1]? with
  | none => simp [h1] at hcp
  | some c1 =>
    simp only [h1] at hcp
    cases h2 : simpleEscape c1 with
    | some b =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hcp
      obtain ⟨hcpEq, hadvEq⟩ := hcp
      subst hcpEq
      subst hadvEq
      have hs : EscVal c1 = some b.toNat := escVal_of_simpleEscape h2
      have hbyte_src : ∀ j, j < ([0x5C, c1] : List UInt8).length →
          B[q + j]? = some (([0x5C, c1] : List UInt8).getD j 0) := by
        intro j hj
        have hj2 : j < 2 := by simpa using hj
        rcases (show j = 0 ∨ j = 1 from by omega) with rfl | rfl <;> simp_all
      have hsrc := body_drop_eq_append_of_getElem (B := B) (q := q)
        (src := [0x5C, c1]) hbyte_src
      have hgoal : ByteString.literal (B.drop q ++ 0x22 :: T.toList) =
          0x5C +: c1 +: ByteString.literal (B.drop (q + 2) ++ 0x22 :: T.toList) := by
        rw [hsrc]
        apply ByteString.eq_of_toList_eq
        simp
      rw [hgoal]
      exact StrChar.short hs
    | none =>
      simp only [h2] at hcp
      by_cases h3 : c1 = 0x75
      · simp only [if_pos h3] at hcp
        cases h4 : hex4 B (q + 2) with
        | none => simp [h4] at hcp
        | some cp0 =>
          simp only [h4] at hcp
          cases h5 : surrogateTail B q cp0 with
          | none =>
            simp only [h5, Option.some.injEq, Prod.mk.injEq] at hcp
            obtain ⟨hcpEq, hadvEq⟩ := hcp
            subst hcpEq
            subst hadvEq
            obtain ⟨d0, d1, d2, d3, v0, v1, v2, v3, hd0, hd1, hd2, hd3, -, -, -, -⟩ :=
              hex4_bytes h4
            have hb1 : B[q + 1]? = some 0x75 := by rw [h1, h3]
            have hxH : Hex4 d0 d1 d2 d3 = some cp0 := by
              rw [hex4_eq_Hex4 hd0 hd1 hd2 hd3] at h4
              exact h4
            have hbound := hex4_le B (q + 2) h4
            have hscalar : IsScalar cp0 := by
              refine ⟨by omega, ?_⟩
              rintro ⟨a, b⟩
              have hh := (isSurrogateCp_iff cp0).mpr ⟨a, b⟩
              rw [hsur] at hh
              exact Bool.noConfusion hh
            have hca : CharAllowed cp0 := ⟨hscalar, hnc⟩
            have hbyte_src : ∀ j,
                j < ([0x5C, 0x75, d0, d1, d2, d3] : List UInt8).length →
                B[q + j]? = some (([0x5C, 0x75, d0, d1, d2, d3] : List UInt8).getD j 0) := by
              intro j hj
              have hj6 : j < 6 := by simpa using hj
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 from by omega)
                with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
            have hsrc := body_drop_eq_append_of_getElem (B := B) (q := q)
              (src := [0x5C, 0x75, d0, d1, d2, d3]) hbyte_src
            have hgoal : ByteString.literal (B.drop q ++ 0x22 :: T.toList) =
                0x5C +: 0x75 +: d0 +: d1 +: d2 +: d3 +:
                  ByteString.literal (B.drop (q + 6) ++ 0x22 :: T.toList) := by
              rw [hsrc]
              apply ByteString.eq_of_toList_eq
              simp
            rw [hgoal]
            exact StrChar.escU hxH hscalar hca
          | some pr =>
            obtain ⟨cp', a⟩ := pr
            simp only [h5, Option.some.injEq, Prod.mk.injEq] at hcp
            obtain ⟨hcpEq, hadvEq⟩ := hcp
            rw [← hcpEq, ← hadvEq]
            obtain ⟨hhar, hloex, ha⟩ := body_surrogateTail_pair_facts h5
            obtain ⟨lo, hlo_hex, hlo1, hlo2, hcpeq⟩ := hloex
            obtain ⟨d0, d1, d2, d3, v0, v1, v2, v3, hd0, hd1, hd2, hd3, -, -, -, -⟩ :=
              hex4_bytes h4
            obtain ⟨l0, l1, l2, l3, w0, w1, w2, w3, hl0, hl1, hl2, hl3, -, -, -, -⟩ :=
              hex4_bytes hlo_hex
            obtain ⟨h6, h7, -⟩ := surrogateTail_bytes h5
            have hb1 : B[q + 1]? = some 0x75 := by rw [h1, h3]
            have hhiH : Hex4 d0 d1 d2 d3 = some cp0 := by
              rw [hex4_eq_Hex4 hd0 hd1 hd2 hd3] at h4
              exact h4
            have hloH : Hex4 l0 l1 l2 l3 = some lo := by
              rw [hex4_eq_Hex4 hl0 hl1 hl2 hl3] at hlo_hex
              exact hlo_hex
            have hscalar : IsScalar cp' := by
              refine ⟨surrogateTail_le B q cp0 cp' a h5, ?_⟩
              rintro ⟨hs1, hs2⟩
              omega
            have hca : CharAllowed cp' := ⟨hscalar, by rw [hcpEq]; exact hnc⟩
            have hbyte_src : ∀ j,
                j < ([0x5C, 0x75, d0, d1, d2, d3, 0x5C, 0x75, l0, l1, l2, l3] :
                  List UInt8).length →
                B[q + j]? = some
                  (([0x5C, 0x75, d0, d1, d2, d3, 0x5C, 0x75, l0, l1, l2, l3] :
                    List UInt8).getD j 0) := by
              intro j hj
              have hj12 : j < 12 := by simpa using hj
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
                  j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 from by omega)
                with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                <;> simp_all
            have hsrc := body_drop_eq_append_of_getElem (B := B) (q := q)
              (src := [0x5C, 0x75, d0, d1, d2, d3, 0x5C, 0x75, l0, l1, l2, l3])
              hbyte_src
            have hgoal : ByteString.literal (B.drop q ++ 0x22 :: T.toList) =
                0x5C +: 0x75 +: d0 +: d1 +: d2 +: d3 +: 0x5C +: 0x75 +:
                  l0 +: l1 +: l2 +: l3 +:
                  ByteString.literal (B.drop (q + 12) ++ 0x22 :: T.toList) := by
              rw [hsrc]
              apply ByteString.eq_of_toList_eq
              simp
            rw [hgoal, ← ha]
            exact StrChar.escPair hhiH hloH hhar ⟨hlo1, hlo2⟩ hcpeq hca
      · simp only [if_neg h3] at hcp
        simp at hcp


/-! ### The cursor after an escape -/

theorem body_escAt_step {B : List UInt8} {q adv : Nat} {bytes : List UInt8}
    (hesc : escapeAt B q = some (bytes, adv))
    (hq5C : B[q]? = some 0x5C)
    (hodd : (classCarryAt B ⟨true, false⟩ q).oddRun = false)
    (hins : (classCarryAt B ⟨true, false⟩ q).inside = true) :
    (if adv = 12 then (escAt B ⟨true, false⟩ (q + 1)).drop 1
      else escAt B ⟨true, false⟩ (q + 1)) = escAt B ⟨true, false⟩ (q + adv) := by
  rcases escapeAt_cases hesc with h1 | h2 | h3
  · obtain ⟨c1, b, hQ1, hs, hbytes, hadv⟩ := h1
    subst hadv
    rw [if_neg (by decide)]
    apply escAt_congr (by omega)
    intro k hk1 hk2
    have hk : k = q + 1 := by omega
    subst hk
    exact no_lane_simple hq5C hodd hQ1 hs
  · obtain ⟨cp, hQ1, hx, ht, hbytes, hadv⟩ := h2
    subst hadv
    rw [if_neg (by decide)]
    apply escAt_congr (by omega)
    intro k hk1 hk2
    exact no_lane_six hQ1 hx k hk1 hk2
  · obtain ⟨cp, cp', a, hQ1, hx, ht, hbytes, hadv⟩ := h3
    have ha : a = 12 := surrogateTail_snd ht
    subst ha
    have hadv12 : adv = 12 := by omega
    subst hadv12
    rw [if_pos rfl]
    have h6 : B[q + 6]? = some 0x5C := (surrogateTail_bytes ht).1
    have htail : escAt B ⟨true, false⟩ (q + 1) = (q + 6) :: escAt B ⟨true, false⟩ (q + 12) := by
      apply escAt_cons (by omega) (by omega)
      · exact lane_pair_sixth hq5C hins hQ1 hx h6
      · intro k hk1 hk2 hkne
        exact no_lane_twelve hQ1 hx ht k hk1 hk2 hkne
    rw [htail, List.drop_succ_cons, List.drop_zero]

/-- Every escape consumes a positive number of bytes. -/
theorem body_escapeAt_adv_pos {B : List UInt8} {bytes : List UInt8} {adv q : Nat}
    (h : escapeAt B q = some (bytes, adv)) : 0 < adv := by
  rcases escapeAt_cases h with h1 | h2 | h3
  · obtain ⟨c1, b, hq1, hs, hbytes, hadv⟩ := h1
    subst hadv; decide
  · obtain ⟨cp, hq1, hx, ht, hbytes, hadv⟩ := h2
    subst hadv; decide
  · obtain ⟨cp, cp', a, hq1, hx, ht, hbytes, hadv⟩ := h3
    have ha : a = 12 := surrogateTail_snd ht
    omega

/-! ### The UTF-8 gate after an escape -/

theorem body_utf8_after_escape {B : List UInt8} {T : ByteString} {i q adv : Nat}
    {bytes : List UInt8}
    (hiq : i ≤ q) (hadv : q + adv ≤ B.length)
    (hq5C : B[q]? = some 0x5C)
    (hesc : escapeAt B q = some (bytes, adv))
    (hutf : Utf8Chars (ByteString.literal (B.drop i ++ 0x22 :: T.toList))) :
    Utf8Chars (ByteString.literal (B.drop (q + adv) ++ 0x22 :: T.toList)) := by
  have hq_lt : q < B.length := (List.getElem?_eq_some_iff.mp hq5C).1
  have hadv_pos : 0 < adv := body_escapeAt_adv_pos hesc
  have hk_lt : q - i < (B.drop i ++ 0x22 :: T.toList).length := by
    rw [List.length_append, List.length_drop, List.length_cons]
    omega
  have hbyte_k : (ByteString.literal (B.drop i ++ 0x22 :: T.toList))[q - i]? = some 0x5C := by
    rw [literal_getElem?_eq, List.getElem?_append_left (by rw [List.length_drop]; omega),
      List.getElem?_drop, show i + (q - i) = q from by omega]
    exact hq5C
  obtain ⟨-, hsuf⟩ := utf8Chars_split_ascii hutf (q - i) 0x5C hbyte_k (by decide)
  have hdrop_eq : (ByteString.literal (B.drop i ++ 0x22 :: T.toList)).drop ((q - i) + 1)
      = ByteString.literal (B.drop (q + 1) ++ 0x22 :: T.toList) := by
    rw [← literal_drop]
    congr 1
    rw [List.drop_append_of_le_length (by rw [List.length_drop]; omega), List.drop_drop,
      show i + ((q - i) + 1) = q + 1 from by omega]
  rw [hdrop_eq] at hsuf
  let S : List UInt8 := (B.drop (q + 1)).take (adv - 1)
  have hS_idx : ∀ j, j < S.length → ∃ b, S[j]? = some b ∧ b < 0x80 := by
    intro j hjS
    have hjlen : j < adv - 1 := by
      have := hjS
      simp only [S, List.length_take] at this
      omega
    have htake : S[j]? = (B.drop (q + 1))[j]? := by
      simp only [S, List.getElem?_take, if_pos hjlen]
    obtain ⟨x, hx, hlt⟩ := escapeAt_source_ascii hesc hq5C (j + 1) (by omega)
    have hxj : (B.drop (q + 1))[j]? = some x := by
      rw [List.getElem?_drop, show q + 1 + j = q + (j + 1) from by omega]
      exact hx
    exact ⟨x, by rw [htake, hxj], hlt⟩
  have hS_ascii : ∀ b ∈ S, b < 0x80 := by
    intro b hb
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨x, hx, hlt⟩ := hS_idx j hj
    have hjb : S[j]? = some b := by
      rw [List.getElem?_eq_getElem hj, hje]
    rw [hjb] at hx
    injection hx with hxb
    subst hxb
    exact hlt
  have hStail : B.drop (q + 1) = S ++ B.drop (q + adv) := by
    have hdd : (B.drop (q + 1)).drop (adv - 1) = B.drop (q + adv) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [show S = (B.drop (q + 1)).take (adv - 1) from rfl, ← hdd]
    exact (List.take_append_drop (adv - 1) (B.drop (q + 1))).symm
  have hlift : ByteString.literal (B.drop (q + 1) ++ 0x22 :: T.toList)
      = ByteString.literal (S ++ (B.drop (q + adv) ++ 0x22 :: T.toList)) := by
    rw [hStail, List.append_assoc, literal_append]
  rw [hlift] at hsuf
  exact utf8Chars_drop_ascii_prefix S (B.drop (q + adv) ++ 0x22 :: T.toList) hS_ascii hsuf

/-! ### The induction -/

theorem body_validate_imp_strChars_aux (B : List UInt8) (T : ByteString)
    (hnoq : ∀ j, j < B.length →
      isUnescapedQuote (classCarryAt B ⟨true, false⟩ j) (atB B j) = false) :
    ∀ n (ps : List Nat) (i : Nat), ps.length ≤ n →
      ps = escAt B ⟨true, false⟩ i →
      validatePositions B ps = .ok →
      classCarryAt B ⟨true, false⟩ i = ⟨true, false⟩ →
      Utf8Chars (ByteString.literal (B.drop i ++ 0x22 :: T.toList)) →
      (∃ cps, escapeCodePoints (B.drop i) = some cps ∧ AllClean cps) →
      ∃ cs, StrChars .strict (ByteString.literal (B.drop i ++ 0x22 :: T.toList)) cs T := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ps i hlen hps hok hcarry hutf hclean
    cases ps with
    | nil =>
        obtain ⟨cps, hread, hclean_all⟩ := hclean
        have hbyte : (ByteString.literal (B.drop i ++ 0x22 :: T.toList))[(B.drop i).length]?
            = some 0x22 := by
          rw [literal_getElem?_eq, List.getElem?_append_right (by omega)]
          simp
        obtain ⟨hbody_utf, -⟩ := utf8Chars_split_ascii hutf (B.drop i).length 0x22 hbyte
          (by decide)
        have htake : (B.drop i ++ 0x22 :: T.toList).take (B.drop i).length = B.drop i :=
          List.take_left
        rw [← literal_take, htake] at hbody_utf
        have hnl : ∀ k, i ≤ k → k < B.length → laneAt B ⟨true, false⟩ k = false := by
          intro k hik hklt
          exact escAt_nil_no_lane (by rw [← hps]) k hik hklt
        have hins : (classCarryAt B ⟨true, false⟩ i).inside = true := by rw [hcarry]
        have hodd : (classCarryAt B ⟨true, false⟩ i).oddRun = false := by rw [hcarry]
        have hbyte_gap : ∀ j, j < (B.drop i).length →
            ∃ x, (B.drop i)[j]? = some x ∧ 0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C := by
          intro j hj
          rw [List.length_drop] at hj
          have h := raw_safe_of_no_lane hnoq hins hodd hnl (Nat.le_refl _) (i + j)
            (by omega) (by omega)
          refine ⟨atB B (i + j), ?_, h.1, h.2.1, h.2.2⟩
          rw [List.getElem?_drop, atB_eq_getElem (by omega)]
          exact List.getElem?_eq_getElem (by omega)
        have hrest : ∃ cs, StrChars .strict (ByteString.literal (0x22 :: T.toList)) cs T := by
          refine ⟨[], ?_⟩
          have hlit : ByteString.literal (0x22 :: T.toList) = 0x22 +: T := by
            rw [ByteString.literal_cons]
            exact congrArg (fun x => 0x22 +: x) (ByteString.literal_toList T)
          rw [hlit]
          exact StrChars.nil
        obtain ⟨cs, hcs⟩ := body_strChars_raw_prefix (B.drop i)
          (ByteString.literal (0x22 :: T.toList)) T hbyte_gap ⟨cps, hread, hclean_all⟩
          hbody_utf hrest
        refine ⟨cs, ?_⟩
        have hg : ByteString.literal (B.drop i ++ 0x22 :: T.toList) =
            ByteString.literal (B.drop i) ++ ByteString.literal (0x22 :: T.toList) :=
          literal_append _ _
        rw [hg]
        exact hcs
    | cons q qs =>
        have hps' : q :: qs = escAt B ⟨true, false⟩ i := hps
        have hq_lt : q < B.length := escAt_head_lt hps'.symm
        have hiq : i ≤ q := escAt_head_ge hps'.symm
        have hlaneq : laneAt B ⟨true, false⟩ q = true := escAt_head_lane hps'.symm
        have htail_ps : qs = escAt B ⟨true, false⟩ (q + 1) := escAt_tail hps'.symm
        have hnotle : ¬ B.length ≤ q := by omega
        obtain ⟨b, hb⟩ : ∃ b, B[q]? = some b := ⟨B[q], List.getElem?_eq_getElem hq_lt⟩
        have hctl : IsControlB b = false := by
          by_cases hc : IsControlB b = true
          · exfalso
            simpa [validatePositions, hnotle, hb, hc] using hok
          · cases hv : IsControlB b <;> simp_all
        cases hecp : escapeAtCp B q with
        | none =>
            exfalso
            simpa [validatePositions, hnotle, hb, hctl, hecp] using hok
        | some pr =>
          obtain ⟨cp, adv⟩ := pr
          cases hsur : IsSurrogateCp cp with
          | true =>
              exfalso
              simpa [validatePositions, hnotle, hb, hctl, hecp, hsur] using hok
          | false =>
            cases hnc : IsNoncharacter cp with
            | true =>
                exfalso
                simpa [validatePositions, hnotle, hb, hctl, hecp, hsur, hnc] using hok
            | false =>
              have hok' : validatePositions B (if adv = 12 then qs.drop 1 else qs) = .ok := by
                simpa [validatePositions, hnotle, hb, hctl, hecp, hsur, hnc] using hok
              obtain ⟨hb5C, hoddq, hinsq⟩ := lane_backslash_of hb hlaneq hctl
              have hq5C : B[q]? = some 0x5C := by rw [hb, hb5C]
              have hesc : escapeAt B q = some (utf8Encode cp, adv) := by
                have h := escapeAtCp_spec B q
                rw [hecp] at h
                simpa using h
              have hadv_le : q + adv ≤ B.length := body_escapeAt_adv_bound hesc
              have hnext : (if adv = 12 then qs.drop 1 else qs)
                  = escAt B ⟨true, false⟩ (q + adv) := by
                rw [htail_ps]
                exact body_escAt_step hesc hq5C hoddq hinsq
              -- the raw gap
              let gap : List UInt8 := (B.drop i).take (q - i)
              have hspaced : Spaced B i (q :: qs) := by
                rw [hps']
                exact escAt_spaced B ⟨true, false⟩ (B.length - i) i (Nat.le_refl _)
              have hlane_mem : ∀ p ∈ (q :: qs), ∃ bb, B[p]? = some bb ∧
                  IsEscapeLane (classCarryAt B ⟨true, false⟩ p) bb = true := by
                intro p hp
                have hm : p ∈ escAt B ⟨true, false⟩ i := by rw [← hps']; exact hp
                obtain ⟨-, hp_lt, hp_lane⟩ := mem_escAt.mp hm
                obtain ⟨bb, hbb⟩ : ∃ bb, B[p]? = some bb := ⟨B[p], List.getElem?_eq_getElem hp_lt⟩
                simp only [laneAt, hbb] at hp_lane
                exact ⟨bb, hbb, hp_lane⟩
              have hmem_gap : gap ∈ rawSegments B i (q :: qs) := by
                simp [rawSegments, gap, hnotle, hb, hctl, hesc]
              obtain ⟨gapCps, hgap_read, hgap_clean⟩ :=
                rawSegments_clean B hspaced hlane_mem hclean gap hmem_gap
              have hnl : ∀ k, i ≤ k → k < q → laneAt B ⟨true, false⟩ k = false :=
                escAt_head_min hps'.symm
              have hins : (classCarryAt B ⟨true, false⟩ i).inside = true := by rw [hcarry]
              have hodd : (classCarryAt B ⟨true, false⟩ i).oddRun = false := by rw [hcarry]
              have hgap_byte : ∀ j, j < gap.length →
                  ∃ x, gap[j]? = some x ∧ 0x20 ≤ x.toNat ∧ x ≠ 0x22 ∧ x ≠ 0x5C := by
                intro j hj
                have hjlt : j < q - i := by
                  have hlen_gap : gap.length = q - i := by
                    rw [show gap = (B.drop i).take (q - i) from rfl, List.length_take,
                      List.length_drop]
                    omega
                  omega
                have h := raw_safe_of_no_lane hnoq hins hodd hnl (by omega) (i + j)
                  (by omega) (by omega)
                have hgap_nth : gap[j]? = (B.drop i)[j]? := by
                  rw [show gap = (B.drop i).take (q - i) from rfl, List.getElem?_take,
                    if_pos hjlt]
                refine ⟨atB B (i + j), ?_, h.1, h.2.1, h.2.2⟩
                rw [hgap_nth, List.getElem?_drop, atB_eq_getElem (by omega)]
                exact List.getElem?_eq_getElem (by omega)
              -- the gate for the gap
              have hk_lt : q - i < (B.drop i ++ 0x22 :: T.toList).length := by
                rw [List.length_append, List.length_drop, List.length_cons]
                omega
              have hbyte_k : (ByteString.literal (B.drop i ++ 0x22 :: T.toList))[q - i]?
                  = some 0x5C := by
                rw [literal_getElem?_eq,
                  List.getElem?_append_left (by rw [List.length_drop]; omega),
                  List.getElem?_drop, show i + (q - i) = q from by omega]
                exact hq5C
              obtain ⟨hgap_utf, -⟩ := utf8Chars_split_ascii hutf (q - i) 0x5C hbyte_k
                (by decide)
              have htake_gap : (B.drop i ++ 0x22 :: T.toList).take (q - i) = gap := by
                rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
              rw [← literal_take, htake_gap] at hgap_utf
              -- the gate after the escape
              have hutf' : Utf8Chars
                  (ByteString.literal (B.drop (q + adv) ++ 0x22 :: T.toList)) :=
                body_utf8_after_escape hiq hadv_le hq5C hesc hutf
              -- the carry after the escape
              have hsc : StrChar .strict
                  (ByteString.literal (B.drop q ++ 0x22 :: T.toList)) cp
                  (ByteString.literal (B.drop (q + adv) ++ 0x22 :: T.toList)) :=
                body_strChar_escape hecp hsur hnc hq5C
              have hlanecarry : classCarryAt B ⟨true, false⟩ q = ⟨true, false⟩ := by
                cases hqc : classCarryAt B ⟨true, false⟩ q with
                | mk ins odd =>
                  rw [hqc] at hinsq hoddq
                  change ins = true at hinsq
                  change odd = false at hoddq
                  rw [hinsq, hoddq]
              have hcarry' : classCarryAt B ⟨true, false⟩ (q + adv) = ⟨true, false⟩ := by
                obtain ⟨pre, hpreb, -, -, hprecarry⟩ := strChar_trace hsc
                have hpre_len : pre.length = adv := by
                  have hh := congrArg List.length hpreb
                  simp only [ByteString.toList_literal, List.length_append, List.length_cons,
                    List.length_drop] at hh
                  omega
                have hpre_eq : B.drop q = pre ++ B.drop (q + adv) := by
                  have hh := hpreb
                  simp only [ByteString.toList_literal] at hh
                  rw [← List.append_assoc] at hh
                  exact (List.append_cancel_right_eq (B.drop q) (0x22 :: T.toList)
                    (pre ++ B.drop (q + adv))).mp hh
                have htake_pre : (B.drop q).take adv = pre := by
                  rw [hpre_eq, ← hpre_len, List.take_left]
                rw [classCarryAt_drop B ⟨true, false⟩ q adv, hlanecarry]
                unfold classCarryAt
                rw [htake_pre, ← List.take_length (l := pre)]
                exact hprecarry
              -- the reading after the escape
              have hdecomp : B.drop i = gap
                  ++ ((B.drop q).take adv ++ B.drop (q + adv)) := by
                have hgap_eq : gap ++ B.drop q = B.drop i := by
                  have hdd : (B.drop i).drop (q - i) = B.drop q := by
                    rw [List.drop_drop, show i + (q - i) = q from by omega]
                  rw [show gap = (B.drop i).take (q - i) from rfl, ← hdd]
                  exact List.take_append_drop (q - i) (B.drop i)
                have hsrc : B.drop q = (B.drop q).take adv ++ B.drop (q + adv) := by
                  have hdrop : (B.drop q).drop adv = B.drop (q + adv) := by
                    rw [List.drop_drop]
                  calc B.drop q = (B.drop q).take adv ++ (B.drop q).drop adv :=
                        (List.take_append_drop adv (B.drop q)).symm
                    _ = (B.drop q).take adv ++ B.drop (q + adv) := by rw [hdrop]
                exact hgap_eq.symm.trans (congrArg (fun x => gap ++ x) hsrc)
              have hsource_read : ∃ cps, escapeCodePoints ((B.drop q).take adv) = some cps := by
                have hsource_idx : ∀ j, j < ((B.drop q).take adv).length →
                    ∃ bb, ((B.drop q).take adv)[j]? = some bb ∧ bb < 0x80 := by
                  intro j hj
                  rw [List.length_take] at hj
                  have hjadv : j < adv := by omega
                  have ht : ((B.drop q).take adv)[j]? = (B.drop q)[j]? := by
                    rw [List.getElem?_take, if_pos hjadv]
                  rw [ht, List.getElem?_drop]
                  obtain ⟨x, hx, hlt⟩ := escapeAt_source_ascii hesc hq5C j hjadv
                  exact ⟨x, by rwa [show q + j = q + j from rfl] at hx, hlt⟩
                exact ⟨_, body_escapeCodePoints_ascii_idx _ hsource_idx⟩
              obtain ⟨sourceCps, hsource_read⟩ := hsource_read
              obtain ⟨cps, hci_read, hci_clean⟩ := hclean
              have hc1 : escapeCodePoints (B.drop i) = some cps := hci_read
              rw [hdecomp] at hc1
              obtain ⟨c1cps, hc1_read, hc1_eq⟩ :=
                body_escapeCodePoints_append_cancel_left hgap_read hc1
              have hc1_clean : AllClean c1cps :=
                (allClean_append.mp (by rw [← hc1_eq]; exact hci_clean)).2
              obtain ⟨restCps, hrest_read, hc2_eq⟩ :=
                body_escapeCodePoints_append_cancel_left hsource_read hc1_read
              have hrest_clean : AllClean restCps :=
                (allClean_append.mp (by rw [← hc2_eq]; exact hc1_clean)).2
              have hclean' : ∃ cps, escapeCodePoints (B.drop (q + adv)) = some cps
                  ∧ AllClean cps := ⟨restCps, hrest_read, hrest_clean⟩
              -- the inductive step
              have hps'_len : (if adv = 12 then qs.drop 1 else qs).length ≤ qs.length := by
                by_cases h12 : adv = 12
                · rw [if_pos h12, List.length_drop]; omega
                · rw [if_neg h12]; exact Nat.le_refl _
              have hqs_lt : qs.length < n := by
                have := hlen
                simp [List.length_cons] at this
                omega
              obtain ⟨cs_tail, hcs_tail⟩ := ih qs.length hqs_lt
                (if adv = 12 then qs.drop 1 else qs) (q + adv) hps'_len hnext hok' hcarry'
                hutf' hclean'
              have hrest_escape : StrChars .strict
                  (ByteString.literal (B.drop q ++ 0x22 :: T.toList)) (cp :: cs_tail) T :=
                StrChars.cons hsc hcs_tail
              obtain ⟨cs, hcs⟩ := body_strChars_raw_prefix gap
                (ByteString.literal (B.drop q ++ 0x22 :: T.toList)) T hgap_byte
                ⟨gapCps, hgap_read, hgap_clean⟩ hgap_utf ⟨cp :: cs_tail, hrest_escape⟩
              refine ⟨cs, ?_⟩
              have hgap_eq : gap ++ B.drop q = B.drop i := by
                have hdd : (B.drop i).drop (q - i) = B.drop q := by
                  rw [List.drop_drop, show i + (q - i) = q from by omega]
                rw [show gap = (B.drop i).take (q - i) from rfl, ← hdd]
                exact List.take_append_drop (q - i) (B.drop i)
              have hcomb : ByteString.literal (B.drop i ++ 0x22 :: T.toList) =
                  ByteString.literal gap ++
                    ByteString.literal (B.drop q ++ 0x22 :: T.toList) := by
                rw [← literal_append, ← List.append_assoc, hgap_eq]
              rw [hcomb]
              exact hcs

/-- **The validator accepts a body the strict scan reads to the closing quote.** -/
theorem validate_imp_scan
    (B : List UInt8) (T : ByteString)
    (hutf8 : Utf8Chars (ByteString.literal (B ++ 0x22 :: T.toList)))
    (hnoq : ∀ j, j < B.length →
      isUnescapedQuote (classCarryAt B ⟨true, false⟩ j) (atB B j) = false)
    (hnonchar : ∀ cps, escapeCodePoints B = some cps →
        ∀ c ∈ cps, IsNoncharacter c = false)
    (hok : validatePositions B (bodyPositions B) = .ok) :
    ∃ cs, StrChars .strict (ByteString.literal (B ++ 0x22 :: T.toList)) cs T := by
  have hbyteB : (ByteString.literal (B ++ 0x22 :: T.toList))[B.length]? = some 0x22 := by
    rw [literal_getElem?_eq, List.getElem?_append_right (by omega)]
    simp
  obtain ⟨hpre, -⟩ := utf8Chars_split_ascii hutf8 B.length 0x22 hbyteB (by decide)
  have htakeB : (B ++ 0x22 :: T.toList).take B.length = B := by
    rw [List.take_append_of_le_length (Nat.le_refl _)]
    simp
  rw [← literal_take, htakeB] at hpre
  have hutfB : Utf8Chars (ByteString.literal B) := hpre
  obtain ⟨cps, hcps, hscalars⟩ := escapeCodePoints_of_utf8Chars hutfB
  rw [ByteString.data_toList_literal] at hcps
  have hclean : ∃ cps, escapeCodePoints B = some cps ∧ AllClean cps := by
    refine ⟨cps, hcps, ?_⟩
    intro c hcin
    exact cleanCp_of_scalar_nonchar (hscalars c hcin) (hnonchar cps hcps c hcin)
  have hps : bodyPositions B = escAt B ⟨true, false⟩ 0 :=
    escapePositionsFrom_eq_escAt B ⟨true, false⟩
  obtain ⟨cs, hcs⟩ := body_validate_imp_strChars_aux B T hnoq (bodyPositions B).length
    (bodyPositions B) 0 (Nat.le_refl _) hps hok rfl (by simpa using hutf8) hclean
  exact ⟨cs, by simpa using hcs⟩

theorem scanCharsEnd_iff_validatePositions
    (bs : List UInt8) (p close : Nat)
    (hp : p < close) (hclose : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hclquote : atB bs close = 0x22)
    (hnoentry : ∀ j, p < j → j < close → entryAt bs j = false)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hnonchar : ∀ cps, escapeCodePoints (stringBody bs p close) = some cps →
        ∀ c ∈ cps, IsNoncharacter c = false) :
    ((∃ cs : List Nat, ∃ stop : { m : Nat // m ≤ (ByteString.literal bs).size },
        scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop) ∧
          stop.val = close + 1)
      ↔ validatePositions (stringBody bs p close) (bodyPositions (stringBody bs p close)) = .ok) := by
  let B := stringBody bs p close
  let T : ByteString := ByteString.literal (bs.drop (close + 1))
  have hBT : B ++ 0x22 :: T.toList = stringBody bs p close ++ 0x22 :: bs.drop (close + 1) := by
    simp [B, T, ByteString.toList_literal]
  have hutf8B : Utf8Chars (ByteString.literal (B ++ 0x22 :: T.toList)) := by
    rw [hBT]; exact utf8_body_slice hp hclose hopen hclquote hutf8
  have hnoq : ∀ j, j < B.length →
      isUnescapedQuote (classCarryAt B ⟨true, false⟩ j) (atB B j) = false :=
    body_no_unescaped_quote hp hclose hopen houtside hnoentry
  have hnoncharB : ∀ cps, escapeCodePoints B = some cps →
      ∀ c ∈ cps, IsNoncharacter c = false := hnonchar
  constructor
  · rintro ⟨cs, stop, hscan, hstop⟩
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hscan
    have hrest : rest = T := by
      rw [hstop] at hdrop
      rw [← hdrop, ← literal_drop]
    rw [drop_p1_literal hp hclose hclquote] at hfrom
    rw [hrest] at hfrom
    rw [← hBT] at hfrom
    exact scan_ok_imp_validate B T cs (scanCharsFrom_sound hfrom)
  · intro hok
    obtain ⟨cs, hstr⟩ := validate_imp_scan B T hutf8B hnoq hnoncharB hok
    have hstr' : StrChars .strict (ByteString.literal (bs.drop (p + 1))) cs T := by
      rw [literal_drop, drop_p1_literal hp hclose hclquote]
      rw [hBT] at hstr
      exact hstr
    have hfrom : scanCharsFrom 0 (ByteString.literal (bs.drop (p + 1))) = .ok (cs, T) :=
      scanCharsFrom_complete _ _ _ hstr' 0
    rw [literal_drop] at hfrom
    obtain ⟨stop, hscan, hdrop⟩ :=
      scanCharsEnd_ok_of_scanCharsFrom (bs := ByteString.literal bs) (i := p + 1)
        (off := 0) (cs := cs) (rest := T) hfrom
    refine ⟨cs, stop, hscan, ?_⟩
    have hlen := congrArg ByteString.length hdrop
    rw [ByteString.length_drop] at hlen
    simp only [T, ByteString.length_eq_size, ByteString.size_literal, List.length_drop] at hlen
    have hle : stop.val ≤ bs.length := by
      have hsize : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
      exact hsize ▸ stop.property
    omega

theorem walkBody_iff_scanCharsEnd
    (bs : List UInt8) (xp : List Nat) (hi : Bool) (p close : Nat)
    (hp : p < close) (hclose : close < bs.length)
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hclquote : atB bs close = 0x22)
    (hnoentry : ∀ j, p < j → j < close → entryAt bs j = false)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs)) :
    ((∃ cs : List Nat, ∃ stop : { m : Nat // m ≤ (ByteString.literal bs).size },
        scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop) ∧
          stop.val = close + 1)
      ↔ walkBody bs xp hi p close = .ok ()) := by
  constructor
  · intro hscan
    have hnonchar := source_nonchar_of_scan_ok bs p close hp hclose hopen houtside
      hutf8 hscan
    have hval := (scanCharsEnd_iff_validatePositions bs p close hp hclose hopen
      houtside hclquote hnoentry hutf8 hnonchar).mp hscan
    exact (walkBody_iff_validatePositions bs xp hi p close hp hclose hopen houtside
      hclquote hxp hhi hutf8 hnonchar).mpr hval
  · intro hwalk
    have hnonchar := source_nonchar_of_walk_ok bs xp hi p close hp hclose hopen
      houtside hclquote hnoentry hutf8 hxp hhi hwalk
    have hval := (walkBody_iff_validatePositions bs xp hi p close hp hclose hopen
      houtside hclquote hxp hhi hutf8 hnonchar).mp hwalk
    exact (scanCharsEnd_iff_validatePositions bs p close hp hclose hopen houtside
      hclquote hnoentry hutf8 hnonchar).mpr hval

theorem scanCharsEnd_stop_first_quote
    (bs : List UInt8) (p : Nat) (cs : List Nat)
    (stop : { m : Nat // m ≤ (ByteString.literal bs).size })
    (hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true)
    (houtside : (alignCarry bs p).inside = false)
    (hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 = .ok (cs, stop)) :
    p < stop.val ∧
      atB bs (stop.val - 1) = 0x22 ∧
      isUnescapedQuote (alignCarry bs (stop.val - 1)) (alignByte bs (stop.val - 1)) = true ∧
      (∀ j, p < j → j < stop.val - 1 →
        isUnescapedQuote (alignCarry bs j) (alignByte bs j) = false) := by
  obtain ⟨hlt, hquote⟩ := stop_ge_and_quote hscan
  obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hscan
  rw [← literal_drop] at hfrom
  have hstr : StrChars .strict (ByteString.literal (bs.drop (p + 1))) cs rest :=
    scanCharsFrom_sound hfrom
  have hstr0 : StrChars .strict
      (ByteString.literal ((bs.drop (p + 1)).drop 0)) cs rest := by
    simpa using hstr
  obtain ⟨k, hkpos, hkle, hrest, hnoq, hatq, hcarry⟩ :=
    strChars_trace (bs.drop (p + 1)) (bs.drop (p + 1)).length 0 (by omega) rfl
      (by intro j hj; omega) cs rest hstr0
  have hstop_le : stop.val ≤ bs.length := by
    have hsize : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
    exact hsize ▸ stop.property
  have hp_lt : p < bs.length := by omega
  have hkle' : k ≤ bs.length - (p + 1) := by
    rw [List.length_drop] at hkle
    exact hkle
  have hlists : bs.drop stop.val = (bs.drop (p + 1)).drop k := by
    apply literal_inj
    rw [literal_drop, hdrop, hrest]
  have hstop_eq : stop.val = p + 1 + k := by
    have hlen := congrArg List.length hlists
    rw [List.length_drop, List.length_drop, List.length_drop] at hlen
    omega
  refine ⟨hlt, hquote, ?_, ?_⟩
  · have hidx : stop.val - 1 = p + 1 + (k - 1) := by omega
    have hidx_lt : stop.val - 1 < bs.length := by omega
    have hkey : p + 1 + (k - 1) ≤ bs.length := by omega
    have ho : (alignCarry bs (stop.val - 1)).oddRun = false := by
      rw [hidx, alignCarry_drop hp_lt hopen houtside hkey, hcarry]
    have hbyte : atB bs (stop.val - 1) = 0x22 := by
      rw [hidx, ← atB_drop_add (bs := bs) (p := p + 1) (u := k - 1)]
      exact hatq
    rw [alignByte_eq_atB hidx_lt, hbyte]
    unfold isUnescapedQuote
    rw [ho]
    simp [IsQuoteB]
  · intro j hj1 hj2
    have hju : j - (p + 1) < k - 1 := by omega
    have hjeq : j = p + 1 + (j - (p + 1)) := by omega
    have hu_le : p + 1 + (j - (p + 1)) ≤ bs.length := by omega
    have hjlt : j < bs.length := by omega
    have hc : alignCarry bs j =
        classCarryAt (bs.drop (p + 1)) ⟨true, false⟩ (j - (p + 1)) := by
      conv => lhs; rw [hjeq]
      exact alignCarry_drop hp_lt hopen houtside hu_le
    have hb : atB bs j = atB (bs.drop (p + 1)) (j - (p + 1)) := by
      conv => lhs; rw [hjeq]
      rw [atB_drop_add]
    rw [alignByte_eq_atB hjlt, hc, hb]
    exact hnoq (j - (p + 1)) hju


theorem step_stringValue_ok
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k0 = p) (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hnext : epAt ep n (k0 + 1) < n)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hwalk : walkBody bs xp hi p (epAt ep n (k0 + 1)) = .ok ()) :
    step l bs ep xp hi n .stringValue ⟨k0 + 1, sp, frame, stk, p, out⟩ =
        .cont .afterValue ⟨k0 + 2, sp, frame, stk, p,
          recWord 10 p (epAt ep n (k0 + 1) + 1) :: out⟩
      ∧ (∃ pv : ParsedRev p,
          parseValueRev (ByteString.literal bs) p depth acc accCount = .done pv ∧
          pv.tokens = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ :: acc ∧
          pv.count = accCount + 1 ∧
          pv.next = epAt ep n (k0 + 1) + 1)
      ∧ (recWord 10 p (epAt ep n (k0 + 1) + 1) :: out).map recordToken
          = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ :: out.map recordToken
      ∧ epAt ep n (k0 + 2) = skipFrom (ByteString.literal bs) (epAt ep n (k0 + 1) + 1) := by
  subst hep
  subst hn
  have hne : atB bs p ≠ 0 := by rw [hbyte]; decide
  have hpn : p < bs.length := atB_lt_of_ne_zero hne
  have hq : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hpn, hbyte]
    decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hq houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, hcase⟩ := hs
  rcases hcase with hlenq | ⟨hcl, _hcentry, hcinside⟩
  · omega
  have hclquote : atB bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 := by
    have hh : alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 :=
      of_decide_eq_true hcl
    rwa [alignByte_eq_atB hnext] at hh
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hpn hq hentry
  have hscanEx := (walkBody_iff_scanCharsEnd bs xp hi p
      (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hnext hopen houtside hclquote
      hnoentry hxp hhi hutf8).mpr hwalk
  obtain ⟨cs, stop, hscan, hstop⟩ := hscanEx
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hpn, hbyte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step_stringValue_cont l bs (entryPositions bs) xp hi bs.length (k0 + 1) sp frame
      stk p out hnext hwalk
  · obtain ⟨pv, hpv, htok, hcnt, hnx⟩ := parseStringRev_done_of_scan hget hscan
    refine ⟨pv, ?_, ?_, hcnt, ?_⟩
    · rw [parseValueRev_string_eq hget]
      exact hpv
    · rw [htok, hstop]
    · rw [hnx, hstop]
  · rw [List.map_cons, recordToken_string (i := p)
      (stop := epAt (entryPositions bs) bs.length (k0 + 1) + 1) (by omega) (by omega)]
  · have hsucc := epAt_succ_of_quoteClose bs (k0 + 1)
      (epAt (entryPositions bs) bs.length (k0 + 1)) rfl hcl hcinside
    simpa using hsucc

theorem step_stringValue_refusal
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (r : PRefusal) (depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k0 = p) (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hnext : epAt ep n (k0 + 1) < n)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hwalk : walkBody bs xp hi p (epAt ep n (k0 + 1)) = .error r) :
    step l bs ep xp hi n .stringValue ⟨k0 + 1, sp, frame, stk, p, out⟩ =
        .halt (.refused r)
      ∧ ∃ e : ParseError,
          parseValueRev (ByteString.literal bs) p depth acc accCount = .fail e := by
  subst hep
  subst hn
  have hne : atB bs p ≠ 0 := by rw [hbyte]; decide
  have hpn : p < bs.length := atB_lt_of_ne_zero hne
  have hq : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hpn, hbyte]
    decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hq houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, hcase⟩ := hs
  rcases hcase with hlenq | ⟨hcl, hcentry, hcinside⟩
  · omega
  have hclquote : atB bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 := by
    have hh : alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 :=
      of_decide_eq_true hcl
    rwa [alignByte_eq_atB hnext] at hh
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hpn hq hentry
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hpn, hbyte]
  refine ⟨step_stringValue_halt l bs (entryPositions bs) xp hi bs.length (k0 + 1) sp frame
    stk p out r hnext hwalk, ?_⟩
  rw [parseValueRev_string_eq hget]
  cases hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 with
  | error e => exact parseStringRev_fail_of_scan_error hget hscan
  | ok res =>
    obtain ⟨cs, stop⟩ := res
    exfalso
    have hgt : p + 1 < stop.val := scanCharsEnd_ok_gt hscan
    obtain ⟨-, hqstop, hunesc, hnoquote⟩ :=
      scanCharsEnd_stop_first_quote bs p cs stop hopen houtside hscan
    have hstopEq : stop.val = epAt (entryPositions bs) bs.length (k0 + 1) + 1 := by
      have hspos : p < stop.val - 1 := by omega
      by_cases hlt : stop.val - 1 < epAt (entryPositions bs) bs.length (k0 + 1)
      · have he := hnoentry (stop.val - 1) hspos hlt
        have ht : entryAt bs (stop.val - 1) = true := by
          simp [entryAt, hunesc]
        rw [ht] at he
        simp at he
      · by_cases heq : stop.val - 1 = epAt (entryPositions bs) bs.length (k0 + 1)
        · omega
        · have hlt2 : epAt (entryPositions bs) bs.length (k0 + 1) < stop.val - 1 := by
            omega
          have hq0 := hnoquote (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hlt2
          have htrue : isUnescapedQuote (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1)))
              (alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1))) = true :=
            isUnescapedQuote_of_entryAt_quote hnext hcl hcentry
          rw [htrue] at hq0
          simp at hq0
    have hwalkOk := (walkBody_iff_scanCharsEnd bs xp hi p
      (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hnext hopen houtside hclquote
      hnoentry hxp hhi hutf8).mp ⟨cs, stop, hscan, hstopEq⟩
    rw [hwalk] at hwalkOk
    cases hwalkOk

theorem step_stringValue_unterminated
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k0 = p) (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hclose : bs.length ≤ epAt ep n (k0 + 1)) :
    step l bs ep xp hi n .stringValue ⟨k0 + 1, sp, frame, stk, p, out⟩ =
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p })
      ∧ ∃ e : ParseError,
          parseValueRev (ByteString.literal bs) p depth acc accCount = .fail e := by
  subst hep
  subst hn
  have hne : atB bs p ≠ 0 := by rw [hbyte]; decide
  have hpn : p < bs.length := atB_lt_of_ne_zero hne
  have hq : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hpn, hbyte]
    decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hq houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, _hcase⟩ := hs
  have hclen : epAt (entryPositions bs) bs.length (k0 + 1) = bs.length :=
    Nat.le_antisymm (epAt_entry_le bs (k0 + 1)) hclose
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hpn hq hentry
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hpn, hbyte]
  refine ⟨step_stringValue_ended l bs (entryPositions bs) xp hi bs.length (k0 + 1) sp frame
    stk p out hclose, ?_⟩
  rw [parseValueRev_string_eq hget]
  cases hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 with
  | error e => exact parseStringRev_fail_of_scan_error hget hscan
  | ok res =>
    obtain ⟨cs, stop⟩ := res
    exfalso
    have hgt : p + 1 < stop.val := scanCharsEnd_ok_gt hscan
    obtain ⟨-, -, hunesc, -⟩ :=
      scanCharsEnd_stop_first_quote bs p cs stop hopen houtside hscan
    have hspos : p < stop.val - 1 := by omega
    have hstoplen : stop.val ≤ bs.length := by
      have h1 := stop.2
      have h2 : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
      omega
    have hent := hnoentry (stop.val - 1) hspos (by rw [hclen]; omega)
    have ht : entryAt bs (stop.val - 1) = true := by
      simp [entryAt, hunesc]
    rw [ht] at hent
    simp at hent

theorem step_keyBody_ok
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (hep : ep = entryPositions bs) (hn : n = bs.length) (hlen : bs.length < 2 ^ 30)
    (hp : epAt ep n k0 = p) (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hnext : epAt ep n (k0 + 1) < n)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hwalk : walkBody bs xp hi p (epAt ep n (k0 + 1)) = .ok ()) :
    step l bs ep xp hi n .keyBody ⟨k0 + 1, sp, frame, stk, p, out⟩ =
        .cont .expectColon ⟨k0 + 2, sp, frame, stk, p,
          recWord 10 p (epAt ep n (k0 + 1) + 1) :: out⟩
      ∧ (∃ kr : KeyRev p,
          parseKeyRev (ByteString.literal bs) p = .done kr ∧
          kr.token = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ ∧
          kr.next = epAt ep n (k0 + 1) + 1)
      ∧ (recWord 10 p (epAt ep n (k0 + 1) + 1) :: out).map recordToken
          = Token.string ⟨p, epAt ep n (k0 + 1) + 1⟩ :: out.map recordToken
      ∧ epAt ep n (k0 + 2) = skipFrom (ByteString.literal bs) (epAt ep n (k0 + 1) + 1) := by
  subst hep
  subst hn
  have hne : atB bs p ≠ 0 := by rw [hbyte]; decide
  have hpn : p < bs.length := atB_lt_of_ne_zero hne
  have hq : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hpn, hbyte]
    decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hq houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, hcase⟩ := hs
  rcases hcase with hlenq | ⟨hcl, _hcentry, hcinside⟩
  · omega
  have hclquote : atB bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 := by
    have hh : alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 :=
      of_decide_eq_true hcl
    rwa [alignByte_eq_atB hnext] at hh
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hpn hq hentry
  have hscanEx := (walkBody_iff_scanCharsEnd bs xp hi p
      (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hnext hopen houtside hclquote
      hnoentry hxp hhi hutf8).mpr hwalk
  obtain ⟨cs, stop, hscan, hstop⟩ := hscanEx
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hpn, hbyte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step_keyBody_cont l bs (entryPositions bs) xp hi bs.length (k0 + 1) sp frame
      stk p out hnext hwalk
  · obtain ⟨kr, hkr, htok, hnx⟩ := parseKeyRev_done_of_scan hget hscan
    refine ⟨kr, hkr, ?_, ?_⟩
    · rw [htok, hstop]
    · rw [hnx, hstop]
  · rw [List.map_cons, recordToken_string (i := p)
      (stop := epAt (entryPositions bs) bs.length (k0 + 1) + 1) (by omega) (by omega)]
  · have hsucc := epAt_succ_of_quoteClose bs (k0 + 1)
      (epAt (entryPositions bs) bs.length (k0 + 1)) rfl hcl hcinside
    simpa using hsucc

theorem step_keyBody_refusal
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (r : PRefusal) (depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k0 = p) (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hnext : epAt ep n (k0 + 1) < n)
    (hxp : xp = stagedEscapes bs) (hhi : hi = anyHi bs)
    (hutf8 : Utf8Chars (ByteString.literal bs))
    (hwalk : walkBody bs xp hi p (epAt ep n (k0 + 1)) = .error r) :
    step l bs ep xp hi n .keyBody ⟨k0 + 1, sp, frame, stk, p, out⟩ =
        .halt (.refused r)
      ∧ ∃ e : ParseError,
          parseKeyRev (ByteString.literal bs) p = .fail e := by
  subst hep
  subst hn
  have hne : atB bs p ≠ 0 := by rw [hbyte]; decide
  have hpn : p < bs.length := atB_lt_of_ne_zero hne
  have hq : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hpn, hbyte]
    decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hq houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, hcase⟩ := hs
  rcases hcase with hlenq | ⟨hcl, hcentry, hcinside⟩
  · omega
  have hclquote : atB bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 := by
    have hh : alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1)) = 0x22 :=
      of_decide_eq_true hcl
    rwa [alignByte_eq_atB hnext] at hh
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hpn hq hentry
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hpn, hbyte]
  refine ⟨step_keyBody_halt l bs (entryPositions bs) xp hi bs.length (k0 + 1) sp frame
    stk p out r hnext hwalk, ?_⟩
  cases hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 with
  | error e => exact parseKeyRev_fail_of_scan_error hget hscan
  | ok res =>
    obtain ⟨cs, stop⟩ := res
    exfalso
    have hgt : p + 1 < stop.val := scanCharsEnd_ok_gt hscan
    obtain ⟨-, hqstop, hunesc, hnoquote⟩ :=
      scanCharsEnd_stop_first_quote bs p cs stop hopen houtside hscan
    have hstopEq : stop.val = epAt (entryPositions bs) bs.length (k0 + 1) + 1 := by
      have hspos : p < stop.val - 1 := by omega
      by_cases hlt : stop.val - 1 < epAt (entryPositions bs) bs.length (k0 + 1)
      · have he := hnoentry (stop.val - 1) hspos hlt
        have ht : entryAt bs (stop.val - 1) = true := by
          simp [entryAt, hunesc]
        rw [ht] at he
        simp at he
      · by_cases heq : stop.val - 1 = epAt (entryPositions bs) bs.length (k0 + 1)
        · omega
        · have hlt2 : epAt (entryPositions bs) bs.length (k0 + 1) < stop.val - 1 := by
            omega
          have hq0 := hnoquote (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hlt2
          have htrue : isUnescapedQuote (alignCarry bs (epAt (entryPositions bs) bs.length (k0 + 1)))
              (alignByte bs (epAt (entryPositions bs) bs.length (k0 + 1))) = true :=
            isUnescapedQuote_of_entryAt_quote hnext hcl hcentry
          rw [htrue] at hq0
          simp at hq0
    have hwalkOk := (walkBody_iff_scanCharsEnd bs xp hi p
      (epAt (entryPositions bs) bs.length (k0 + 1)) hpq hnext hopen houtside hclquote
      hnoentry hxp hhi hutf8).mp ⟨cs, stop, hscan, hstopEq⟩
    rw [hwalk] at hwalkOk
    cases hwalkOk

theorem step_keyBody_unterminated
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (n k0 sp frame : Nat) (stk : List Nat) (p : Nat) (out : List UInt64)
    (depth : Nat) (acc : List Token) (accCount : Nat)
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : epAt ep n k0 = p) (hentry : entryAt bs p = true) (hbyte : atB bs p = 0x22)
    (houtside : (alignCarry bs p).inside = false)
    (hclose : bs.length ≤ epAt ep n (k0 + 1)) :
    step l bs ep xp hi n .keyBody ⟨k0 + 1, sp, frame, stk, p, out⟩ =
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p })
      ∧ ∃ e : ParseError,
          parseKeyRev (ByteString.literal bs) p = .fail e := by
  subst hep
  subst hn
  have hne : atB bs p ≠ 0 := by rw [hbyte]; decide
  have hpn : p < bs.length := atB_lt_of_ne_zero hne
  have hq : IsQuoteB (alignByte bs p) = true := by
    rw [alignByte_eq_atB hpn, hbyte]
    decide
  have hs := epAt_succ_of_quoteOpen bs k0 p hp.symm hq houtside
  dsimp only at hs
  obtain ⟨hpq, hnoentry, _hcase⟩ := hs
  have hclen : epAt (entryPositions bs) bs.length (k0 + 1) = bs.length :=
    Nat.le_antisymm (epAt_entry_le bs (k0 + 1)) hclose
  have hopen : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = true :=
    isUnescapedQuote_of_entryAt_quote hpn hq hentry
  have hget : (ByteString.literal bs)[p]? = some 0x22 := by
    rw [literal_getElem?_atB hpn, hbyte]
  refine ⟨step_keyBody_ended l bs (entryPositions bs) xp hi bs.length (k0 + 1) sp frame
    stk p out hclose, ?_⟩
  cases hscan : scanCharsEnd (ByteString.literal bs) (p + 1) 0 with
  | error e => exact parseKeyRev_fail_of_scan_error hget hscan
  | ok res =>
    obtain ⟨cs, stop⟩ := res
    exfalso
    have hgt : p + 1 < stop.val := scanCharsEnd_ok_gt hscan
    obtain ⟨-, -, hunesc, -⟩ :=
      scanCharsEnd_stop_first_quote bs p cs stop hopen houtside hscan
    have hspos : p < stop.val - 1 := by omega
    have hstoplen : stop.val ≤ bs.length := by
      have h1 := stop.2
      have h2 : (ByteString.literal bs).size = bs.length := ByteString.size_literal bs
      omega
    have hent := hnoentry (stop.val - 1) hspos (by rw [hclen]; omega)
    have ht : entryAt bs (stop.val - 1) = true := by
      simp [entryAt, hunesc]
    rw [ht] at hent
    simp at hent

/-! ### The bridge assembly -/

end LeanLLVM.Refinement
