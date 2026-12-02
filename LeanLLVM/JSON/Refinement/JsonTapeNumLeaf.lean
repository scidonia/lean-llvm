import LeanLLVM.JSON.Refinement.JsonTapeValuePhase

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### A list-level reading of the reference number grammar -/

def rfcAllDigits : List UInt8 → Bool
  | [] => true
  | b :: rest => IsDigitB b && rfcAllDigits rest

def rfcDigits1 : List UInt8 → Bool
  | [] => false
  | b :: rest => IsDigitB b && rfcAllDigits rest

def rfcExp : List UInt8 → Bool
  | [] => false
  | b :: rest =>
      if b = 0x2B ∨ b = 0x2D then rfcDigits1 rest else rfcDigits1 (b :: rest)

def rfcExpTail : List UInt8 → Bool
  | [] => true
  | b :: rest =>
      if decide (b = 0x65) || decide (b = 0x45) then rfcExp rest else false

def rfcSuffix : List UInt8 → Bool
  | [] => true
  | b :: rest =>
      if decide (b = 0x2E) then
        rfcDigits1 (rest.takeWhile IsDigitB) && rfcExpTail (rest.dropWhile IsDigitB)
      else if decide (b = 0x65) || decide (b = 0x45) then rfcExp rest
      else false

def rfcBody : List UInt8 → Bool
  | [] => false
  | b :: rest =>
      if decide (b = 0x30) then rfcSuffix rest
      else if 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 then rfcSuffix (rest.dropWhile IsDigitB)
      else false

def rfcLex : List UInt8 → Bool
  | [] => rfcBody []
  | b :: rest => if decide (b = 0x2D) then rfcBody rest else rfcBody (b :: rest)

/-! ### Literal bridges -/

theorem literal_takeWhile_eq (l : List UInt8) :
    (ByteString.literal l).takeWhile IsDigitB =
      ByteString.literal (l.takeWhile IsDigitB) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_takeWhile, ByteString.toList_literal, ByteString.toList_literal]

theorem literal_dropWhile_eq (l : List UInt8) :
    (ByteString.literal l).dropWhile IsDigitB =
      ByteString.literal (l.dropWhile IsDigitB) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_dropWhile, ByteString.toList_literal, ByteString.toList_literal]

theorem numLiteral_drop (l : List UInt8) (k : Nat) :
    (ByteString.literal l).drop k = ByteString.literal (l.drop k) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, ByteString.toList_literal, ByteString.toList_literal]

theorem literal_data_toList (b : Bytes) :
    ByteString.literal b.data.toList = b := ByteString.literal_data_toList b

theorem rfcAllDigits_literal (l : List UInt8) :
    allDigitsB (ByteString.literal l) = rfcAllDigits l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
      rw [ByteString.literal_cons, allDigitsB_cons, ih]
      rfl

theorem rfcDigits1_literal (l : List UInt8) :
    digits1B (ByteString.literal l) = rfcDigits1 l := by
  induction l with
  | nil => rfl
  | cons b rest _ =>
      rw [ByteString.literal_cons, digits1B_cons, rfcAllDigits_literal]
      rfl

theorem rfcExp_literal (l : List UInt8) :
    expB (ByteString.literal l) = rfcExp l := by
  cases l with
  | nil => rfl
  | cons b rest =>
      rw [ByteString.literal_cons, expB_cons, rfcDigits1_literal]
      rw [← ByteString.literal_cons, rfcDigits1_literal]
      rfl

theorem rfcExpTail_literal (l : List UInt8) :
    expTailB (ByteString.literal l) = rfcExpTail l := by
  cases l with
  | nil => rfl
  | cons b rest =>
      rw [ByteString.literal_cons, expTailB_cons, rfcExp_literal]
      rfl

theorem rfcSuffix_literal (l : List UInt8) :
    numSuffixB (ByteString.literal l) = rfcSuffix l := by
  cases l with
  | nil => rfl
  | cons b rest =>
      rw [ByteString.literal_cons, numSuffixB_cons, literal_takeWhile_eq,
        literal_dropWhile_eq, rfcDigits1_literal, rfcExpTail_literal, rfcExp_literal]
      rfl

theorem rfcBody_literal (l : List UInt8) :
    numLexB.numBodyB (ByteString.literal l) = rfcBody l := by
  cases l with
  | nil => rfl
  | cons b rest =>
      rw [ByteString.literal_cons, numLexB.numBodyB_cons, rfcSuffix_literal,
        literal_dropWhile_eq, rfcSuffix_literal]
      rfl

theorem rfcLex_literal (l : List UInt8) :
    numLexB (ByteString.literal l) = rfcLex l := by
  cases l with
  | nil => rfl
  | cons b rest =>
      rw [ByteString.literal_cons, numLexB_cons, rfcBody_literal]
      rw [← ByteString.literal_cons, rfcBody_literal]
      rfl

/-! ### Index helpers -/

theorem getD_eq_getElem {l : List UInt8} {i : Nat} (h : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem getD_cons_succ (b : UInt8) (l : List UInt8) (t : Nat) :
    (b :: l).getD (t + 1) 0 = l.getD t 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

theorem getD_of_drop_cons {p : List UInt8} {i : Nat} {b : UInt8} {l : List UInt8}
    (h : p.drop i = b :: l) : p.getD i 0 = b := by
  rw [List.getD_eq_getElem?_getD]
  have h1 : (p.drop i)[0]? = some b := by rw [h]; rfl
  rw [List.getElem?_drop] at h1
  rw [show i + 0 = i from rfl] at h1
  rw [h1]
  rfl

theorem drop_succ_of_drop_cons {p : List UInt8} {i : Nat} {b : UInt8} {l : List UInt8}
    (h : p.drop i = b :: l) : p.drop (i + 1) = l := by
  have h1 : p.drop (i + 1) = (p.drop i).drop 1 := by rw [List.drop_drop]
  rw [h1, h]
  rfl

theorem lt_length_of_drop_cons {p : List UInt8} {i : Nat} {b : UInt8} {l : List UInt8}
    (h : p.drop i = b :: l) : i < p.length := by
  rcases Nat.lt_or_ge i p.length with hlt | hge
  · exact hlt
  · rw [List.drop_eq_nil_of_le hge] at h
    exact absurd h (by simp)

theorem getD_drop_eq (l : List UInt8) (i t : Nat) :
    (l.drop i).getD t 0 = l.getD (i + t) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem takeWhile_length_le (l : List UInt8) :
    (l.takeWhile IsDigitB).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons b rest ih =>
      rw [List.takeWhile_cons]
      split
      · rw [List.length_cons, List.length_cons]; omega
      · rw [List.length_nil]; omega

/-! ### Skip helpers -/

theorem skipDigits_eq_self_of_ge {p : List UInt8} {f : Nat} :
    ∀ {i : Nat}, p.length ≤ i → skipDigits p f i = i := by
  induction f with
  | zero => intro i _; rfl
  | succ f ih =>
      intro i h
      simp only [skipDigits]
      split
      · rename_i hi; omega
      · rfl

theorem skipDigits_eq_add_takeWhile {p : List UInt8} :
    ∀ (f i : Nat), i ≤ p.length → p.length ≤ i + f →
      skipDigits p f i = i + ((p.drop i).takeWhile IsDigitB).length := by
  intro f
  induction f with
  | zero =>
      intro i hi hf
      have hlen : p.length ≤ i := by omega
      have he : i = p.length := by omega
      rw [skipDigits_eq_self_of_ge (f := 0) (i := i) hlen, he, List.drop_length]
      simp
  | succ f ih =>
      intro i hi hf
      by_cases hlt : i < p.length
      · have hd : p.drop i = p[i] :: p.drop (i + 1) := List.drop_eq_getElem_cons hlt
        simp only [skipDigits]
        rw [dif_pos hlt]
        by_cases hdig : IsDigitB p[i] = true
        · rw [if_pos hdig]
          rw [ih (i + 1) (by omega) (by omega), hd, List.takeWhile_cons, if_pos hdig,
            List.length_cons]
          omega
        · rw [if_neg hdig, hd, List.takeWhile_cons, if_neg hdig]
          simp
      · have hge : p.length ≤ i := by omega
        have he : i = p.length := by omega
        rw [skipDigits_eq_self_of_ge (f := f + 1) (i := i) hge, he, List.drop_length]
        simp

theorem drop_skipDigits {p : List UInt8} :
    ∀ (f i : Nat), i ≤ p.length → p.length ≤ i + f →
      p.drop (skipDigits p f i) = (p.drop i).dropWhile IsDigitB := by
  intro f
  induction f with
  | zero =>
      intro i hi hf
      have hge : p.length ≤ i := by omega
      have he : i = p.length := by omega
      rw [skipDigits_eq_self_of_ge (f := 0) (i := i) hge, he, List.drop_length]
      simp
  | succ f ih =>
      intro i hi hf
      by_cases hlt : i < p.length
      · have hd : p.drop i = p[i] :: p.drop (i + 1) := List.drop_eq_getElem_cons hlt
        simp only [skipDigits]
        rw [dif_pos hlt]
        by_cases hdig : IsDigitB p[i] = true
        · rw [if_pos hdig, ih (i + 1) (by omega) (by omega), hd, List.dropWhile_cons,
            if_pos hdig]
        · rw [if_neg hdig, hd, List.dropWhile_cons, if_neg hdig]
      · have hge : p.length ≤ i := by omega
        have he : i = p.length := by omega
        rw [skipDigits_eq_self_of_ge (f := f + 1) (i := i) hge, he, List.drop_length]
        simp

theorem drop_skipDigits' {p : List UInt8} {i : Nat} (hi : i ≤ p.length) :
    p.drop (skipDigits p (p.length + 1) i) = (p.drop i).dropWhile IsDigitB :=
  drop_skipDigits (f := p.length + 1) (i := i) hi (by omega)

theorem skipDigits_le_length {p : List UInt8} {f : Nat} :
    ∀ {i : Nat}, i ≤ p.length → skipDigits p f i ≤ p.length := by
  induction f with
  | zero => intro i hi; exact hi
  | succ f ih =>
      intro i hi
      simp only [skipDigits]
      by_cases hlt : i < p.length
      · rw [dif_pos hlt]
        by_cases hd : IsDigitB p[i] = true
        · rw [if_pos hd]; exact ih (by omega)
        · rw [if_neg hd]; exact hi
      · rw [dif_neg hlt]; exact hi

theorem takeWhile_eq_self_of_all {l : List UInt8} (h : ∀ b ∈ l, IsDigitB b = true) :
    l.takeWhile IsDigitB = l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
      rw [List.takeWhile_cons, if_pos (h b List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

theorem all_of_takeWhile_eq_self {l : List UInt8} (h : l.takeWhile IsDigitB = l) :
    ∀ b ∈ l, IsDigitB b = true := by
  induction l with
  | nil => intro b hb; simp at hb
  | cons b rest ih =>
      cases hv : IsDigitB b
      · have h' : (b :: rest).takeWhile IsDigitB = [] := by
          rw [List.takeWhile_cons, if_neg (by rw [hv]; simp)]
        rw [h'] at h
        exact absurd h (by simp)
      · have h' : (b :: rest).takeWhile IsDigitB = b :: rest.takeWhile IsDigitB := by
          rw [List.takeWhile_cons, if_pos hv]
        rw [h'] at h
        have hrest : rest.takeWhile IsDigitB = rest := by
          simpa using congrArg List.tail h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv
        · exact ih hrest x hx'

theorem takeWhile_eq_self_of_length {l : List UInt8}
    (h : (l.takeWhile IsDigitB).length = l.length) : l.takeWhile IsDigitB = l := by
  have hsplit := List.takeWhile_append_dropWhile (l := l) (p := IsDigitB)
  have hlen : (l.dropWhile IsDigitB).length = 0 := by
    have := congrArg List.length hsplit
    rw [List.length_append, h] at this
    omega
  have hnil : l.dropWhile IsDigitB = [] := List.eq_nil_of_length_eq_zero hlen
  rw [hnil, List.append_nil] at hsplit
  exact hsplit

theorem skipDigits_eq_length_iff' {p : List UInt8} {i : Nat} (hi : i ≤ p.length) :
    skipDigits p (p.length + 1) i = p.length ↔
      ∀ b ∈ p.drop i, IsDigitB b = true := by
  have hsum := skipDigits_eq_add_takeWhile (p := p) (f := p.length + 1) (i := i) hi
    (by omega)
  have hdrop : (p.drop i).length = p.length - i := List.length_drop
  constructor
  · intro h
    have hlen : ((p.drop i).takeWhile IsDigitB).length = (p.drop i).length := by
      rw [h] at hsum
      rw [hdrop]
      omega
    exact all_of_takeWhile_eq_self (takeWhile_eq_self_of_length hlen)
  · intro h
    have heq : (p.drop i).takeWhile IsDigitB = p.drop i := takeWhile_eq_self_of_all h
    rw [hsum, heq, hdrop]
    omega


theorem rfcAllDigits_iff (l : List UInt8) :
    rfcAllDigits l = true ↔ ∀ b ∈ l, IsDigitB b = true := by
  induction l with
  | nil => simp [rfcAllDigits]
  | cons b rest ih =>
      rw [rfcAllDigits, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h1
        · exact h2 x hx'
      · intro h
        exact ⟨h b List.mem_cons_self,
          fun x hx => h x (List.mem_cons_of_mem b hx)⟩

theorem rfcDigits1_iff (l : List UInt8) :
    rfcDigits1 l = true ↔ l ≠ [] ∧ ∀ b ∈ l, IsDigitB b = true := by
  cases l with
  | nil => simp [rfcDigits1]
  | cons b rest =>
      rw [rfcDigits1, Bool.and_eq_true, rfcAllDigits_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by simp, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h1
          · exact h2 x hx'⟩
      · rintro ⟨-, h⟩
        exact ⟨h b List.mem_cons_self,
          fun x hx => h x (List.mem_cons_of_mem b hx)⟩

theorem rfcAllDigits_takeWhile (l : List UInt8) :
    rfcAllDigits (l.takeWhile IsDigitB) = true := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
      rw [List.takeWhile_cons]
      by_cases hb : IsDigitB b = true
      · rw [if_pos hb, rfcAllDigits, hb, Bool.true_and]; exact ih
      · rw [if_neg hb]; rfl

theorem rfcDigits1_takeWhile_iff (l : List UInt8) :
    rfcDigits1 (l.takeWhile IsDigitB) = true ↔ l ≠ [] ∧ IsDigitB (l.getD 0 0) = true := by
  cases l with
  | nil => simp [rfcDigits1]
  | cons b rest =>
      rw [List.takeWhile_cons]
      by_cases hb : IsDigitB b = true
      · rw [if_pos hb, rfcDigits1, Bool.and_eq_true, hb, rfcAllDigits_takeWhile]
        simp [hb]
      · rw [if_neg hb, rfcDigits1]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨-, h⟩
          exact False.elim (hb (by simpa using h))

theorem allDigitsB_literal_iff (l : List UInt8) :
    allDigitsB (ByteString.literal l) = true ↔ ∀ b ∈ l, IsDigitB b = true := by
  rw [rfcAllDigits_literal]
  exact rfcAllDigits_iff l

theorem skipDigits_eq_length_iff {p : List UInt8} {f i : Nat} (hi : i ≤ p.length)
    (hf : p.length ≤ i + f) :
    skipDigits p f i = p.length ↔
      allDigitsB (ByteString.literal (p.drop i)) = true := by
  rw [allDigitsB_literal_iff]
  have hsum := skipDigits_eq_add_takeWhile (f := f) (i := i) hi hf
  have hdrop : (p.drop i).length = p.length - i := List.length_drop
  constructor
  · intro h
    have hlen : ((p.drop i).takeWhile IsDigitB).length = (p.drop i).length := by
      rw [h] at hsum
      rw [hdrop]
      omega
    exact all_of_takeWhile_eq_self (takeWhile_eq_self_of_length hlen)
  · intro h
    have heq : (p.drop i).takeWhile IsDigitB = p.drop i := takeWhile_eq_self_of_all h
    rw [hsum, heq, hdrop]
    omega

theorem IsDigitB_iff_toNat {b : UInt8} :
    IsDigitB b = true ↔ 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
  unfold IsDigitB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    UInt8.le_iff_toNat_le]
  rw [show (0x30 : UInt8).toNat = 0x30 from rfl, show (0x39 : UInt8).toNat = 0x39 from rfl]

theorem IsDigitB_iff_toNat_ne_zero {b : UInt8} (h : b ≠ 0x30) :
    IsDigitB b = true ↔ 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
  rw [IsDigitB_iff_toNat]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_or_ge 0x30 b.toNat with hlt | hge
    · omega
    · have hb : b = 0x30 := by
        apply UInt8.toNat_inj.mp
        rw [show (0x30 : UInt8).toNat = 0x30 from rfl]
        omega
      exact absurd hb h
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-! ### The exponent body -/


def expDigitsBody (p : List UInt8) (j : Nat) : Option Nat :=
  if decide (j < p.length) && IsDigitB (p.getD j 0) then
    (let k := skipDigits p (p.length + 1) j
     if k = p.length then none else some k)
  else some j

def expSignBody (p : List UInt8) (j : Nat) : Option Nat :=
  let j1 := if decide (j < p.length) &&
      (decide (p.getD j 0 = 0x2B) || decide (p.getD j 0 = 0x2D)) then j + 1 else j
  expDigitsBody p j1

def dotBody (p : List UInt8) (j : Nat) : Option Nat :=
  if decide (j < p.length) && IsDigitB (p.getD j 0) then
    numExp p (skipDigits p (p.length + 1) j)
  else some j

def numBodyFrom (p : List UInt8) (i0 : Nat) : Option Nat :=
  let n := p.length
  let b0 := p.getD i0 0
  if decide (i0 ≥ n) then some i0
  else if b0 = 0x30 then numTail p (i0 + 1)
  else if IsDigitB b0 then numTail p (skipDigits p (n + 1) (i0 + 1))
  else some i0

theorem numExp_eq (p : List UInt8) (i : Nat) :
    numExp p i =
      (if decide (i < p.length) &&
          (decide (p.getD i 0 = 0x65) || decide (p.getD i 0 = 0x45)) then
        expSignBody p (i + 1)
       else if i = p.length then none else some i) := by
  unfold numExp expSignBody expDigitsBody
  rfl

theorem numTail_eq (p : List UInt8) (i : Nat) :
    numTail p i =
      (if decide (i < p.length) && decide (p.getD i 0 = 0x2E) then dotBody p (i + 1)
       else numExp p i) := by
  unfold numTail dotBody
  rfl

theorem numGrammar_eq (p : List UInt8) :
    numGrammar p = numBodyFrom p
      (if decide (0 < p.length) && decide (p.getD 0 0 = 0x2D) then 1 else 0) := by
  rfl

/-! ### The exponent digit run -/

theorem expDigits_none_iff {p : List UInt8} {j : Nat} (hj : j ≤ p.length) :
    ((if decide (j < p.length) && IsDigitB (p.getD j 0) then
        skipDigits p (p.length + 1) j = p.length else False) ↔
      rfcDigits1 (p.drop j) = true) := by
  cases hd : p.drop j with
  | nil =>
      have hj' : decide (j < p.length) = false := by
        rw [decide_eq_false_iff_not]
        have := List.drop_eq_nil_iff.mp hd
        omega
      rw [hj']
      simp [rfcDigits1]
  | cons c l =>
      have hlt : j < p.length := lt_length_of_drop_cons hd
      have hc : p.getD j 0 = c := getD_of_drop_cons hd
      by_cases hdig : IsDigitB c = true
      · have hcond : (decide (j < p.length) && IsDigitB (p.getD j 0)) = true := by
          rw [decide_eq_true_eq.mpr hlt, hc, hdig]; rfl
        rw [hcond]
        simp only [if_true]
        rw [rfcDigits1, Bool.and_eq_true]
        constructor
        · intro h
          refine ⟨hdig, ?_⟩
          have hall := (skipDigits_eq_length_iff' (p := p) (i := j) hj).mp h
          rw [hd] at hall
          exact (rfcAllDigits_iff l).mpr (fun x hx => hall x (List.mem_cons_of_mem c hx))
        · rintro ⟨-, h⟩
          apply (skipDigits_eq_length_iff' (p := p) (i := j) hj).mpr
          rw [hd]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hdig
          · exact (rfcAllDigits_iff l).mp h x hx'
      · have hdig' : IsDigitB c = false := by
          cases hv : IsDigitB c
          · rfl
          · exact absurd hv hdig
        have hcond : (decide (j < p.length) && IsDigitB (p.getD j 0)) = false := by
          rw [decide_eq_true_eq.mpr hlt, hc, hdig']; rfl
        rw [hcond]
        have hfalse : rfcDigits1 (c :: l) = false := by rw [rfcDigits1, hdig']; rfl
        rw [hfalse]
        simp

theorem expDigitsBody_none_iff {p : List UInt8} {j : Nat} (hj : j ≤ p.length) :
    expDigitsBody p j = none ↔ rfcDigits1 (p.drop j) = true := by
  unfold expDigitsBody
  by_cases hc : (decide (j < p.length) && IsDigitB (p.getD j 0)) = true
  · rw [if_pos hc]
    have e := expDigits_none_iff (p := p) (j := j) hj
    rw [hc] at e
    simp only [if_true] at e
    constructor
    · intro h
      by_cases hk : skipDigits p (p.length + 1) j = p.length
      · exact e.mp hk
      · rw [if_neg hk] at h; exact absurd h (by simp)
    · intro h
      exact if_pos (e.mpr h)
  · have hcf : (decide (j < p.length) && IsDigitB (p.getD j 0)) = false := by
      cases hv : (decide (j < p.length) && IsDigitB (p.getD j 0))
      · rfl
      · exact absurd hv hc
    rw [if_neg hc]
    have e := expDigits_none_iff (p := p) (j := j) hj
    rw [hcf] at e
    simp only [Bool.false_eq_true, if_false] at e
    exact ⟨fun h => absurd h (by simp), fun h => absurd (e.mpr h) (by simp)⟩

theorem expSignBody_none_iff {p : List UInt8} {j : Nat} (hj : j ≤ p.length) :
    expSignBody p j = none ↔ rfcExp (p.drop j) = true := by
  cases hd : p.drop j with
  | nil =>
      have hge : p.length ≤ j := List.drop_eq_nil_iff.mp hd
      have h0 : decide (j < p.length) = false := by
        rw [decide_eq_false_iff_not]; omega
      have hfalse : (decide (j < p.length) &&
          (decide (p.getD j 0 = 0x2B) || decide (p.getD j 0 = 0x2D))) = false := by
        rw [h0]; simp
      have hsp : expSignBody p j = expDigitsBody p j := by
        unfold expSignBody
        rw [hfalse]
        simp
      rw [hsp, expDigitsBody_none_iff (by omega), hd]
      rfl
  | cons c l =>
      have hlt : j < p.length := lt_length_of_drop_cons hd
      have hc : p.getD j 0 = c := getD_of_drop_cons hd
      have htail : p.drop (j + 1) = l := drop_succ_of_drop_cons hd
      by_cases hs : c = 0x2B ∨ c = 0x2D
      · have hcond : (decide (j < p.length) &&
            (decide (p.getD j 0 = 0x2B) || decide (p.getD j 0 = 0x2D))) = true := by
          rw [decide_eq_true_eq.mpr hlt, hc]
          rcases hs with rfl | rfl <;> rfl
        have hsp : expSignBody p j = expDigitsBody p (j + 1) := by
          unfold expSignBody
          rw [hcond]
          rfl
        rw [hsp, rfcExp, if_pos hs]
        rw [expDigitsBody_none_iff (by omega), htail]
      · have hcond : (decide (j < p.length) &&
            (decide (p.getD j 0 = 0x2B) || decide (p.getD j 0 = 0x2D))) = false := by
          rw [decide_eq_true_eq.mpr hlt, hc]
          have h1 : decide (c = 0x2B) = false := by
            rw [decide_eq_false_iff_not]; intro h; exact hs (Or.inl h)
          have h2 : decide (c = 0x2D) = false := by
            rw [decide_eq_false_iff_not]; intro h; exact hs (Or.inr h)
          rw [h1, h2]; rfl
        have hsp : expSignBody p j = expDigitsBody p j := by
          unfold expSignBody
          rw [hcond]
          rfl
        rw [hsp, rfcExp, if_neg hs]
        rw [expDigitsBody_none_iff hj, hd]

theorem numExp_none_iff {p : List UInt8} {i : Nat} (hi : i ≤ p.length) :
    numExp p i = none ↔ rfcExpTail (p.drop i) = true := by
  cases hd : p.drop i with
  | nil =>
      have he : i = p.length := by
        have := List.drop_eq_nil_iff.mp hd
        omega
      subst he
      rw [numExp_eq]
      simp [rfcExpTail]
  | cons b l =>
      have hlt : i < p.length := lt_length_of_drop_cons hd
      have hb : p.getD i 0 = b := getD_of_drop_cons hd
      have htail : p.drop (i + 1) = l := drop_succ_of_drop_cons hd
      by_cases hbe : b = 0x65 ∨ b = 0x45
      · have hcond : (decide (i < p.length) &&
            (decide (p.getD i 0 = 0x65) || decide (p.getD i 0 = 0x45))) = true := by
          rw [decide_eq_true_eq.mpr hlt, hb]
          rcases hbe with rfl | rfl <;> rfl
        rw [numExp_eq, hcond]
        simp only [if_true]
        rw [rfcExpTail]
        have hbt : (decide (b = 0x65) || decide (b = 0x45)) = true := by
          rcases hbe with rfl | rfl <;> rfl
        rw [hbt]
        rw [if_pos rfl]
        rw [expSignBody_none_iff (by omega)]
        rw [← htail]
      · have hcond : (decide (i < p.length) &&
            (decide (p.getD i 0 = 0x65) || decide (p.getD i 0 = 0x45))) = false := by
          rw [decide_eq_true_eq.mpr hlt, hb]
          have h1 : decide (b = 0x65) = false := by
            rw [decide_eq_false_iff_not]; intro h; exact hbe (Or.inl h)
          have h2 : decide (b = 0x45) = false := by
            rw [decide_eq_false_iff_not]; intro h; exact hbe (Or.inr h)
          rw [h1, h2]; rfl
        rw [numExp_eq, hcond]
        simp only [Bool.false_eq_true, if_false]
        rw [if_neg (by omega : ¬ i = p.length)]
        rw [rfcExpTail]
        have hbt : (decide (b = 0x65) || decide (b = 0x45)) = false := by
          rw [Bool.or_eq_false_iff]
          refine ⟨?_, ?_⟩
          · rw [decide_eq_false_iff_not]; intro h; exact hbe (Or.inl h)
          · rw [decide_eq_false_iff_not]; intro h; exact hbe (Or.inr h)
        rw [hbt]
        simp

theorem numExp_none_iff_expTailB {p : List UInt8} {i : Nat} (hi : i ≤ p.length) :
    numExp p i = none ↔ expTailB (ByteString.literal (p.drop i)) = true := by
  rw [rfcExpTail_literal]
  exact numExp_none_iff hi

/-! ### The fraction tail -/

theorem dotBody_none_iff {p : List UInt8} {j : Nat} (hj : j ≤ p.length) :
    dotBody p j = none ↔
      (rfcDigits1 ((p.drop j).takeWhile IsDigitB) &&
        rfcExpTail ((p.drop j).dropWhile IsDigitB)) = true := by
  cases hd : p.drop j with
  | nil =>
      have h0 : decide (j < p.length) = false := by
        rw [decide_eq_false_iff_not]
        have := List.drop_eq_nil_iff.mp hd
        omega
      have hfalse : (decide (j < p.length) && IsDigitB (p.getD j 0)) = false := by
        rw [h0]; simp
      unfold dotBody
      rw [hfalse]
      have hd1 : rfcDigits1 (([].takeWhile IsDigitB)) = false := rfl
      have hd2 : rfcExpTail (([].dropWhile IsDigitB)) = true := rfl
      rw [hd1, hd2]
      simp
  | cons c l =>
      have hlt : j < p.length := lt_length_of_drop_cons hd
      have hc : p.getD j 0 = c := getD_of_drop_cons hd
      by_cases hdig : IsDigitB c = true
      · have hcond : (decide (j < p.length) && IsDigitB (p.getD j 0)) = true := by
          rw [decide_eq_true_eq.mpr hlt, hc, hdig]; rfl
        unfold dotBody
        rw [hcond]
        simp only [if_true]
        have hk := skipDigits_le_length (p := p) (f := p.length + 1) (i := j) hj
        rw [numExp_none_iff hk]
        rw [drop_skipDigits' hj, hd]
        have hdigits : rfcDigits1 ((c :: l).takeWhile IsDigitB) = true := by
          rw [List.takeWhile_cons, if_pos hdig, rfcDigits1, Bool.and_eq_true]
          exact ⟨hdig, rfcAllDigits_takeWhile l⟩
        rw [hdigits, Bool.true_and]
      · have hdig' : IsDigitB c = false := by
          cases hv : IsDigitB c
          · rfl
          · exact absurd hv hdig
        have hcond : (decide (j < p.length) && IsDigitB (p.getD j 0)) = false := by
          rw [decide_eq_true_eq.mpr hlt, hc, hdig']; rfl
        unfold dotBody
        rw [hcond]
        have hdigits : rfcDigits1 ((c :: l).takeWhile IsDigitB) = false := by
          rw [List.takeWhile_cons, if_neg (by rw [hdig']; simp)]
          simp [rfcDigits1]
        rw [hdigits]
        simp

theorem numTail_none_iff_rfcSuffix {p : List UInt8} {i : Nat} (hi : i ≤ p.length) :
    numTail p i = none ↔ rfcSuffix (p.drop i) = true := by
  cases hd : p.drop i with
  | nil =>
      have he : i = p.length := by
        have := List.drop_eq_nil_iff.mp hd
        omega
      have h0 : decide (i < p.length) = false := by
        rw [decide_eq_false_iff_not]; omega
      have hcond : (decide (i < p.length) && decide (p.getD i 0 = 0x2E)) = false := by
        rw [h0]; simp
      rw [numTail_eq, hcond]
      simp only [Bool.false_eq_true, if_false]
      rw [rfcSuffix]
      have := numExp_none_iff (p := p) (i := i) hi
      rw [hd] at this
      simpa [rfcExpTail] using this
  | cons b l =>
      have hlt : i < p.length := lt_length_of_drop_cons hd
      have hb : p.getD i 0 = b := getD_of_drop_cons hd
      have htail : p.drop (i + 1) = l := drop_succ_of_drop_cons hd
      by_cases hdot : b = 0x2E
      · have hcond : (decide (i < p.length) && decide (p.getD i 0 = 0x2E)) = true := by
          rw [decide_eq_true_eq.mpr hlt, hb, hdot]; rfl
        rw [numTail_eq, hcond]
        simp only [if_true]
        rw [rfcSuffix]
        have hbd : decide (b = 0x2E) = true := by rw [decide_eq_true_eq]; exact hdot
        rw [hbd]
        simp only [if_true]
        have := dotBody_none_iff (p := p) (j := i + 1) (by omega)
        rw [← htail]
        exact this
      · have hcond : (decide (i < p.length) && decide (p.getD i 0 = 0x2E)) = false := by
          rw [decide_eq_true_eq.mpr hlt, hb]
          have : decide (b = 0x2E) = false := by rw [decide_eq_false_iff_not]; exact hdot
          rw [this]; rfl
        rw [numTail_eq, hcond]
        simp only [Bool.false_eq_true, if_false]
        have hsu : rfcSuffix (b :: l) = rfcExpTail (b :: l) := by
          simp only [rfcSuffix, rfcExpTail]
          rw [show decide (b = 0x2E) = false from by rw [decide_eq_false_iff_not]; exact hdot]
          simp
        rw [hsu]
        simpa [hd] using numExp_none_iff hi

theorem numTail_none_iff_numSuffixB {p : List UInt8} {i : Nat} (hi : i ≤ p.length) :
    numTail p i = none ↔ numSuffixB (ByteString.literal (p.drop i)) = true := by
  rw [rfcSuffix_literal]
  exact numTail_none_iff_rfcSuffix hi

/-! ### The body -/

theorem numBodyFrom_none_iff {p : List UInt8} {i0 : Nat} (hi : i0 ≤ p.length) :
    numBodyFrom p i0 = none ↔ rfcBody (p.drop i0) = true := by
  cases hd : p.drop i0 with
  | nil =>
      have hge : p.length ≤ i0 := List.drop_eq_nil_iff.mp hd
      have he : i0 = p.length := by omega
      have hcond : decide (i0 ≥ p.length) = true := by
        rw [decide_eq_true_eq]; omega
      dsimp only [numBodyFrom]
      rw [hcond]
      simp [rfcBody]
  | cons b l =>
      have hlt : i0 < p.length := lt_length_of_drop_cons hd
      have hb : p.getD i0 0 = b := getD_of_drop_cons hd
      have htail : p.drop (i0 + 1) = l := drop_succ_of_drop_cons hd
      have hcond : decide (i0 ≥ p.length) = false := by
        rw [decide_eq_false_iff_not]; omega
      dsimp only [numBodyFrom]
      rw [hcond]
      simp only [Bool.false_eq_true, if_false]
      rw [hb]
      rw [rfcBody]
      by_cases hzero : b = 0x30
      · rw [if_pos hzero]
        have hb0 : decide (b = 0x30) = true := by rw [decide_eq_true_eq]; exact hzero
        rw [hb0]
        simp only [if_true]
        have := numTail_none_iff_rfcSuffix (p := p) (i := i0 + 1) (by omega)
        rw [← htail]
        exact this
      · have hb0 : decide (b = 0x30) = false := by
          rw [decide_eq_false_iff_not]; exact hzero
        rw [hb0]
        simp only [Bool.false_eq_true, if_false]
        by_cases hdig : IsDigitB b = true
        · have hd25 : 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 :=
            (IsDigitB_iff_toNat_ne_zero hzero).mp hdig
          rw [if_neg hzero, if_pos hdig, if_pos hd25]
          have hk := skipDigits_le_length (p := p) (f := p.length + 1) (i := i0 + 1) (by omega)
          have h1 := numTail_none_iff_rfcSuffix (p := p)
            (i := skipDigits p (p.length + 1) (i0 + 1)) hk
          rw [h1, drop_skipDigits' (p := p) (i := i0 + 1) (by omega), htail]
        · have hd25 : ¬ (0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39) := by
            intro h
            exact hdig ((IsDigitB_iff_toNat_ne_zero hzero).mpr h)
          rw [if_neg hzero, if_neg hdig, if_neg hd25]
          simp

theorem numBody_none_iff {p : List UInt8} {i : Nat} (hi : i < p.length) :
    (if p.getD i 0 = 0x30 then numTail p (i + 1)
     else if IsDigitB (p.getD i 0) then
       numTail p (skipDigits p (p.length + 1) (i + 1))
     else some i) = none
      ↔ numLexB.numBodyB (ByteString.literal (p.drop i)) = true := by
  rw [rfcBody_literal]
  have h := numBodyFrom_none_iff (p := p) (i0 := i) (Nat.le_of_lt hi)
  dsimp only [numBodyFrom] at h
  rw [show decide (i ≥ p.length) = false from by
    rw [decide_eq_false_iff_not]; omega] at h
  simp only [Bool.false_eq_true, if_false] at h
  exact h

theorem numGrammar_none_iff_rfcLex (p : List UInt8) :
    numGrammar p = none ↔ rfcLex p = true := by
  cases p with
  | nil =>
      have : numGrammar [] = some 0 := by decide
      rw [this]
      simp [rfcLex, rfcBody]
  | cons b rest =>
      rw [numGrammar_eq]
      by_cases hminus : decide (b = 0x2D) = true
      · have hb : b = 0x2D := decide_eq_true_eq.mp hminus
        have hi0 : (if decide (0 < (b :: rest).length) &&
              decide ((b :: rest).getD 0 0 = 0x2D) then 1 else 0) = 1 := by
          have hlen : decide (0 < (b :: rest).length) = true := by
            rw [decide_eq_true_eq]; simp
          have hget : (b :: rest).getD 0 0 = 0x2D := by rw [hb]; rfl
          rw [hlen, hget]; simp
        rw [hi0, rfcLex, if_pos hminus]
        have h := numBodyFrom_none_iff (p := b :: rest) (i0 := 1) (by simp)
        simpa using h
      · have hb : b ≠ 0x2D := by
          intro h; exact hminus (by rw [h]; rfl)
        have hi0 : (if decide (0 < (b :: rest).length) &&
              decide ((b :: rest).getD 0 0 = 0x2D) then 1 else 0) = 0 := by
          have hlen : decide (0 < (b :: rest).length) = true := by
            rw [decide_eq_true_eq]; simp
          have hget : (b :: rest).getD 0 0 = b := rfl
          have hneg : decide (b = 0x2D) = false := by
            rw [decide_eq_false_iff_not]; exact hb
          rw [hlen, hget, hneg]; rfl
        rw [hi0, rfcLex, if_neg hminus]
        have h := numBodyFrom_none_iff (p := b :: rest) (i0 := 0) (by simp)
        simpa using h

theorem numGrammar_none_iff_numLexB (p : List UInt8) :
    numGrammar p = none ↔ numLexB (ByteString.literal p) = true := by
  rw [rfcLex_literal]
  exact numGrammar_none_iff_rfcLex p

theorem numGrammar_none_iff_rfcNumber (p : List UInt8) :
    numGrammar p = none ↔ RfcNumber (ByteString.literal p) := by
  rw [numGrammar_none_iff_numLexB, numLexB_iff]

theorem numGrammar_not_none_of_numLexB_false {p : List UInt8}
    (h : numLexB (ByteString.literal p) = false) : numGrammar p ≠ none := by
  intro hn
  have htrue := (numGrammar_none_iff_numLexB p).mp hn
  rw [h] at htrue
  exact absurd htrue (by simp)

theorem numGrammar_some_of_numLexB_false {p : List UInt8}
    (h : numLexB (ByteString.literal p) = false) :
    ∃ ei : Nat, numGrammar p = some ei := by
  cases hv : numGrammar p with
  | none => exact absurd hv (numGrammar_not_none_of_numLexB_false h)
  | some ei => exact ⟨ei, rfl⟩

/-! ### Constituents and the scalar run -/

theorem numConstituent_of_digit {b : UInt8} (h : IsDigitB b = true) :
    NumConstituent b = true := by
  unfold NumConstituent
  rw [h]
  rfl

theorem numConstituent_ne_quote {b : UInt8} (h : NumConstituent b = true) : b ≠ 0x22 := by
  intro hb
  rw [hb] at h
  exact absurd h (by decide)

theorem numConstituent_delim_false {b : UInt8} (h : NumConstituent b = true) :
    IsDelimB b = false := by
  by_cases h1 : b = 0x2C <;> by_cases h2 : b = 0x3A <;> by_cases h3 : b = 0x7B <;>
    by_cases h4 : b = 0x7D <;> by_cases h5 : b = 0x5B <;> by_cases h6 : b = 0x5D <;>
    simp [IsDelimB, h1, h2, h3, h4, h5, h6, NumConstituent, IsDigitB] at h ⊢

theorem numConstituent_space_false {b : UInt8} (h : NumConstituent b = true) :
    IsSpaceB b = false := by
  by_cases h1 : b = 0x20 <;> by_cases h2 : b = 0x09 <;> by_cases h3 : b = 0x0A <;>
    by_cases h4 : b = 0x0D <;>
    simp [IsSpaceB, h1, h2, h3, h4, NumConstituent, IsDigitB] at h ⊢

theorem numConstituent_quote_false {b : UInt8} (h : NumConstituent b = true) :
    IsQuoteB b = false := by
  by_cases h1 : b = 0x22
  · rw [h1] at h
    simp [NumConstituent, IsDigitB] at h
  · simp [IsQuoteB, h1]

theorem append_constituent {a b : Bytes}
    (ha : ∀ x ∈ a, NumConstituent x = true) (hb : ∀ x ∈ b, NumConstituent x = true) :
    ∀ x ∈ a ++ b, NumConstituent x = true := by
  intro x hx
  rw [ByteString.mem_def, ByteString.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ha x (by rwa [ByteString.mem_def])
  · exact hb x (by rwa [ByteString.mem_def])

theorem cons_constituent {a : UInt8} {b : Bytes} (ha : NumConstituent a = true)
    (hb : ∀ x ∈ b, NumConstituent x = true) : ∀ x ∈ a +: b, NumConstituent x = true := by
  intro x hx
  rw [ByteString.mem_def, ByteString.toList_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ha
  · exact hb x (by rwa [ByteString.mem_def])

theorem digits_constituent {bs : Bytes} (h : Digits bs) :
    ∀ b ∈ bs, NumConstituent b = true := by
  induction h with
  | one hb =>
      intro b hbm
      rw [ByteString.mem_singleton] at hbm
      subst hbm
      exact numConstituent_of_digit hb
  | more hb hr ih =>
      intro b hbm
      rw [ByteString.mem_cons] at hbm
      rcases hbm with rfl | hbm
      · exact numConstituent_of_digit hb
      · exact ih b hbm

theorem digits0_constituent {bs : Bytes} (h : Digits0 bs) :
    ∀ b ∈ bs, NumConstituent b = true := by
  induction h with
  | nil =>
      intro b hbm
      rw [ByteString.mem_def, ByteString.toList_empty] at hbm
      exact absurd hbm (by simp)
  | more hb hr ih =>
      intro b hbm
      rw [ByteString.mem_cons] at hbm
      rcases hbm with rfl | hbm
      · exact numConstituent_of_digit hb
      · exact ih b hbm

theorem intPart_constituent {bs : Bytes} (h : IntPart bs) :
    ∀ b ∈ bs, NumConstituent b = true := by
  cases h with
  | zero =>
      intro b hbm
      rw [ByteString.mem_singleton] at hbm
      subst hbm
      exact numConstituent_of_digit (by decide)
  | lead h1 h2 hr =>
      intro b hbm
      rw [ByteString.mem_cons] at hbm
      rcases hbm with rfl | hbm
      · have h1' : 0x31 ≤ b.toNat := by
          have := UInt8.le_iff_toNat_le.mp h1
          rwa [show (0x31 : UInt8).toNat = 0x31 from rfl] at this
        have h2' : b.toNat ≤ 0x39 := by
          have := UInt8.le_iff_toNat_le.mp h2
          rwa [show (0x39 : UInt8).toNat = 0x39 from rfl] at this
        exact numConstituent_of_digit (IsDigitB_iff_toNat.mpr ⟨by omega, h2'⟩)
      · exact digits0_constituent hr b hbm

theorem sign_constituent {s : Bytes}
    (hs : s = empty ∨ s = (0x2B +: empty) ∨ s = (0x2D +: empty)) :
    ∀ x ∈ s, NumConstituent x = true := by
  rcases hs with rfl | rfl | rfl
  · intro x hx
    rw [ByteString.mem_def, ByteString.toList_empty] at hx
    exact absurd hx (by simp)
  · intro x hx
    rw [ByteString.mem_singleton] at hx
    subst hx
    decide
  · intro x hx
    rw [ByteString.mem_singleton] at hx
    subst hx
    decide

theorem expPart_constituent {es : Bytes} (h : ExpPart es) :
    ∀ x ∈ es, NumConstituent x = true := by
  cases h with
  | mk he hs hd =>
      exact cons_constituent (by rcases he with rfl | rfl <;> decide)
        (append_constituent (sign_constituent hs) (digits_constituent hd))

theorem numBody_constituent {bs : Bytes} (h : NumBody bs) :
    ∀ x ∈ bs, NumConstituent x = true := by
  cases h with
  | plain hi => exact intPart_constituent hi
  | frac hi hf =>
      exact append_constituent (intPart_constituent hi)
        (cons_constituent (by decide) (digits_constituent hf))
  | exp hi he =>
      exact append_constituent (intPart_constituent hi) (expPart_constituent he)
  | fracExp hi hf he =>
      exact append_constituent
        (append_constituent (intPart_constituent hi)
          (cons_constituent (by decide) (digits_constituent hf)))
        (expPart_constituent he)

theorem rfcNumber_constituent {lex : Bytes} (h : RfcNumber lex) :
    ∀ b ∈ lex, NumConstituent b = true := by
  cases h with
  | pos hb => exact numBody_constituent hb
  | neg hb =>
      intro b hbm
      rw [ByteString.mem_def, ByteString.toList_cons] at hbm
      rcases List.mem_cons.mp hbm with rfl | h
      · decide
      · exact numBody_constituent hb b (by rwa [ByteString.mem_def])

/-! ### Carries -/

theorem alignCarry_succ {bs : List UInt8} {j : Nat} (hj : j < bs.length) :
    alignCarry bs (j + 1) = classStep (alignCarry bs j) (alignByte bs j) := by
  have hpj : j < (padded bs).length := by
    rw [padded_length]
    have := blocksOf_le bs.length
    omega
  have hget : (padded bs)[j]? = some (alignByte bs j) := by
    rw [List.getElem?_eq_getElem hpj]
    congr 1
    rw [alignByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpj]
    rfl
  unfold alignCarry
  rw [classCarryAt_succ, hget]

theorem alignCarry_inside_succ {bs : List UInt8} {j : Nat} (hj : j < bs.length)
    (hnotQuote : atB bs j ≠ 0x22) :
    (alignCarry bs (j + 1)).inside = (alignCarry bs j).inside := by
  rw [alignCarry_succ hj]
  have hq : IsQuoteB (atB bs j) = false := by
    unfold IsQuoteB
    rw [decide_eq_false_iff_not]
    exact hnotQuote
  rw [alignByte_eq_atB hj]
  unfold classStep inStringAfter isUnescapedQuote
  rw [hq]
  simp

theorem alignCarry_inside_false_of_run {bs : List UInt8} {p j : Nat}
    (hpj : p ≤ j) (hjl : j ≤ bs.length)
    (h0 : (alignCarry bs p).inside = false)
    (hrun : ∀ t, p ≤ t → t < j → atB bs t ≠ 0x22) :
    (alignCarry bs j).inside = false := by
  have key : ∀ k, p + k ≤ j → (alignCarry bs (p + k)).inside = false := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
        intro hk
        have hkj : p + k < j := by omega
        have hklt : p + k < bs.length := by omega
        rw [show p + (k + 1) = (p + k) + 1 from by omega,
          alignCarry_inside_succ hklt (hrun (p + k) (by omega) hkj)]
        exact ih (by omega)
  have hj : p + (j - p) = j := by omega
  rw [← hj]
  exact key (j - p) (by omega)

theorem alignCarry_inside_false_of_scalarAt {bs : List UInt8} {p : Nat}
    (hp : p < bs.length) (hnotQuote : atB bs p ≠ 0x22)
    (hscalar : scalarAt bs p = true) :
    (alignCarry bs p).inside = false := by
  have hh := hscalar
  simp [scalarAt] at hh
  have hins : inStringAfter (alignCarry bs p) (alignByte bs p) = false := hh.1.2
  have hq : isUnescapedQuote (alignCarry bs p) (alignByte bs p) = false := hh.1.1.1
  rw [alignByte_eq_atB hp] at hins hq
  have hqq : IsQuoteB (atB bs p) = false := by
    unfold IsQuoteB
    rw [decide_eq_false_iff_not]
    exact hnotQuote
  unfold inStringAfter at hins
  unfold isUnescapedQuote at hins
  rw [hqq] at hins
  simp only [Bool.false_and, Bool.xor_false] at hins
  exact hins

theorem scalarAt_of_constituent {bs : List UInt8} {p j : Nat}
    (hpj : p ≤ j) (hj : j < bs.length)
    (h0 : (alignCarry bs p).inside = false)
    (hrun : ∀ t, p ≤ t → t < j → atB bs t ≠ 0x22)
    (hc : NumConstituent (atB bs j) = true) :
    scalarAt bs j = true := by
  have hin := alignCarry_inside_false_of_run hpj (Nat.le_of_lt hj) h0 hrun
  have hb : alignByte bs j = atB bs j := alignByte_eq_atB hj
  have hq := numConstituent_quote_false hc
  have hd := numConstituent_delim_false hc
  have hsp := numConstituent_space_false hc
  rw [scalarAt, hb]
  unfold inStringAfter isUnescapedQuote
  rw [hq]
  simp [hin, hd, hsp]

theorem scalarRunEnd_ge_of_scalar_before {bs : List UInt8} {p k : Nat}
    (hp : p ≤ bs.length) (hk : k ≤ bs.length)
    (h : ∀ t, p ≤ t → t < k → scalarAt bs t = true) : k ≤ scalarRunEnd bs p := by
  rcases Nat.lt_or_ge k (scalarRunEnd bs p) with hlt | hge
  · omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hkgt
    · omega
    · have hrstop := scalarRunEnd_stop bs hp
      rcases hrstop with hlen | hfalse
      · rw [hlen] at hkgt; omega
      · have hsat : scalarAt bs (scalarRunEnd bs p) = true :=
          h (scalarRunEnd bs p) (scalarRunEnd_ge bs p) hkgt
        rw [hfalse] at hsat
        exact absurd hsat (by simp)

theorem numRun_all_constituent' (b : Bytes) :
    ∀ j, j < (numRun b).length → ∀ x, b[j]? = some x → NumConstituent x = true := by
  refine ByteString.induction_on
    (C := fun b => ∀ j, j < (numRun b).length → ∀ x, b[j]? = some x →
      NumConstituent x = true) b ?_ ?_
  · intro j hj
    rw [numRun_empty, ByteString.length_empty] at hj
    omega
  · intro a rest ih j hj x hx
    rw [numRun_cons] at hj
    cases hc : NumConstituent a
    · rw [if_neg (by rw [hc]; simp), ByteString.length_empty] at hj
      omega
    · rw [if_pos hc, ByteString.length_cons] at hj
      cases j with
      | zero =>
          rw [ByteString.getElem?_cons_zero] at hx
          injection hx with h
          subst h
          exact hc
      | succ k =>
          rw [ByteString.getElem?_cons_succ] at hx
          exact ih k (by omega) x hx

theorem numRunFrom_getElem?_constituent {bs : List UInt8} {p t : Nat}
    (ht : t < (numRunFrom (ByteString.literal bs) p).length) :
    NumConstituent (atB bs (p + t)) = true := by
  rw [numRunFrom_eq, numLiteral_drop bs p] at ht
  have htlen : t < (bs.drop p).length := by
    have ht' : t < (numRun (ByteString.literal (bs.drop p))).length := ht
    have hle := numRun_length_le (ByteString.literal (bs.drop p))
    simp only [ByteString.length_eq_size, ByteString.size_literal] at ht' hle
    omega
  have hget : (ByteString.literal (bs.drop p))[t]? = some (atB bs (p + t)) := by
    rw [ByteString.getElem?_literal, List.getElem?_drop]
    have hlt : p + t < bs.length := by
      have := htlen
      rw [List.length_drop] at this
      omega
    rw [show atB bs (p + t) = bs[p + t] from by
      rw [atB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl]
    exact List.getElem?_eq_getElem hlt
  exact numRun_all_constituent' (ByteString.literal (bs.drop p)) t ht (atB bs (p + t)) hget

theorem numRunFrom_le_scalarRunEnd {bs : List UInt8} {p : Nat}
    (hp : p ≤ bs.length) (h0 : (alignCarry bs p).inside = false) :
    p + (numRunFrom (ByteString.literal bs) p).length ≤ scalarRunEnd bs p := by
  have hk_le : p + (numRunFrom (ByteString.literal bs) p).length ≤ bs.length := by
    have h := numRunFrom_length_le (ByteString.literal bs) p
    have h2 : (ByteString.literal bs).length = bs.length := by simp
    rw [h2] at h
    omega
  refine scalarRunEnd_ge_of_scalar_before hp hk_le ?_
  intro t hpt htk
  have htlen : t - p < (numRunFrom (ByteString.literal bs) p).length := by omega
  have hc : NumConstituent (atB bs t) = true := by
    have h := numRunFrom_getElem?_constituent (bs := bs) (p := p) (t := t - p) htlen
    rwa [show p + (t - p) = t from by omega] at h
  refine scalarAt_of_constituent hpt (by omega) h0 ?_ hc
  intro s hps hst
  have hslen : s - p < (numRunFrom (ByteString.literal bs) p).length := by omega
  have h := numConstituent_ne_quote
    (numRunFrom_getElem?_constituent (bs := bs) (p := p) (t := s - p) hslen)
  rwa [show p + (s - p) = s from by omega] at h

theorem numLiteral_take (l : List UInt8) (k : Nat) :
    (ByteString.literal l).take k = ByteString.literal (l.take k) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_literal, ByteString.toList_literal]

theorem numRun_literal_data (l : List UInt8) :
    (numRun (ByteString.literal l)).data.toList =
      l.take (numRun (ByteString.literal l)).length := by
  induction l with
  | nil =>
      have hlit : ByteString.literal ([] : List UInt8) = empty := by
        apply ByteString.eq_of_toList_eq
        rw [ByteString.toList_literal, ByteString.toList_empty]
      rw [hlit, numRun_empty]
      change (ByteString.literal ([] : List UInt8)).data.toList =
        ([] : List UInt8).take (ByteString.literal ([] : List UInt8)).length
      rw [ByteString.data_toList_literal]
      simp
  | cons b rest ih =>
      rw [ByteString.literal_cons, numRun_cons]
      by_cases hc : NumConstituent b = true
      · rw [if_pos hc, ByteString.data_toList_cons, ByteString.length_cons, List.take_succ_cons,
          ih]
      · rw [if_neg hc, ByteString.data_toList_empty,
          ByteString.length_empty, List.take_zero]

theorem numRunFrom_data_eq_take (bs : List UInt8) (p : Nat) :
    (numRunFrom (ByteString.literal bs) p).data.toList =
      (bs.drop p).take (numRunFrom (ByteString.literal bs) p).length := by
  rw [numRunFrom_eq, numLiteral_drop bs p, numRun_literal_data]

theorem numConstituent_all_of_run_prefix {bs : List UInt8} {p t : Nat}
    (ht : t < (numRunFrom (ByteString.literal bs) p).length) :
    NumConstituent (atB bs (p + t)) = true :=
  numRunFrom_getElem?_constituent ht

theorem length_le_numRun' (b : Bytes) (n : Nat) (hn : n ≤ b.length)
    (hall : ∀ x ∈ b.take n, NumConstituent x = true) : n ≤ (numRun b).length := by
  revert n
  refine ByteString.induction_on
    (C := fun b => ∀ n, n ≤ b.length → (∀ x ∈ b.take n, NumConstituent x = true) →
      n ≤ (numRun b).length) b ?_ ?_
  · intro n hn _
    rw [ByteString.length_empty] at hn
    omega
  · intro a rest ih n hn hall
    rw [numRun_cons]
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0]
      exact Nat.zero_le _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hc : NumConstituent a = true := by
        exact hall a (by rw [ByteString.take_succ_cons]; exact ByteString.mem_cons_self a (rest.take m))
      rw [if_pos hc, ByteString.length_cons]
      have hn' : m ≤ rest.length := by rw [ByteString.length_cons] at hn; omega
      have hall' : ∀ x ∈ rest.take m, NumConstituent x = true := by
        intro x hx
        exact hall x (by rw [ByteString.take_succ_cons]; exact ByteString.mem_cons_of_mem hx)
      have := ih m hn' hall'
      omega

theorem scalarRunEnd_le_numRunFrom {bs : List UInt8} {p : Nat}
    (hp : p ≤ bs.length)
    (hgram : numGrammar ((bs.drop p).take (scalarRunEnd bs p - p)) = none) :
    scalarRunEnd bs p ≤ p + (numRunFrom (ByteString.literal bs) p).length := by
  have hlex : numLexB (ByteString.literal ((bs.drop p).take (scalarRunEnd bs p - p))) = true :=
    (numGrammar_none_iff_numLexB _).mp hgram
  have hrf : RfcNumber (ByteString.literal ((bs.drop p).take (scalarRunEnd bs p - p))) :=
    (numLexB_iff _).mp hlex
  have hall : ∀ x ∈ (bs.drop p).take (scalarRunEnd bs p - p), NumConstituent x = true := by
    intro x hx
    exact rfcNumber_constituent hrf x (by
      rw [ByteString.mem_def, ByteString.toList_literal]
      exact hx)
  have hk : scalarRunEnd bs p - p ≤ (numRunFrom (ByteString.literal bs) p).length := by
    rw [numRunFrom_eq, numLiteral_drop bs p]
    refine length_le_numRun' (ByteString.literal (bs.drop p)) (scalarRunEnd bs p - p) ?_ ?_
    · rw [ByteString.length_eq_size, ByteString.size_literal, List.length_drop]
      have := scalarRunEnd_le bs hp
      omega
    · intro x hx
      rw [numLiteral_take, ByteString.mem_def, ByteString.toList_literal] at hx
      exact hall x hx
  have hqle := scalarRunEnd_le bs hp
  omega

/-! ### The span -/

theorem numScan_some_eq {bs : Bytes} {p stop : Nat} (h : numScan bs p = some stop) :
    stop = p + (numRunFrom bs p).length := by
  have hlaw := numScan_eq bs p
  rw [h] at hlaw
  by_cases hlex : numLexB (numRunFrom bs p) = true
  · rw [if_pos hlex] at hlaw
    exact Option.some.inj hlaw
  · rw [if_neg hlex] at hlaw
    exact absurd hlaw (by simp)

theorem numLeaf_span {bs : List UInt8} {ep : List Nat} {n k p ip : Nat}
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : p = epAt ep n k) (hip : ip = epAt ep n (k + 1))
    (hplt : p < bs.length) (hnotQuote : atB bs p ≠ 0x22)
    (hscalar : scalarAt bs p = true)
    (hgram : numGrammar ((bs.drop p).take (scalarEnd bs p ip - p)) = none) :
    ∀ stop : Nat, numScan (ByteString.literal bs) p = some stop →
      stop = scalarRunEnd bs p := by
  intro stop hscan
  have hse : scalarEnd bs p ip = scalarRunEnd bs p :=
    scalarEnd_eq_scalarRunEnd (bs := bs) (ep := ep) (n := n) (k := k) (p := p) (ip := ip)
      hep hn hp hip hscalar
  have hgram' : numGrammar ((bs.drop p).take (scalarRunEnd bs p - p)) = none := by
    rw [← hse]; exact hgram
  have hstop := numScan_some_eq hscan
  have hinside := alignCarry_inside_false_of_scalarAt hplt hnotQuote hscalar
  have hle := numRunFrom_le_scalarRunEnd (Nat.le_of_lt hplt) hinside
  have hge := scalarRunEnd_le_numRunFrom (Nat.le_of_lt hplt) hgram'
  omega

theorem numLeaf_of_grammar {bs : List UInt8} {ep : List Nat} {n k p ip : Nat}
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : p = epAt ep n k) (hip : ip = epAt ep n (k + 1))
    (hplt : p < bs.length) (hnotQuote : atB bs p ≠ 0x22)
    (hscalar : scalarAt bs p = true)
    (hgram : numGrammar ((bs.drop p).take (scalarEnd bs p ip - p)) = none) :
    NumLeaf bs p ip :=
  { lexeme := hgram
    span := numLeaf_span hep hn hp hip hplt hnotQuote hscalar hgram }

theorem numLeaf_of_number_start {bs : List UInt8} {ep : List Nat} {n k p ip : Nat}
    (hep : ep = entryPositions bs) (hn : n = bs.length)
    (hp : p = epAt ep n k) (hip : ip = epAt ep n (k + 1))
    (hplt : p < bs.length)
    (hclass : (atB bs p = 0x2D || IsDigitB (atB bs p)) = true)
    (hscalar : scalarAt bs p = true)
    (hgram : numGrammar ((bs.drop p).take (scalarEnd bs p ip - p)) = none) :
    NumLeaf bs p ip := by
  refine numLeaf_of_grammar hep hn hp hip hplt ?_ hscalar hgram
  intro hquote
  rw [hquote] at hclass
  exact absurd hclass (by decide)

/-! ### The scanner-side standalones -/

theorem numScan_some_lexeme {bs : List UInt8} {p stop : Nat}
    (hscan : numScan (ByteString.literal bs) p = some stop) :
    numLexB (numRunFrom (ByteString.literal bs) p) = true := by
  have hlaw := numScan_eq (ByteString.literal bs) p
  rw [hscan] at hlaw
  by_cases hlex : numLexB (numRunFrom (ByteString.literal bs) p) = true
  · exact hlex
  · rw [if_neg hlex] at hlaw
    exact absurd hlaw (by simp)

theorem numScan_none_lexeme {bs : List UInt8} {p : Nat}
    (hscan : numScan (ByteString.literal bs) p = none) :
    numLexB (numRunFrom (ByteString.literal bs) p) = false := by
  have hlaw := numScan_eq (ByteString.literal bs) p
  rw [hscan] at hlaw
  by_cases hlex : numLexB (numRunFrom (ByteString.literal bs) p) = true
  · rw [if_pos hlex] at hlaw
    exact absurd hlaw (by simp)
  · cases hv : numLexB (numRunFrom (ByteString.literal bs) p)
    · rfl
    · exact absurd hv hlex

theorem numScan_some_grammar_none {bs : List UInt8} {p stop : Nat}
    (hscan : numScan (ByteString.literal bs) p = some stop) :
    numGrammar ((bs.drop p).take (stop - p)) = none := by
  have hstop := numScan_some_eq hscan
  have hlex := numScan_some_lexeme hscan
  have hdata := numRunFrom_data_eq_take bs p
  have hgram : numGrammar (numRunFrom (ByteString.literal bs) p).data.toList = none := by
    refine (numGrammar_none_iff_numLexB _).mpr ?_
    rw [ByteString.literal_data_toList]
    exact hlex
  rw [hstop, Nat.add_sub_cancel_left, ← hdata]
  exact hgram

theorem numScan_none_grammar_some {bs : List UInt8} {p : Nat}
    (hscan : numScan (ByteString.literal bs) p = none) :
    ∃ ei : Nat,
      numGrammar ((bs.drop p).take
        (numRunFrom (ByteString.literal bs) p).length) = some ei := by
  have hlex := numScan_none_lexeme hscan
  have hdata := numRunFrom_data_eq_take bs p
  have hsome := numGrammar_some_of_numLexB_false
    (p := (numRunFrom (ByteString.literal bs) p).data.toList) (by
      rwa [ByteString.literal_data_toList])
  obtain ⟨ei, hei⟩ := hsome
  refine ⟨ei, ?_⟩
  rw [← hdata]
  exact hei

/-! ### The `1a` class -/

theorem numGrammar_oneA : numGrammar [0x31, 0x61] = some 1 := by decide

theorem numScan_oneA : numScan (ByteString.literal [0x31, 0x61]) 0 = some 1 := by decide

theorem scalarRunEnd_oneA : scalarRunEnd [0x31, 0x61] 0 = 2 := by decide

theorem numLeaf_lexeme_fails_oneA :
    numGrammar ((([0x31, 0x61]).drop 0).take
      (scalarEnd [0x31, 0x61] 0 2 - 0)) = some 1 := by
  decide

theorem no_numLeaf_oneA : ¬ NumLeaf [0x31, 0x61] 0 2 := by
  intro h
  have hl := h.lexeme
  rw [numLeaf_lexeme_fails_oneA] at hl
  exact absurd hl (by simp)

theorem span_unconditional_refuted :
    scalarEnd [0x31, 0x78] 0 2 = scalarRunEnd [0x31, 0x78] 0 ∧
      numScan (ByteString.literal [0x31, 0x78]) 0 = some 1 ∧
      (1 : Nat) ≠ scalarRunEnd [0x31, 0x78] 0 := by
  decide

theorem span_needs_grammar :
    ¬ (∀ stop : Nat, numScan (ByteString.literal [0x31, 0x78]) 0 = some stop →
        stop = scalarRunEnd [0x31, 0x78] 0) := by
  intro h
  have h1 := h 1 (by decide)
  have h2 : scalarRunEnd [0x31, 0x78] 0 = 2 := by decide
  omega

end LeanLLVM.Refinement
