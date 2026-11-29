/-
The frozen number operation: a span scanner at the parser's number leaf.

`parseNumber` takes the maximal run of number constituents and asks `numLexB`
whether that run is an RFC 8259 number; on success the tape needs only the run's
start and end.  This module freezes that decision as an operation over bytes and
cursor that returns the endpoint and nothing else, and proves it is the
reference's decision at every input and cursor.

The operation copies no lexeme.  Both halves are index recursions:
`numRunStop` walks the constituent run to its first byte outside it, and
`numLexN` replays the candidate-run validation of `Scan.lean` over the span
`[i, stop)`.  The law is an equality with the reference's own terms, so it
inherits end-of-input, leading zeros, incomplete exponents, signs and illegal
suffixes without a second specification of the grammar.
-/
import LeanLLVM.JSON.Scan

namespace LeanLLVM.JSON

open ByteString

/-! ### The constituent run's endpoint -/

/-- Walk constituents from `i` for at most `fuel` bytes. -/
def numRunStopFrom (bs : Bytes) (fuel i : Nat) : Nat :=
  match fuel with
  | 0 => i
  | fuel + 1 =>
      match bs[i]? with
      | some b => if NumConstituent b then numRunStopFrom bs fuel (i + 1) else i
      | none => i

/-- The first index at or after `i` that is not a number constituent.  The scan
reads the carrier at an index and copies nothing; when the run reaches the end
of the input it returns the end. -/
def numRunStop (bs : Bytes) (i : Nat) : Nat :=
  numRunStopFrom bs (bs.length - i) i

/-! ### The candidate-run validation over a span

Each definition is `Scan.lean`'s candidate validator at the span `[i, i + n)`:
`numLexN` is `numLexB`, `numBodyN` is `numLexB.numBodyB`, `numSuffixN` is
`numSuffixB`, and so on.  The `n` is the span's length, so a branch that consumes
a byte recurses at `i + 1` with `n - 1`, and the terminal arms are the reference
validator's `[]` arms. -/

/-- All `n` bytes from `i` are digits. -/
def allDigitsN (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
      match bs[i]? with
      | some b => IsDigitB b && allDigitsN bs (i + 1) n
      | none => true

/-- The index of the first non-digit in the `n` bytes from `i`, or `i + n`. -/
def digitsEndN (bs : Bytes) (i n : Nat) : Nat :=
  match n with
  | 0 => i
  | n + 1 =>
      match bs[i]? with
      | some b => if IsDigitB b then digitsEndN bs (i + 1) n else i
      | none => i

/-- `1*DIGIT` over the `n` bytes from `i`. -/
def digits1N (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 => allDigitsN bs i (n + 1)

/-- `[ plus / minus ] 1*DIGIT` over the `n` bytes from `i`. -/
def expN (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 =>
      match bs[i]? with
      | some b =>
          if b = 0x2B ∨ b = 0x2D then digits1N bs (i + 1) n
          else digits1N bs i (n + 1)
      | none => false

/-- The bytes after an `e`: `[ plus / minus ] 1*DIGIT`, exhausted. -/
def expTailN (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
      match bs[i]? with
      | some b =>
          if decide (b = 0x65) || decide (b = 0x45) then expN bs (i + 1) n
          else false
      | none => false

/-- The bytes after a fraction's digits: an optional exponent, exhausted. -/
def numSuffixN (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
      match bs[i]? with
      | some b =>
          if decide (b = 0x2E) then
            digits1N bs (i + 1) (digitsEndN bs (i + 1) n - (i + 1)) &&
              expTailN bs (digitsEndN bs (i + 1) n) (i + 1 + n - digitsEndN bs (i + 1) n)
          else if decide (b = 0x65) || decide (b = 0x45) then expN bs (i + 1) n
          else false
      | none => false

/-- `int [ frac ] [ exp ]` over the `n` bytes from `i`. -/
def numBodyN (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 =>
      match bs[i]? with
      | some b =>
          if decide (b = 0x30) then numSuffixN bs (i + 1) n
          else if 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 then
            numSuffixN bs (digitsEndN bs (i + 1) n)
              (i + 1 + n - digitsEndN bs (i + 1) n)
          else false
      | none => false

/-- `[ minus ] int [ frac ] [ exp ]` over the `n` bytes from `i`. -/
def numLexN (bs : Bytes) (i n : Nat) : Bool :=
  match n with
  | 0 => numBodyN bs i 0
  | n + 1 =>
      match bs[i]? with
      | some b =>
          if decide (b = 0x2D) then numBodyN bs (i + 1) n
          else numBodyN bs i (n + 1)
      | none => numBodyN bs i (n + 1)

/-- **The frozen operation.**  At bytes and cursor, either the reference's
success endpoint or failure.  No lexeme is built and no number is converted. -/
def numScan (bs : Bytes) (i : Nat) : Option Nat :=
  let stop := numRunStop bs i
  if numLexN bs i (stop - i) then some stop else none

/-! ### The run's endpoint -/

private theorem drop_eq_empty_of_le {bs : Bytes} {i : Nat} (h : bs.length ≤ i) :
    bs.drop i = empty := by
  apply ByteString.eq_empty_of_data_toList
  rw [ByteString.data_toList_drop]
  exact List.drop_eq_nil_of_le (by
    rw [← ByteString.toList_eq_data_toList, ByteString.toList_length]
    exact h)

private theorem numRunStopFrom_eq (bs : Bytes) (fuel i : Nat) (h : i + fuel = bs.length) :
    numRunStopFrom bs fuel i = i + (numRun (bs.drop i)).length := by
  induction fuel generalizing i with
  | zero =>
      have hle : bs.length ≤ i := by omega
      simp only [numRunStopFrom]
      rw [drop_eq_empty_of_le hle, numRun_empty, ByteString.length_empty]
      simp
  | succ fuel ih =>
      have hlt : i < bs.length := by omega
      have hb := ByteString.getElem?_eq_getElem hlt
      have hdrop := ByteString.drop_eq_getElem_cons hb
      simp only [numRunStopFrom, hb]
      by_cases hc : NumConstituent (bs[i]) = true
      · simp only [hc, if_pos]
        rw [hdrop, numRun_cons, if_pos hc, ih (i + 1) (by omega),
          ByteString.length_cons]
        omega
      · simp only [hc, if_neg]
        rw [hdrop, numRun_cons, if_neg hc, ByteString.length_empty, Nat.add_zero]
        simp

/-- The span scan's endpoint is the reference's candidate run's end. -/
theorem numRunStop_eq (bs : Bytes) (i : Nat) :
    numRunStop bs i = i + (numRunFrom bs i).length := by
  by_cases hi : i ≤ bs.length
  · rw [numRunStop, numRunStopFrom_eq bs (bs.length - i) i (by omega), numRunFrom_eq]
  · have hlt : bs.length < i := by omega
    have hle : bs.length ≤ i := Nat.le_of_lt hlt
    rw [numRunStop, Nat.sub_eq_zero_of_le hle]
    simp only [numRunStopFrom]
    rw [numRunFrom_eq, drop_eq_empty_of_le hle, numRun_empty, ByteString.length_empty]
    simp

/-! ### The span is the reference's slice -/

private theorem drop_take_succ {bs : Bytes} {i n : Nat} (h : i + (n + 1) ≤ bs.length) :
    ∃ b : UInt8, bs[i]? = some b ∧ bs.drop i = b +: bs.drop (i + 1) ∧
      (bs.drop i).take (n + 1) = b +: (bs.drop (i + 1)).take n := by
  have hlt : i < bs.length := by omega
  refine ⟨bs[i], ByteString.getElem?_eq_getElem hlt, ?_, ?_⟩
  · exact ByteString.drop_eq_getElem_cons (ByteString.getElem?_eq_getElem hlt)
  · rw [ByteString.drop_eq_getElem_cons (ByteString.getElem?_eq_getElem hlt),
      ByteString.take_succ_cons]

theorem allDigitsN_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    allDigitsN bs i n = allDigitsB ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [allDigitsN, ByteString.take_zero, allDigitsB_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, allDigitsB_cons]
      simp only [allDigitsN, hb, ih (i + 1) (by omega)]

theorem digits1N_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    digits1N bs i n = digits1B ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [digits1N, ByteString.take_zero, digits1B_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      simp only [digits1N]
      rw [allDigitsN_eq bs i (n + 1) (by omega), htake, digits1B_cons, ← allDigitsB_cons]

theorem expN_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    expN bs i n = expB ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [expN, ByteString.take_zero, expB_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, expB_cons]
      simp only [expN, hb]
      by_cases hs : b = 0x2B ∨ b = 0x2D
      · simp [hs, digits1N_eq bs (i + 1) n (by omega)]
      · simp [hs, digits1N_eq bs i (n + 1) (by omega), htake]

theorem expTailN_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    expTailN bs i n = expTailB ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [expTailN, ByteString.take_zero, expTailB_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, expTailB_cons]
      simp only [expTailN, hb]
      by_cases he : (decide (b = 0x65) || decide (b = 0x45)) = true
      · simp [he, expN_eq bs (i + 1) n (by omega)]
      · simp [he]

theorem digitsEndN_bounds (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    i ≤ digitsEndN bs i n ∧ digitsEndN bs i n ≤ i + n := by
  induction n generalizing i with
  | zero => simp [digitsEndN]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      simp only [digitsEndN, hb]
      by_cases hd : IsDigitB b = true
      · rw [if_pos hd]
        have hh := ih (i + 1) (by omega)
        constructor
        · omega
        · omega
      · rw [if_neg hd]
        constructor
        · omega
        · omega

/-- The digit run at the head of the slice is the take up to `digitsEndN`. -/
theorem takeWhile_take_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    ((bs.drop i).take n).takeWhile IsDigitB =
      (bs.drop i).take (digitsEndN bs i n - i) := by
  induction n generalizing i with
  | zero => simp [digitsEndN, ByteString.take_zero, ByteString.takeWhile_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, ByteString.takeWhile_cons]
      by_cases hd : IsDigitB b = true
      · have hk : digitsEndN bs i (n + 1) = digitsEndN bs (i + 1) n := by
          simp [digitsEndN, hb, hd]
        rw [if_pos hd, hk, hdrop]
        have hik : digitsEndN bs (i + 1) n - i = (digitsEndN bs (i + 1) n - (i + 1)) + 1 := by
          have := (digitsEndN_bounds bs (i + 1) n (by omega)).1
          omega
        rw [hik, ByteString.take_succ_cons, ih (i + 1) (by omega)]
      · have hk : digitsEndN bs i (n + 1) = i := by
          simp [digitsEndN, hb, hd]
        rw [if_neg hd, hk, hdrop]
        simp [ByteString.take_zero]

/-- The slice after the digit run is the reference's `dropWhile`. -/
theorem dropWhile_take_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    ((bs.drop i).take n).dropWhile IsDigitB =
      (bs.drop (digitsEndN bs i n)).take (i + n - digitsEndN bs i n) := by
  induction n generalizing i with
  | zero => simp [digitsEndN, ByteString.take_zero, ByteString.dropWhile_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, ByteString.dropWhile_cons]
      by_cases hd : IsDigitB b = true
      · have hk : digitsEndN bs i (n + 1) = digitsEndN bs (i + 1) n := by
          simp [digitsEndN, hb, hd]
        rw [if_pos hd, hk, ih (i + 1) (by omega)]
        congr 1
        omega
      · have hk : digitsEndN bs i (n + 1) = i := by
          simp [digitsEndN, hb, hd]
        rw [if_neg hd, hk, hdrop, show i + (n + 1) - i = n + 1 by omega,
          ByteString.take_succ_cons]

theorem numSuffixN_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    numSuffixN bs i n = numSuffixB ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [numSuffixN, ByteString.take_zero, numSuffixB_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, numSuffixB_cons]
      simp only [numSuffixN, hb]
      by_cases hdot : decide (b = 0x2E) = true
      · have hk := digitsEndN_bounds bs (i + 1) n (by omega)
        have h1 : (i + 1) + (digitsEndN bs (i + 1) n - (i + 1)) ≤ bs.length := by omega
        have h2 : digitsEndN bs (i + 1) n +
            (i + 1 + n - digitsEndN bs (i + 1) n) ≤ bs.length := by omega
        simp [hdot, digits1N_eq bs (i + 1) _ h1, expTailN_eq bs _ _ h2,
          takeWhile_take_eq bs (i + 1) n (by omega),
          dropWhile_take_eq bs (i + 1) n (by omega)]
      · by_cases hexp : (decide (b = 0x65) || decide (b = 0x45)) = true
        · simp [hdot, hexp, expN_eq bs (i + 1) n (by omega)]
        · simp [hdot, hexp]

theorem numBodyN_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    numBodyN bs i n = numLexB.numBodyB ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [numBodyN, ByteString.take_zero, numLexB.numBodyB_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, numLexB.numBodyB_cons]
      simp only [numBodyN, hb]
      by_cases hzero : decide (b = 0x30) = true
      · simp [hzero, numSuffixN_eq bs (i + 1) n (by omega)]
      · by_cases hd : 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39
        · have hk := digitsEndN_bounds bs (i + 1) n (by omega)
          have h1 : digitsEndN bs (i + 1) n +
              (i + 1 + n - digitsEndN bs (i + 1) n) ≤ bs.length := by omega
          simp [hzero, hd, dropWhile_take_eq bs (i + 1) n (by omega),
            numSuffixN_eq bs _ _ h1]
        · simp [hzero, hd]

theorem numLexN_eq (bs : Bytes) (i n : Nat) (h : i + n ≤ bs.length) :
    numLexN bs i n = numLexB ((bs.drop i).take n) := by
  induction n generalizing i with
  | zero => simp [numLexN, numBodyN, ByteString.take_zero, numLexB_empty, numLexB.numBodyB_empty]
  | succ n ih =>
      obtain ⟨b, hb, hdrop, htake⟩ := drop_take_succ (bs := bs) (i := i) (n := n) (by omega)
      rw [htake, numLexB_cons]
      simp only [numLexN, hb]
      by_cases hm : decide (b = 0x2D) = true
      · simp [hm, numBodyN_eq bs (i + 1) n (by omega)]
      · simp [hm, numBodyN_eq bs i (n + 1) (by omega), htake]

/-! ### The law -/

/-- **The frozen operation's law.**  At arbitrary bytes and cursor, the span
scanner returns exactly the reference candidate run's endpoint or its failure:
the endpoint `i + (numRunFrom bs i).length` exactly when the maximal constituent
run is an RFC 8259 number.  End-of-input, leading zeros, incomplete exponents,
signs and illegal suffixes are the reference's own cases, because the operation
names the reference's validator rather than a second grammar. -/
theorem numScan_eq (bs : Bytes) (i : Nat) :
    numScan bs i =
      if numLexB (numRunFrom bs i) then some (i + (numRunFrom bs i).length) else none := by
  by_cases hi : i ≤ bs.length
  · have hstop : numRunStop bs i = i + (numRunFrom bs i).length := numRunStop_eq bs i
    have hn : i + (numRunStop bs i - i) ≤ bs.length := by
      rw [hstop]
      have := numRunFrom_length_le bs i
      omega
    have hlexN : numLexN bs i (numRunStop bs i - i) = numLexB (numRunFrom bs i) := by
      rw [numLexN_eq bs i (numRunStop bs i - i) hn, hstop, Nat.add_sub_cancel_left]
      rw [numRunFrom_eq, (numRun_spec (bs.drop i)).1]
    show (if numLexN bs i (numRunStop bs i - i) then some (numRunStop bs i) else none) =
      if numLexB (numRunFrom bs i) then some (i + (numRunFrom bs i).length) else none
    rw [hlexN, hstop]
  · have hlt : bs.length < i := by omega
    have hle : bs.length ≤ i := Nat.le_of_lt hlt
    have hstop : numRunStop bs i = i := by
      rw [numRunStop, Nat.sub_eq_zero_of_le hle]
      rfl
    have hnil : numRunFrom bs i = empty := by
      rw [numRunFrom_eq, drop_eq_empty_of_le hle, numRun_empty]
    have hfalse : numLexB (numRunFrom bs i) = false := by
      rw [hnil, numLexB_empty, numLexB.numBodyB_empty]
    have hn : numRunStop bs i - i = 0 := by rw [hstop]; omega
    have hl : numLexN bs i 0 = false := by simp [numLexN, numBodyN]
    simp [numScan, hn, hl, hfalse, hstop]

/-! ### The endpoint stays inside the input -/

/-- The operation's success endpoint lies inside the input. -/
theorem numScan_bound {bs : Bytes} {i stop : Nat} (h : numScan bs i = some stop) :
    i ≤ stop ∧ stop ≤ bs.length := by
  have hlaw := numScan_eq bs i
  rw [h] at hlaw
  by_cases hlex : numLexB (numRunFrom bs i) = true
  · rw [if_pos hlex] at hlaw
    have hstop : stop = i + (numRunFrom bs i).length := Option.some.inj hlaw
    constructor
    · omega
    · rw [hstop]
      have hpos := numLexB_nonempty _ hlex
      have hlen := numRunFrom_length_le bs i
      omega
  · rw [if_neg hlex] at hlaw
    exact absurd hlaw (by simp)

end LeanLLVM.JSON
