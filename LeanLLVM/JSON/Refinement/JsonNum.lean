/-
The delivery consumer's number check is the reference grammar, and its
fast-path conversion is the correctly rounded one.

`probes/bench/python-delivery`'s consumer is `kernel/json/tape_flat_walk.c`:
`num_carried` validates a number lexeme and carries its value, the word-at-a-time
`num_carried_fast` for the shapes documents carry and the out-of-line
`num_carried_slow` for the rest.  Two claims about it are proved here, not
measured:

1. **the check is `RfcNumber`.**  `fastModel` below is the word path's decision
   as a function over the lexeme's bytes.  Its accepted lexemes are a subset of
   the grammar's (`fastModel_sound`), and the general form's reader
   (`StrtodReader.reader`, the model of `num_scan`'s three loops) accepts every
   grammatical lexeme (`reader_complete`).  `numCarriedValidator_iff` composes
   them: the consumer accepts a lexeme if and only if `Spec.RfcNumber` derives
   it — on every byte string, including the empty string, a bare sign, a leading
   zero, an incomplete exponent and a trailing byte.  The reader is the model,
   not the C: `num_carried_slow` is a separate copy of the same loops with no
   refinement theorem in this tree, and the statement reads the slow path
   through the model (see the gaps below).

2. **the converted binary64 is `strtodSpec`.**  On the fast path's decimal
   class the emitted expression is `(double)mant / NUMF_EL1_POW10[fdig]`.  That
   is the `#else` arm of `num_carried_fast`: the build is `FLAT_NUM_EL = 0`, and
   the `FLAT_NUM_EL = 1` build calls `num_el_el1`, a different expression
   modelled by the stage-2 Eisel-Lemire modules and not here.  Both operands are
   exact at the class the word path reaches — `mant < 2 ^ 53` by
   `StrtodTier1.mantissa_lt`, `10 ^ fdig` for `fdig ≤ 22` by
   `StrtodTier1.five_pow_lt` — so the expression is one rounding of the lexeme's
   value.  `emittedDiv` is that expression, defined in the tree's vocabulary
   (`roundMag` for each conversion and for the divide);
   `emittedDiv_eq_fastBinary` proves it is `fastBinary`'s one rounding on that
   exact-operand class, which contains the class the C's own guard admits
   (`idig + fdig ≤ 15`, `fdig ≤ 22`).  Above `2 ^ 53` the emitted conversion
   rounds before the divide and the equality is not true of the C, so the
   quantifier is restricted to the exact-operand class.
   `fastBinary_eq_strtodSpec` is the model's rounding, unconditionally.

   The packed digit run is an obligation, not a citation.  `PackedDigitRun`
   states that `numf_digits8`'s paired-multiply sequence returns the decimal
   value the model reads, and no declaration in this tree states that sequence
   for the form the walk emits — the `NUMF_DIGIT_BIAS[n]` subtraction after the
   multiply, on a shifted word of `n` lanes.  The stage-2 `num_d8_el1` result
   (`JsonStage2NumFastCalleeD8.numD8Product_eq`,
   `numD8_d8Value_of_digits`) is a different sequence — the bias is subtracted
   per byte before the multiply, on eight unshifted lanes — so it is
   corroboration, not this statement.

The measured differential is corroboration, never proof:
`docs/json-python-delivery.md` records 167,744 corpus numbers, 200,572
adversarial lexemes (`num_fuzz.py`, seeded) and a second 200,572-lexeme fuzz
agreeing with the scalar converter on acceptance, type, bigint flag and the
64-bit payload word with zero mismatches, and 333,106 + 164,954 delivered
numbers agreeing with CPython bit for bit.  None of it is used below.
-/
import LeanLLVM.JSON.NumScan
import LeanLLVM.StrtodReader
import LeanLLVM.StrtodTier1
import LeanLLVM.JSON.Refinement.JsonStage2NumFastTier1

-- `2 ^ 1074` appears in the divide's definition and in the equality's
-- hypotheses, and with the default threshold the elaborator leaves the numeral
-- unevaluated and warns at each site.  Evaluating a 1074-bit numeral is what is
-- intended here, so the threshold is raised for this module.
set_option exponentiation.threshold 2048

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanLLVM.JSON

open ByteString

/-! ### The word path's decision, over the lexeme's bytes

`num_carried_fast` reads the optional minus, then the `int` run in eight-byte
windows (`numf_leading_digits`), then an optional `.` and its fraction run, and
refuses every shape it does not fully decide.  The two window reads are what
`win` models: `numf_leading_digits` reports the number of leading ASCII digits
in an eight-byte load, so a lexeme's window count is at most eight and is the
run's length below that.  `fastModel` is the same decision with the lexeme's
whole run in place of one window; `fastModel_sound` is the only fact about it
the validator needs, and `PackedDigitRun` is where the window boundary enters. -/

/-- The window's digit count: the emitted eight-byte load sees at most eight.
`num_carried_fast` counts those digits with `numf_leading_digits` — the
`numf_digit_high` SWAR mask and `ctz` — on each load; the model reads the same
run with `takeWhile`, and the two agree on a padded load because zeros and
non-ASCII bytes end the run. -/
def win (l : List UInt8) : Nat := min 8 (l.takeWhile IsDigitB).length

/-- The word path's suffix arm at the end of the `int` run: nothing, or a `.`
whose fraction run reaches the end of the lexeme. -/
def fastSuffix (neg : Bool) (l : List UInt8) (i : Nat) : Option Decimal :=
  let ip := ByteString.literal (l.take i)
  let s := l.drop i
  if s = [] then some ⟨neg, ip, none, none⟩
  else if s.head? = some 0x2E then
    let rest := s.tail
    let nf := win rest
    if nf = 0 ∨ nf = 8 ∨ 15 < i + nf then none
    else if rest.drop nf = [] then
      some ⟨neg, ip, some (ByteString.literal (rest.take nf)), none⟩
    else none
  else none

/-- The word path's `int` arm and its entry to the suffix. -/
def fastBody (neg : Bool) (l : List UInt8) : Option Decimal :=
  let n1 := win l
  if n1 = 0 then none
  else if l.head? = some 0x30 ∧ n1 ≠ 1 then none
  else if n1 < 8 then fastSuffix neg l n1
  else
    let n2 := win (l.drop 8)
    if n2 = 8 then
      if l.length = 16 then fastSuffix neg l 16 else none
    else fastSuffix neg l (8 + n2)

/-- `num_carried_fast`'s decision and its carried decomposition.  The
eighteen-byte bound and the sign are the C's; `fastBody` reads from the first
byte after the sign, as the C's `p + i` does. -/
def fastModel (l : List UInt8) : Option Decimal :=
  if l.length = 0 ∨ 18 < l.length then none
  else if l.head? = some 0x2D then
    if l.tail = [] then none else fastBody true l.tail
  else fastBody false l

/-- The word path accepts the lexeme. -/
def fastAccepts (bs : Bytes) : Bool := (fastModel bs.data.toList).isSome

/-! ### List facts about the digit runs

`takeWhile`/`dropWhile` are the model's runs, so the soundness proof is about
the prefix they cut.  These four lemmas are the whole of it: the run's bytes are
digits, its length is at most the list's, the drop at the run's length is the
`dropWhile`, and the take at that length is the `takeWhile`. -/

theorem length_takeWhile_le (p : UInt8 → Bool) :
    ∀ l : List UInt8, (l.takeWhile p).length ≤ l.length
  | [] => by simp
  | b :: t => by
      by_cases h : p b = true
      · rw [List.takeWhile_cons, if_pos h]
        simp only [List.length_cons]
        have := length_takeWhile_le p t
        omega
      · rw [List.takeWhile_cons, if_neg h]
        simp

theorem mem_takeWhile {p : UInt8 → Bool} :
    ∀ {l : List UInt8} {x : UInt8}, x ∈ l.takeWhile p → p x = true
  | b :: t, x, hx => by
      by_cases h : p b = true
      · rw [List.takeWhile_cons, if_pos h, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h
        · exact mem_takeWhile hx
      · rw [List.takeWhile_cons, if_neg h] at hx
        exact absurd hx (List.not_mem_nil)
  | [], x, hx => absurd hx (List.not_mem_nil)

theorem drop_length_takeWhile (p : UInt8 → Bool) :
    ∀ l : List UInt8, l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | b :: t => by
      by_cases h : p b = true
      · rw [List.takeWhile_cons, if_pos h, List.dropWhile_cons, if_pos h]
        simp only [List.length_cons]
        rw [List.drop_succ_cons, drop_length_takeWhile p t]
      · rw [List.takeWhile_cons, if_neg h, List.dropWhile_cons, if_neg h]
        rfl

theorem take_length_takeWhile (p : UInt8 → Bool) :
    ∀ l : List UInt8, l.take (l.takeWhile p).length = l.takeWhile p
  | [] => rfl
  | b :: t => by
      by_cases h : p b = true
      · rw [List.takeWhile_cons, if_pos h]
        simp only [List.length_cons]
        rw [List.take_succ_cons, take_length_takeWhile p t]
      · rw [List.takeWhile_cons, if_neg h]
        rfl

/-- A prefix of at most the run length consists of digits. -/
theorem digits_of_take_win {l : List UInt8} {n : Nat}
    (h : n ≤ (l.takeWhile IsDigitB).length) :
    ∀ x ∈ l.take n, IsDigitB x = true := by
  have ht : l.take n = (l.takeWhile IsDigitB).take n := by
    rw [← take_length_takeWhile IsDigitB l, List.take_take, Nat.min_eq_left h]
  rw [ht]
  intro x hx
  exact mem_takeWhile (List.mem_of_mem_take hx)


/-- A take at the run's length is the digit run. -/
theorem digits_of_index_eq {l : List UInt8} {i : Nat}
    (hi : i = (l.takeWhile IsDigitB).length) : ∀ b ∈ l.take i, IsDigitB b = true := by
  intro b hb
  rw [hi, take_length_takeWhile] at hb
  exact mem_takeWhile hb

/-! ### The sign as a list, and literals -/

/-- The lexeme's bytes with the sign, as a list. -/
def signL (neg : Bool) (l : List UInt8) : List UInt8 := if neg then 0x2D :: l else l

@[simp] theorem signL_true (l : List UInt8) : signL true l = 0x2D :: l := rfl

@[simp] theorem signL_false (l : List UInt8) : signL false l = l := rfl

/-- `literal` distributes over `++`. -/
theorem literal_append (a b : List UInt8) :
    ByteString.literal a ++ ByteString.literal b = ByteString.literal (a ++ b) := by
  have h : (ByteString.literal a ++ ByteString.literal b).toList =
      (ByteString.literal (a ++ b)).toList := by
    rw [ByteString.toList_append, ByteString.toList_literal, ByteString.toList_literal,
      ByteString.toList_literal]
  rw [← ByteString.literal_toList (ByteString.literal a ++ ByteString.literal b),
    ← ByteString.literal_toList (ByteString.literal (a ++ b)), h]

theorem isDigitB_spec {b : UInt8} (h : IsDigitB b = true) : 0x30 ≤ b ∧ b ≤ 0x39 := by
  have h' := h
  simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'

/-- A list of digit bytes is a `*DIGIT` run. -/
theorem digits0_literal_of_forall :
    ∀ {l : List UInt8}, (∀ b ∈ l, IsDigitB b = true) → Digits0 (ByteString.literal l)
  | [], _ => .nil
  | b :: t, h => by
      rw [ByteString.literal_cons]
      exact .more (h b (List.mem_cons_self))
        (digits0_literal_of_forall fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A nonempty list of digit bytes is a `1*DIGIT` run. -/
theorem digits_literal_of_forall {l : List UInt8} (hne : l ≠ [])
    (h : ∀ b ∈ l, IsDigitB b = true) : Digits (ByteString.literal l) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b t =>
      rw [ByteString.literal_cons]
      cases t with
      | nil => exact .one (h b (List.mem_cons_self))
      | cons c cs =>
          exact .more (h b (List.mem_cons_self))
            (digits_literal_of_forall (by simp)
              fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ### The word path's accepted shapes

`SuffixOK l i fr` is what survives of the lexeme after the `int` run: the end,
or a `.` whose nonempty digit run reaches it.  It is the grammar's `[ frac ]`
for a lexeme with no exponent, and the emitted expression's `fdig`. -/

def SuffixOK (l : List UInt8) (i : Nat) (fr : Option Bytes) : Prop :=
  (l.drop i = [] ∧ fr = none) ∨
    ∃ (rest : List UInt8) (nf : Nat),
      l.drop i = 0x2E :: rest ∧ fr = some (ByteString.literal (rest.take nf)) ∧
        0 < (rest.take nf).length ∧
          (∀ b ∈ rest.take nf, IsDigitB b = true) ∧ rest.drop nf = [] ∧
            i + nf ≤ 15 ∧ nf ≤ 8 ∧ nf ≤ rest.length

/-- A `takeWhile` past a digit prefix is the same run's tail. -/
theorem takeWhile_drop_of_prefix (p : UInt8 → Bool) :
    ∀ (l : List UInt8) (k : Nat), (∀ x ∈ l.take k, p x = true) →
      (l.drop k).takeWhile p = (l.takeWhile p).drop k
  | [], k, _ => by cases k <;> rfl
  | b :: t, 0, _ => rfl
  | b :: t, k + 1, h => by
      have hb : p b = true := h b (by simp [List.take_succ_cons])
      have ht : ∀ x ∈ t.take k, p x = true := by
        intro x hx
        exact h x (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem b hx)
      rw [List.drop_succ_cons, List.takeWhile_cons, if_pos hb, List.drop_succ_cons]
      exact takeWhile_drop_of_prefix p t k ht

/-- The suffix arm's output is the decomposition its inputs name. -/
theorem fastSuffix_spec {neg : Bool} {l : List UInt8} {i : Nat} {d : Decimal}
    (h : fastSuffix neg l i = some d) :
    ∃ fr, d = ⟨neg, ByteString.literal (l.take i), fr, none⟩ ∧ SuffixOK l i fr := by
  unfold fastSuffix at h
  dsimp only at h
  by_cases hs : l.drop i = []
  · rw [if_pos hs] at h
    refine ⟨none, ?_, ?_⟩
    · simp only [Option.some.injEq] at h; exact h.symm
    · exact Or.inl ⟨hs, rfl⟩
  · rw [if_neg hs] at h
    by_cases hhead : (l.drop i).head? = some 0x2E
    · rw [if_pos hhead] at h
      obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hhead
      have htail : (l.drop i).tail = ys := by rw [hys]; rfl
      rw [htail] at h
      by_cases h0 : win ys = 0 ∨ win ys = 8 ∨ 15 < i + win ys
      · rw [if_pos h0] at h; simp at h
      · rw [if_neg h0] at h
        by_cases hd2 : ys.drop (win ys) = []
        · rw [if_pos hd2] at h
          simp only [Option.some.injEq] at h
          refine ⟨some (ByteString.literal (ys.take (win ys))), ?_, ?_⟩
          · exact h.symm
          · have hnf : 0 < win ys := by omega
            have hylen : 0 < ys.length := by
              by_contra hle
              have hz : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hz
              simp [win] at hnf
            refine Or.inr ⟨ys, win ys, hys, rfl, ?_, ?_, hd2, ?_, ?_, ?_⟩
            · rw [List.length_take]; omega
            · exact digits_of_take_win (Nat.min_le_right 8 _)
            · omega
            · exact Nat.min_le_left 8 _
            · have h1 : win ys ≤ (ys.takeWhile IsDigitB).length := Nat.min_le_right 8 _
              have h2 : (ys.takeWhile IsDigitB).length ≤ ys.length := length_takeWhile_le _ _
              omega
        · rw [if_neg hd2] at h; simp at h
    · rw [if_neg hhead] at h; simp at h

/-- The word path's `int` arm: on acceptance the run it cut is the lexeme's
whole digit run, its first byte is the grammar's `int` lead (or the single
`0`), and the suffix is `SuffixOK`. -/
theorem fastBody_spec {neg : Bool} {l : List UInt8} {d : Decimal}
    (h : fastBody neg l = some d) :
    ∃ i fr, i = (l.takeWhile IsDigitB).length ∧ 1 ≤ i ∧
      (∀ b ∈ l.take i, IsDigitB b = true) ∧
      (l.head? = some 0x30 → i = 1) ∧
      d = ⟨neg, ByteString.literal (l.take i), fr, none⟩ ∧ SuffixOK l i fr := by
  unfold fastBody at h
  dsimp only at h
  by_cases h0 : win l = 0
  · rw [if_pos h0] at h; simp at h
  · rw [if_neg h0] at h
    by_cases hz : l.head? = some 0x30 ∧ win l ≠ 1
    · rw [if_pos hz] at h; simp at h
    · rw [if_neg hz] at h
      have hz' : l.head? = some 0x30 → win l = 1 := by
        intro hh; by_contra hne; exact hz ⟨hh, hne⟩
      by_cases hlt : win l < 8
      · rw [if_pos hlt] at h
        obtain ⟨fr, hd, hsuf⟩ := fastSuffix_spec h
        have hR : win l = (l.takeWhile IsDigitB).length := by
          unfold win at hlt ⊢
          exact Nat.min_eq_right (by omega)
        refine ⟨win l, fr, hR, by omega, ?_, ?_, hd, hsuf⟩
        · exact digits_of_index_eq hR
        · intro hh; exact hz' hh
      · rw [if_neg hlt] at h
        have hle : win l ≤ 8 := by unfold win; exact Nat.min_le_left _ _
        have hwin8 : win l = 8 := by omega
        have hR8 : 8 ≤ (l.takeWhile IsDigitB).length := by
          have hmin : min 8 (l.takeWhile IsDigitB).length = 8 := hwin8
          omega
        have hpre : ∀ b ∈ l.take 8, IsDigitB b = true :=
          digits_of_take_win (l := l) (n := 8) hR8
        have hdrop : (l.drop 8).takeWhile IsDigitB = (l.takeWhile IsDigitB).drop 8 :=
          takeWhile_drop_of_prefix IsDigitB l 8 hpre
        have hR' : ((l.drop 8).takeWhile IsDigitB).length =
            (l.takeWhile IsDigitB).length - 8 := by
          rw [hdrop, List.length_drop]
        by_cases hn2 : win (l.drop 8) = 8
        · rw [if_pos hn2] at h
          by_cases hlen : l.length = 16
          · rw [if_pos hlen] at h
            obtain ⟨fr, hd, hsuf⟩ := fastSuffix_spec h
            have hR16 : (l.takeWhile IsDigitB).length = 16 := by
              have h1 : 8 ≤ ((l.drop 8).takeWhile IsDigitB).length := by
                have hmin : min 8 ((l.drop 8).takeWhile IsDigitB).length = 8 := hn2
                omega
              have h2 : (l.takeWhile IsDigitB).length ≤ l.length := length_takeWhile_le _ _
              omega
            have hR : 16 = (l.takeWhile IsDigitB).length := hR16.symm
            refine ⟨16, fr, hR, by omega, ?_, ?_, hd, hsuf⟩
            · exact digits_of_index_eq hR
            · intro hh; have := hz' hh; omega
          · rw [if_neg hlen] at h; simp at h
        · rw [if_neg hn2] at h
          obtain ⟨fr, hd, hsuf⟩ := fastSuffix_spec h
          have hn2lt : win (l.drop 8) < 8 := by
            unfold win at hn2 ⊢; omega
          have hR'eq : win (l.drop 8) = ((l.drop 8).takeWhile IsDigitB).length := by
            unfold win at hn2lt ⊢
            exact Nat.min_eq_right (by omega)
          have hR : 8 + win (l.drop 8) = (l.takeWhile IsDigitB).length := by
            rw [hR'eq, hR']; omega
          refine ⟨8 + win (l.drop 8), fr, hR, by omega, ?_, ?_, hd, hsuf⟩
          · exact digits_of_index_eq hR
          · intro hh; have := hz' hh; omega

/-! ### The accepted lexeme is the grammar's

The `int` part is `IntPart` (a single `0`, or a `1`–`9` lead and a digit
tail), the fraction is a nonempty `1*DIGIT` run, and the endpoints are the
lexeme's own, so the derivation is `NumBody.frac`'s. -/

theorem intPart_of_parts {l : List UInt8} {i : Nat}
    (hlen : i ≤ l.length)
    (hpos : 1 ≤ i)
    (hdig : ∀ b ∈ l.take i, IsDigitB b = true)
    (hzero : l.head? = some 0x30 → i = 1) :
    IntPart (ByteString.literal (l.take i)) := by
  cases l with
  | nil => simp at hlen; omega
  | cons b t =>
      have hb_mem : b ∈ (b :: t).take i := by
        cases i with
        | zero => omega
        | succ k => rw [List.take_succ_cons]; exact List.mem_cons_self
      have hb : IsDigitB b = true := hdig b hb_mem
      have hb' := isDigitB_spec hb
      by_cases h0 : b = 0x30
      · have hi : i = 1 := hzero (by simp [h0])
        subst hi
        rw [List.take_succ_cons, List.take_zero, ByteString.literal_cons, h0]
        exact IntPart.zero
      · have h1 : (0x31 : UInt8) ≤ b := by
          show (0x31 : Nat) ≤ b.toNat
          have hge : (0x30 : Nat) ≤ b.toNat := hb'.1
          have hne : b.toNat ≠ 0x30 := by
            intro hh; exact h0 (UInt8.toNat_inj.mp hh)
          omega
        have h2 : b ≤ 0x39 := hb'.2
        cases i with
        | zero => omega
        | succ k =>
            rw [List.take_succ_cons, ByteString.literal_cons]
            refine IntPart.lead h1 h2 ?_
            exact digits0_literal_of_forall fun x hx =>
              hdig x (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem b hx)

theorem rfc_of_parts {neg : Bool} {l : List UInt8} {i : Nat} {fr : Option Bytes}
    (hlen : i ≤ l.length)
    (hpos : 1 ≤ i)
    (hdig : ∀ b ∈ l.take i, IsDigitB b = true)
    (hzero : l.head? = some 0x30 → i = 1)
    (hsuf : SuffixOK l i fr) :
    RfcNumber (ByteString.literal (signL neg l)) := by
  have hip : IntPart (ByteString.literal (l.take i)) := intPart_of_parts hlen hpos hdig hzero
  have hsplit : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  rcases hsuf with ⟨hd, hfr⟩ | ⟨rest, nf, hd, hfs, hne, hdigs, hdrop, _h15, _hnf8, _hnfl⟩
  · subst hfr
    have hl : l = l.take i := by
      have h := hsplit
      rw [hd, List.append_nil] at h
      exact h
    have hbody : NumBody (ByteString.literal (l.take i)) := NumBody.plain hip
    cases neg
    · rw [signL_false, hl]
      exact RfcNumber.pos hbody
    · rw [signL_true, ByteString.literal_cons, hl]
      exact RfcNumber.neg hbody
  · obtain ⟨fs, hfsr⟩ : ∃ fs, fr = some fs := ⟨_, hfs⟩
    subst hfsr
    have hfs' : fs = ByteString.literal (rest.take nf) := by
      simpa using hfs
    subst hfs'
    have hl : l = l.take i ++ (0x2E :: rest) := by
      have h := hsplit
      rw [hd] at h
      exact h
    have hrest : rest = rest.take nf := by
      have h := List.take_append_drop nf rest
      rw [hdrop, List.append_nil] at h
      exact h.symm
    have hrest_lit : ByteString.literal rest =
        ByteString.literal (rest.take nf) := congrArg ByteString.literal hrest
    have hf : Digits (ByteString.literal (rest.take nf)) :=
      digits_literal_of_forall (by intro hc; rw [hc] at hne; simp at hne) hdigs
    have hbody : NumBody (ByteString.literal (l.take i) ++
        (0x2E +: ByteString.literal (rest.take nf))) := NumBody.frac hip hf
    have hbytes : ByteString.literal l = ByteString.literal (l.take i) ++
        (0x2E +: ByteString.literal (rest.take nf)) := by
      conv_lhs => rw [hl]
      rw [← literal_append, ByteString.literal_cons, hrest_lit]
    cases neg
    · rw [signL_false, hbytes]
      exact RfcNumber.pos hbody
    · rw [signL_true, ByteString.literal_cons, hbytes]
      exact RfcNumber.neg hbody

theorem fastBody_rfc {neg : Bool} {l : List UInt8} {d : Decimal}
    (h : fastBody neg l = some d) :
    RfcNumber (ByteString.literal (signL neg l)) := by
  obtain ⟨i, fr, hi, hpos, hdig, hzero, _hd, hsuf⟩ := fastBody_spec h
  have hlen : (l.takeWhile IsDigitB).length ≤ l.length := length_takeWhile_le _ _
  rw [hi] at hpos hdig hzero hsuf
  exact rfc_of_parts hlen hpos hdig hzero hsuf

theorem fastModel_sound {l : List UInt8} {d : Decimal}
    (h : fastModel l = some d) : RfcNumber (ByteString.literal l) := by
  unfold fastModel at h
  by_cases hl : l.length = 0 ∨ 18 < l.length
  · rw [if_pos hl] at h; simp at h
  · rw [if_neg hl] at h
    by_cases hhead : l.head? = some 0x2D
    · rw [if_pos hhead] at h
      obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hhead
      have htail : l.tail = ys := by rw [hys]; rfl
      rw [htail] at h
      by_cases hr : ys = []
      · rw [if_pos hr] at h; simp at h
      · rw [if_neg hr] at h
        have : RfcNumber (ByteString.literal (signL true ys)) := fastBody_rfc h
        rw [signL_true] at this
        have hlit : ByteString.literal l = ByteString.literal (0x2D :: ys) := congrArg _ hys
        rw [hlit, ByteString.literal_cons]
        exact this
    · rw [if_neg hhead] at h
      simpa only [signL_false] using fastBody_rfc h

/-! ### The carried value

The word path's accepted decimal is a tier-1 lexeme: no exponent, a digit run
whose total length is at most fifteen, and a fraction of at most eight digits.
`fastBody_facts` reads that off the model; `fastBinary` is the emitted
expression's one rounding at those operands; `fastBinary_eq_strtodSpec` is the
value-level equality. -/

open LeanLLVM.StrtodReader
open LeanLLVM.StrtodRefine

theorem fastBody_ex_none {neg : Bool} {l : List UInt8} {d : Decimal}
    (h : fastBody neg l = some d) : d.ex = none := by
  obtain ⟨i, fr, _, _, _, _, hd, _⟩ := fastBody_spec h
  rw [hd]

theorem fastModel_ex_none {l : List UInt8} {d : Decimal}
    (h : fastModel l = some d) : d.ex = none := by
  unfold fastModel at h
  by_cases hl : l.length = 0 ∨ 18 < l.length
  · rw [if_pos hl] at h; simp at h
  · rw [if_neg hl] at h
    by_cases hhead : l.head? = some 0x2D
    · rw [if_pos hhead] at h
      by_cases hr : l.tail = []
      · rw [if_pos hr] at h; simp at h
      · rw [if_neg hr] at h; exact fastBody_ex_none h
    · rw [if_neg hhead] at h; exact fastBody_ex_none h

theorem fastBody_facts {neg : Bool} {l : List UInt8} {d : Decimal}
    (h : fastBody neg l = some d) :
    d.ex = none ∧ d.wellFormed ∧
      (∀ fs, d.fr = some fs →
        digitCount d ≤ 15 ∧ -22 ≤ eff d ∧ eff d ≤ 22) := by
  obtain ⟨i, fr, hi, hpos, hdig, hzero, hd, hsuf⟩ := fastBody_spec h
  have hlen : i ≤ l.length := by rw [hi]; exact length_takeWhile_le _ _
  have hip : IntPart (ByteString.literal (l.take i)) := intPart_of_parts hlen hpos hdig hzero
  subst hd
  have hwf : (⟨neg, ByteString.literal (l.take i), fr, none⟩ : Decimal).wellFormed := by
    refine ⟨hip, ?_, ?_⟩
    · intro fs hfs
      rcases hsuf with ⟨_, hfr⟩ | ⟨rest, nf, _, hfs2, hne, hdigs, _, _, _, _⟩
      · rw [hfr] at hfs; simp at hfs
      · rw [hfs2] at hfs
        injection hfs with hfs3
        subst hfs3
        exact digits_literal_of_forall (by intro hc; rw [hc] at hne; simp at hne) hdigs
    · intro s ds hex; simp at hex
  refine ⟨rfl, hwf, ?_⟩
  intro fs hfs
  rcases hsuf with ⟨_, hfr⟩ | ⟨rest, nf, _, hfs2, hne, hdigs, _, h15, hnf8, hnfl⟩
  · rw [hfr] at hfs; simp at hfs
  · rw [hfs2] at hfs
    injection hfs with hfs3
    subst hfs3
    have hiplen : (ByteString.literal (l.take i)).length = i := by
      rw [ByteString.length_eq_size, ByteString.size_literal, List.length_take,
        Nat.min_eq_left hlen]
    have hnflen : (ByteString.literal (rest.take nf)).length = nf := by
      rw [ByteString.length_eq_size, ByteString.size_literal, List.length_take,
        Nat.min_eq_left hnfl]
    have hfrd : (fr.getD ByteString.empty).length = nf := by
      rw [hfs2]; simpa using hnflen
    refine ⟨?_, ?_, ?_⟩
    · simp only [digitCount, intDigits, fracDigits, hiplen, hfrd]; omega
    · simp only [eff, expValue, fracDigits, hfrd]; omega
    · simp only [eff, expValue, fracDigits, hfrd]; omega

theorem fastModel_facts {l : List UInt8} {d : Decimal}
    (h : fastModel l = some d) :
    d.ex = none ∧ d.wellFormed ∧
      (∀ fs, d.fr = some fs →
        digitCount d ≤ 15 ∧ -22 ≤ eff d ∧ eff d ≤ 22) := by
  unfold fastModel at h
  by_cases hl : l.length = 0 ∨ 18 < l.length
  · rw [if_pos hl] at h; simp at h
  · rw [if_neg hl] at h
    by_cases hhead : l.head? = some 0x2D
    · rw [if_pos hhead] at h
      by_cases hr : l.tail = []
      · rw [if_pos hr] at h; simp at h
      · rw [if_neg hr] at h; exact fastBody_facts h
    · rw [if_neg hhead] at h; exact fastBody_facts h

/-- The word path's accepted lexeme is a tier-1 lexeme. -/
theorem fastModel_tier1 {l : List UInt8} {d : Decimal}
    (h : fastModel l = some d) (hf : d.fr.isSome) : Tier1 d := by
  obtain ⟨_hex, _hwf, hcl⟩ := fastModel_facts h
  obtain ⟨fs, hfsr⟩ : ∃ fs, d.fr = some fs := by
    cases hfr : d.fr with
    | none => simp [hfr] at hf
    | some fs => exact ⟨fs, rfl⟩
  exact hcl fs hfsr

/-- The one rounding of the exact value `mant / 10 ^ fdig`, in the
specification's encoding.  This is the emitted expression's arithmetic once both
operands are exact; that the emitted expression *is* this rounding is
`emittedDiv_eq_fastBinary`, at the class where the C's guard puts it. -/
def fastBinary (neg : Bool) (mant fdig : Nat) : Binary64 :=
  StrtodTier1.binOf (roundMag (mant * 2 ^ 1074) (10 ^ fdig)) neg

/-- With no exponent the lexeme's exact value in ticks is `mantissa / 10 ^ fdig`. -/
theorem ticks_of_ex_none (d : Decimal) (hex : d.ex = none) :
    d.ticks = (d.mantissa * 2 ^ 1074, 10 ^ (d.fr.getD ByteString.empty).length) := by
  unfold Decimal.ticks Decimal.exponent
  rw [hex]
  dsimp only
  by_cases hn : (d.fr.getD ByteString.empty).length = 0
  · rw [if_pos (by omega : (0 : Int) ≤ 0 - ((d.fr.getD ByteString.empty).length : Int))]
    rw [ByteString.length_eq_size] at hn
    simp [hn]
  · rw [if_neg (by omega : ¬ (0 : Int) ≤ 0 - ((d.fr.getD ByteString.empty).length : Int))]
    simp [Int.natAbs_natCast]

theorem fastBinary_eq_strtodSpec (d : Decimal) (hex : d.ex = none) :
    fastBinary d.neg d.mantissa ((d.fr.getD ByteString.empty).length) = strtodSpec d := by
  unfold fastBinary
  rw [StrtodTier1.strtodSpec_eq_binOf, ticks_of_ex_none d hex]

/-- The emitted word path's mantissa, as its two eight-byte windows compute it.
The definition is not given: the C is `numf_digits8`'s packed multiply. -/
opaque emittedMantissa : List UInt8 → Nat

/-- **The packed digit run.**  `numf_digits8`'s `_mm_maddubs_epi16`/
`_mm_madd_epi16` pair, the `raw = low * 10000 + high` pack and the
`NUMF_DIGIT_BIAS[n]` subtraction return the decimal value of the digit run the
model reads.  The proposition is the value identity — `emittedMantissa l`, the
C's arithmetic, equals `d.mantissa`, the model's — and what would prove it is
that instruction sequence's semantics.  No declaration in this tree states that
sequence for this form: the bias is subtracted after the multiply, and the
operand is a shifted word of `n` lanes.  The stage-2 `num_d8_el1` proof
(`JsonStage2NumFastCalleeD8.numD8Product_eq`,
`numD8_d8Value_of_digits`) is the same multiply pair with the bias subtracted
per byte before it, on eight unshifted lanes, so it does not close this
obligation.  The measured agreement over 568,888 lexemes
(`docs/json-python-delivery.md`) is corroboration, not a proof. -/
def PackedDigitRun : Prop :=
  ∀ (l : List UInt8) (d : Decimal), fastModel l = some d →
    emittedMantissa l = d.mantissa

/-- **The fast path's conversion is `strtodSpec`.**  Under the packed digit run
and on a decimal the word path decides, the emitted expression's one rounding
at `(mant, fdig)` is the specification's reading of the lexeme. -/
theorem fastConversion_eq_strtodSpec (hpack : PackedDigitRun)
    {l : List UInt8} {d : Decimal} (h : fastModel l = some d)
    (hf : d.fr.isSome) :
    fastBinary d.neg (emittedMantissa l) (fracDigits d) = strtodSpec d := by
  rw [hpack l d h]
  exact fastBinary_eq_strtodSpec d (fastModel_ex_none h)

/-! ### The consumer's check is the grammar

`fastAccepts` is the word path's decision; `reader` is the general form's
validation (the same three loops `num_scan` runs).  The consumer accepts when
either does, and that is `RfcNumber` on every byte string. -/

theorem fastAccepts_sound {bs : Bytes} (h : fastAccepts bs = true) : RfcNumber bs := by
  unfold fastAccepts at h
  cases hf : fastModel bs.data.toList with
  | none => simp [hf] at h
  | some d =>
      have hs := fastModel_sound hf
      rwa [← ByteString.literal_data_toList bs] at hs

/-- The delivery consumer's number check: the word path or the general form. -/
def numCarriedValidator (bs : Bytes) : Bool :=
  fastAccepts bs || (reader bs).isSome

/-- **The consumer's number check is `Spec.RfcNumber`**, on every byte string. -/
theorem numCarriedValidator_iff (bs : Bytes) :
    numCarriedValidator bs = true ↔ RfcNumber bs := by
  unfold numCarriedValidator
  rw [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact fastAccepts_sound h
    · cases hr : reader bs with
      | none => simp [hr] at h
      | some d => exact reader_sound hr
  · intro hr
    exact Or.inr (reader_complete hr)

/-! ### The emitted expression, at the `#else` arm

`num_carried_fast` converts `mant` to `double`, indexes the double table
`NUMF_EL1_POW10` at `neg_frac`, divides, and negates on the sign.  This is the
`#else` arm of the C (`FLAT_NUM_EL = 0`, `tape_flat_walk.c:522-526`).  The
`FLAT_NUM_EL = 1` build calls `num_el_el1` instead and is a different
expression: the stage-2 Eisel-Lemire modules model it, not this one.

`emittedDiv` below is that expression in the tree's vocabulary: the integer
conversion and the table entry are `roundMag` at their exact tick values, the
divide is the quotient of the two converted operands' values rounded once, and
the sign is applied to the encoding.  `LeanLLVM.Binary64`'s `fdivBits` performs
the same division at bit level.

The operand class matters.  At `mant < 2 ^ 53` and `fdig ≤ 22` both conversions
are exact, so the expression is one rounding of `mant / 10 ^ fdig` and
`emittedDiv_eq_fastBinary` proves it is `fastBinary`'s rounding.  Above `2 ^ 53`
the conversion of `mant` rounds before the divide, and the equality is not true
of the C; the emitted code does not reach that class, because its own guard
rejects `idig + fdig > 15` and `fdig > 22` before the expression
(`tape_flat_walk.c:505`). -/

/-- `(double)mant`: the emitted integer-to-double conversion, as a magnitude.
`roundMag` at the integer's tick value is one correctly rounded conversion, and
below `2 ^ 53` there is nothing to round (`roundMag_exact`). -/
def toDoubleMag (mant : Nat) : Mag := roundMag (mant * 2 ^ 1074) 1

/-- `NUMF_EL1_POW10[fdig]`: the table entry, as a magnitude.  The entry is the
decimal literal `10 ^ fdig` converted once, which for `fdig ≤ 22` is exact
(`roundMag_exact_pow10`, `StrtodTier1.five_pow_lt`). -/
def pow10Mag (fdig : Nat) : Mag := roundMag (10 ^ fdig * 2 ^ 1074) 1

/-- The exact tick pair of a finite magnitude.  The callers use finite operands
only, and the equality below establishes that for the emitted class. -/
def magTicks : Mag → Nat × Nat
  | .inf => (0, 1)
  | .fin c => (c.ticks, 1)

/-- The emitted divide: the quotient of the two converted operands' values,
rounded once.  The quotient's tick count is `Pa * 2 ^ 1074 * Db / (Da * Pb)`,
the same tick shift `fdivBits` carries. -/
def divMag (a b : Mag) : Mag :=
  roundMag ((magTicks a).1 * 2 ^ 1074 * (magTicks b).2)
    ((magTicks a).2 * (magTicks b).1)

/-- The `#else` arm's value: `(double)mant / NUMF_EL1_POW10[fdig]`, negated on
the sign. -/
def emittedDiv (neg : Bool) (mant fdig : Nat) : Binary64 :=
  StrtodTier1.binOf (divMag (toDoubleMag mant) (pow10Mag fdig)) neg

/-- Below `2 ^ 53` the integer conversion rounds nothing. -/
theorem magTicks_toDoubleMag {mant : Nat} (hm : mant < 2 ^ 53) :
    magTicks (toDoubleMag mant) = (mant * 2 ^ 1074, 1) := by
  rcases Nat.eq_zero_or_pos mant with rfl | hpos
  · have h : toDoubleMag 0 = .fin ⟨0, 0⟩ := by
      unfold toDoubleMag
      rw [Nat.zero_mul]
      exact roundMag_zero (by decide)
    rw [h]
    show ((⟨0, 0⟩ : Code).ticks, 1) = (0 * 2 ^ 1074, (1 : Nat))
    simp [Code.ticks]
  · obtain ⟨c, hc, -, ht⟩ := LeanLLVM.Refinement.NumFastTier1.roundMag_exact hpos hm
    unfold toDoubleMag
    rw [hc]
    show (c.ticks, 1) = (mant * 2 ^ 1074, (1 : Nat))
    rw [ht]

/-- For `fdig ≤ 22` the table entry rounds nothing. -/
theorem magTicks_pow10Mag {fdig : Nat} (hk : fdig ≤ 22) :
    magTicks (pow10Mag fdig) = (10 ^ fdig * 2 ^ 1074, 1) := by
  obtain ⟨c, hc, -, ht⟩ := LeanLLVM.Refinement.NumFastTier1.roundMag_exact_pow10 hk
  unfold pow10Mag
  rw [hc]
  show (c.ticks, 1) = (10 ^ fdig * 2 ^ 1074, (1 : Nat))
  rw [ht]

/-- **The emitted expression is `fastBinary` at the emitted class.**  Both
conversions are exact, so the divide is one rounding of `mant / 10 ^ fdig` and
`fastBinary` is that rounding.  This is the platform statement restricted to
where the C's own guard admits: above `2 ^ 53` the emitted conversion rounds
first and the equality is not a fact about the C. -/
theorem emittedDiv_eq_fastBinary (neg : Bool) {mant fdig : Nat}
    (hm : mant < 2 ^ 53) (hk : fdig ≤ 22) :
    emittedDiv neg mant fdig = fastBinary neg mant fdig := by
  unfold emittedDiv fastBinary divMag
  rw [magTicks_toDoubleMag hm, magTicks_pow10Mag hk]
  have hd1 : 0 < 1 * (10 ^ fdig * 2 ^ 1074) := by
    have h10 : 0 < (10 : Nat) ^ fdig := Nat.pow_pos (by decide)
    have h2 : 0 < (2 : Nat) ^ 1074 := Nat.two_pow_pos 1074
    exact Nat.mul_pos (by decide : 0 < 1) (Nat.mul_pos h10 h2)
  have hd2 : 0 < (10 : Nat) ^ fdig := Nat.pow_pos (by decide)
  have hratio : ((mant * 2 ^ 1074) * 2 ^ 1074 * 1) * 10 ^ fdig =
      (mant * 2 ^ 1074) * (1 * (10 ^ fdig * 2 ^ 1074)) := by
    rw [Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc (mant * 2 ^ 1074) (2 ^ 1074) (10 ^ fdig),
      Nat.mul_comm (2 ^ 1074) (10 ^ fdig)]
  exact congrArg (fun m => StrtodTier1.binOf m neg)
    (roundMag_eq_of_ratio (P₁ := (mant * 2 ^ 1074) * 2 ^ 1074 * 1)
      (d₁ := 1 * (10 ^ fdig * 2 ^ 1074)) (P₂ := mant * 2 ^ 1074)
      (d₂ := 10 ^ fdig) hd1 hd2 hratio)

/-- The word path's decimals sit in the emitted expression's exact-operand
class: at most fifteen digits make `mant < 2 ^ 53` (`StrtodTier1.mantissa_lt`),
and with no exponent `eff ≥ -22` makes the fraction's digit count at most 22. -/
theorem fastModel_emittedClass {l : List UInt8} {d : Decimal}
    (h : fastModel l = some d) (hf : d.fr.isSome) :
    d.mantissa < 2 ^ 53 ∧ fracDigits d ≤ 22 := by
  obtain ⟨hex, hwf, hcl⟩ := fastModel_facts h
  obtain ⟨fs, hfs⟩ : ∃ fs, d.fr = some fs := by
    cases hfr : d.fr with
    | none => simp [hfr] at hf
    | some fs => exact ⟨fs, rfl⟩
  obtain ⟨hnd, hlo, -⟩ := hcl fs hfs
  have hmant : d.mantissa < 2 ^ 53 := StrtodTier1.mantissa_lt hwf hnd
  have hfdig : fracDigits d = fs.length := by
    unfold fracDigits
    rw [hfs]
    rfl
  have heff : eff d = -(fracDigits d : Int) := by
    unfold eff expValue
    rw [hex]
    simp
  have h22 : (fracDigits d : Int) ≤ 22 := by omega
  exact ⟨hmant, by omega⟩

/-- **The emitted conversion is `strtodSpec`**, under the packed digit run.
This is `fastBinary_eq_strtodSpec` at the emitted expression, with the operand
class the C's guard establishes: `digitCount ≤ 15` gives `mant < 2 ^ 53`
(`StrtodTier1.mantissa_lt`) and `eff ≥ -22` gives `fdig ≤ 22`. -/
theorem emittedConversion_eq_strtodSpec (hpack : PackedDigitRun)
    {l : List UInt8} {d : Decimal} (h : fastModel l = some d)
    (hf : d.fr.isSome) :
    emittedDiv d.neg (emittedMantissa l) (fracDigits d) = strtodSpec d := by
  obtain ⟨hm, hk⟩ := fastModel_emittedClass h hf
  rw [hpack l d h, emittedDiv_eq_fastBinary d.neg hm hk]
  exact fastBinary_eq_strtodSpec d (fastModel_ex_none h)

/-
**The gaps, named rather than hidden.**

*The packed digit run.*  `PackedDigitRun` is the obligation
`emittedMantissa l = d.mantissa`; the definition says why no in-tree
declaration discharges it for the emitted form.

*The slow path's text is not related to the model.*  `num_carried_slow`
(`tape_flat_walk.c:547`) is a separate copy of `num_scan`'s three loops, and
`StrtodReader.reader` is the model of `num_scan`.  No theorem in this tree
relates the copy to the model, so `numCarriedValidator_iff` reads the slow path
through the model: the assumption is that the copy accepts exactly the model's
lexemes with the same carried decomposition.  The copy's refusal index is not
modelled either.  The measured differential exercises the emitted copy
(`docs/json-python-delivery.md`), which is corroboration, not a proof of the
assumption.

*The infinite-operand convention.*  `magTicks .inf = (0, 1)` and `divMag` on an
infinite operand are a convention outside the proved class; the emitted class
never reaches them because `toDoubleMag` and `pow10Mag` return `.fin` there, but
the definitions are total and the convention is not the emitted quotient.

*The fast path's padded load is informal.*  `win` reads the run with
`takeWhile` on the lexeme, while `numf_leading_digits` counts an eight-byte load;
the two agree because zeros and non-ASCII bytes end the run, and that agreement
is argued, not proved against the emitted load.

*One modelling step is shared with `StrtodTier1`.*  The divide inside
`emittedDiv` is `roundMag`, this tree's name for one correctly rounded binary64
operation; that the hardware's `divsd` returns it is not proved in this tree,
and a proof would need a model of IEEE division that neither module has
(`StrtodTier1`'s header states the same step).  The equality the module now
uses, `emittedDiv_eq_fastBinary`, is proved rather than assumed, and only on
`mant < 2 ^ 53 ∧ fdig ≤ 22` — a superset of the class the C's guard admits, not
every operand.

*Tier 2 and tier 3.*  The general form's tier 2 (the 128-bit Eisel-Lemire
product, `num_el_el1`) and tier 3 (`to_double`) are not proved here.
`StrtodRefine.EmittedConversionRefines` is the obligation, its tier-1 clause is
`StrtodTier1.emittedRefinesOn_tier1`, and its tier-2/tier-3 clauses are named
but not proved.  The witnesses that make tier 2 *not* a single rounding are
`1.0000000000000002` (17 digits, `window = 0`, decided from the high half
alone), `4503599627370496.5` (a `q < 0` tie the kernel refuses to tier 3) and
`2.4703282292062327e-324` (the subnormal range).  They are not counterexamples
to the conversion's value — the measured comparisons find none — but no
single-rounding argument proves tier 2.  The theorem above is therefore stated
for the word path's class and not beyond it.
-/

/-! ### Checks

The model is the C's decision on both sides of its boundary. -/

#guard (fastModel [0x31]).isSome = true
#guard (fastModel [0x2D, 0x31, 0x2E, 0x35]).isSome = true
#guard (fastModel [0x31, 0x32, 0x33, 0x2E, 0x34, 0x35, 0x36]).isSome = true
#guard (fastModel [0x30]).isSome = true
#guard (fastModel [0x30, 0x30]).isSome = false          -- leading zero
#guard (fastModel [0x31, 0x2E]).isSome = false          -- empty fraction
#guard (fastModel [0x31, 0x65, 0x35]).isSome = false    -- exponent: general form
#guard (fastModel [0x31, 0x32, 0x2E, 0x33, 0x78]).isSome = false  -- trailing byte
#guard (fastModel [0x2D]).isSome = false                -- bare sign
#guard fastAccepts (ByteString.literal [0x31]) = true
#guard (fastModel ([0x31,0x32,0x33,0x34,0x35,0x36,0x37,0x38,0x39,0x31,0x32,0x33,0x34,0x35,0x36] : List UInt8)).isSome = true
#guard (fastModel ([0x31,0x32,0x33,0x34,0x35,0x36,0x37,0x38,0x39,0x31,0x32,0x33,0x34,0x35,0x36,0x37] : List UInt8)).isSome = true

/-- Non-triviality: the validator accepts a grammatical decimal by `decide`. -/
theorem validator_accept_witness :
    numCarriedValidator (ByteString.literal [0x31, 0x2E, 0x35]) = true := by decide

/-- Non-triviality: it refuses a leading-zero lexeme by `decide`. -/
theorem validator_reject_witness :
    numCarriedValidator (ByteString.literal [0x30, 0x30]) = false := by decide

/-! ### Axiom footprint

The principal results are pinned by a `#guard_msgs` immediately after them;
every helper they rest on is covered by those pins transitively, so a new
theorem added without a pin is not covered.  A build that admits an axiom
outside `propext`, `Classical.choice` and `Quot.sound` fails here rather than
leaving the claim to a build-log reading. -/

/-- info: 'LeanLLVM.JSON.fastModel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastModel_sound

/-- info: 'LeanLLVM.JSON.fastAccepts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastAccepts_sound

/-- info: 'LeanLLVM.JSON.numCarriedValidator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.numCarriedValidator_iff

/-- info: 'LeanLLVM.JSON.fastBody_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastBody_facts

/-- info: 'LeanLLVM.JSON.fastModel_tier1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastModel_tier1

/-- info: 'LeanLLVM.JSON.fastBinary_eq_strtodSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastBinary_eq_strtodSpec

/-- info: 'LeanLLVM.JSON.fastConversion_eq_strtodSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastConversion_eq_strtodSpec

/-- info: 'LeanLLVM.JSON.magTicks_toDoubleMag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.magTicks_toDoubleMag

/-- info: 'LeanLLVM.JSON.magTicks_pow10Mag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.magTicks_pow10Mag

/-- info: 'LeanLLVM.JSON.emittedDiv_eq_fastBinary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.emittedDiv_eq_fastBinary

/-- info: 'LeanLLVM.JSON.fastModel_emittedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.fastModel_emittedClass

/-- info: 'LeanLLVM.JSON.emittedConversion_eq_strtodSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.emittedConversion_eq_strtodSpec

/-- info: 'LeanLLVM.JSON.validator_accept_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.validator_accept_witness

/-- info: 'LeanLLVM.JSON.validator_reject_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanLLVM.JSON.validator_reject_witness
