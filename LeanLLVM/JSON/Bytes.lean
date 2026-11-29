/-
Byte-level primitives shared by the JSON semantics, the scanners and the
parser.  Nothing here mentions a value, a token, a tape or a limit.

RFC 8259 §2 fixes the whitespace set; RFC 8259 §6 and §7 fix the digit and hex
sets; RFC 7493 §2.1 fixes the character restriction, which is a predicate on
code points and therefore lives here too.

The carrier is one move, not a translation: every definition in the JSON chain
is written over `Bytes`, so the statements are the same sentences over the
carrier that holds the bytes.  No transport theorem from the former
`List UInt8` development to this one is stated or proved, and propositional
identity with it is not claimed — only that the definitions moved together and
that the claims their statements make are the ones they made before.
-/
import LeanLLVM.JSON.ByteString

namespace LeanLLVM.JSON

open ByteString

/-- The proof layer's byte string: the contiguous carrier of `ByteString`, so
`bs[i]?`, `bs.size`, `bs.drop n` and `bs ++ bs'` are the vector's operations and
no statement in this subtree is about a linked list. -/
abbrev Bytes := ByteString

/-- The four JSON whitespace bytes of RFC 8259 §2's `ws` production. -/
def IsSpaceB (b : UInt8) : Bool :=
  decide (b = 0x20) || decide (b = 0x09) || decide (b = 0x0A) || decide (b = 0x0D)

def IsDigitB (b : UInt8) : Bool := decide (0x30 ≤ b) && decide (b ≤ 0x39)

def HexVal (b : UInt8) : Option Nat :=
  if IsDigitB b then some (b.toNat - 0x30)
  else if decide (0x41 ≤ b) && decide (b ≤ 0x46) then some (b.toNat - 0x37)
  else if decide (0x61 ≤ b) && decide (b ≤ 0x66) then some (b.toNat - 0x57)
  else none

def Hex4 (a b c d : UInt8) : Option Nat :=
  match HexVal a, HexVal b, HexVal c, HexVal d with
  | some x, some y, some z, some w => some (x * 0x1000 + y * 0x100 + z * 0x10 + w)
  | _, _, _, _ => none

/-- The bytes `bs[i…j)` are all JSON whitespace.  The empty range is admitted. -/
def SpaceAt (bs : Bytes) (i j : Nat) : Prop :=
  i ≤ j ∧ ∀ (k : Nat) (b : UInt8), i ≤ k → k < j → bs[k]? = some b → IsSpaceB b = true

/-- A lookup that found nothing is past the end. -/
theorem ge_of_getElem?_eq_none {bs : Bytes} {i : Nat} (h : bs[i]? = none) :
    bs.size ≤ i := by
  by_cases hi : i < bs.size
  · have hi' : i < bs.length := by rwa [ByteString.length_eq_size]
    have hsome : bs[i]? = some bs[i] := ByteString.getElem?_eq_getElem hi'
    rw [hsome] at h
    exact absurd h (by simp)
  · omega

/-- The list view of a drop splits off the byte at the index: the shape an
index scan recurses on. -/
theorem data_toList_drop_eq_cons {bs : Bytes} {i : Nat} {a : UInt8}
    (h : bs[i]? = some a) :
    bs.data.toList.drop i = a :: bs.data.toList.drop (i + 1) := by
  have hlist : bs.data.toList[i]? = some a := by
    rw [Array.getElem?_toList, ← ByteString.getElem?_eq_data]
    exact h
  obtain ⟨hlen, hval⟩ := List.getElem?_eq_some_iff.mp hlist
  rw [List.drop_eq_getElem_cons hlen, hval]

/-- A drop at or past the end is empty: the other shape an index scan recurses
on. -/
theorem data_toList_drop_eq_nil {bs : Bytes} {i : Nat} (h : bs.size ≤ i) :
    bs.data.toList.drop i = [] :=
  List.drop_eq_nil_of_le (by simpa [Array.length_toList] using h)

/-- The whitespace run over the carrier's list view: the reference form the cons
equations and the run lemmas are stated against. -/
private def spaceRunL : List UInt8 → Nat
  | [] => 0
  | b :: rest => if IsSpaceB b then spaceRunL rest + 1 else 0

/-- The whitespace run from index `i`, read by index: the scan costs the run and
materialises no suffix.  `fuel` bounds the number of steps, so the recursion is
structural and a scan on concrete bytes computes definitionally. -/
private def spaceRunAt (bs : Bytes) (fuel i : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
      match bs[i]? with
      | none => 0
      | some b => if IsSpaceB b then spaceRunAt bs fuel (i + 1) + 1 else 0

/-- The length of the whitespace run at the head of the argument. -/
def spaceRun (bs : Bytes) : Nat := spaceRunAt bs bs.size 0

/-- The index scan is the list view's scan at every offset: the agreement the
cons equations and the run lemmas are proved through. -/
private theorem spaceRunAt_eq_list (fuel : Nat) :
    ∀ (bs : Bytes) (i : Nat), bs.size ≤ i + fuel →
      spaceRunAt bs fuel i = spaceRunL (bs.data.toList.drop i) := by
  induction fuel with
  | zero =>
      intro bs i h
      have hge : bs.size ≤ i := by omega
      simp only [spaceRunAt, spaceRunL, data_toList_drop_eq_nil hge]
  | succ fuel ih =>
      intro bs i h
      cases hk : bs[i]? with
      | none =>
          have hge := ge_of_getElem?_eq_none hk
          simp only [spaceRunAt, spaceRunL, hk, data_toList_drop_eq_nil hge]
      | some a =>
          have hi : i < bs.size := (ByteString.getElem?_eq_some_iff.mp hk).1
          simp only [spaceRunAt, hk, data_toList_drop_eq_cons hk, spaceRunL]
          rw [ih bs (i + 1) (by omega)]

/-- The head of the argument under the list view: the form the cons equations
are proved through. -/
private theorem spaceRun_eq_list (bs : Bytes) : spaceRun bs = spaceRunL bs.data.toList := by
  rw [spaceRun, spaceRunAt_eq_list bs.size bs 0 (by omega), List.drop_zero]

/-! ### The run equations

`spaceRun` and `numRun` read the carrier at an index and copy nothing at their
own boundary, so their equations are proved from the index scan's agreement with
the list view (`spaceRunAt_eq_list`, `numRunAt_eq_list`) rather than being
definitional: `rfl` does not reduce across `cons` or `drop`, which rebuild the
carrier.  The proofs' footprint is `[propext, Quot.sound]`.

A scan that takes a carrier value scans from its first byte, so a caller holding
an index uses the position forms (`skipFrom`, `numRunFrom`, `HasPrefixB`), which
read the same carrier at that index and copy nothing at the call site. -/

theorem spaceRun_cons (b : UInt8) (bs : Bytes) :
    spaceRun (cons b bs) = if IsSpaceB b then spaceRun bs + 1 else 0 := by
  rw [spaceRun_eq_list, spaceRun_eq_list, ByteString.data_toList_cons]
  simp only [spaceRunL]

theorem spaceRun_empty : spaceRun (empty : Bytes) = 0 := by
  rw [spaceRun_eq_list, ByteString.data_toList_empty]
  rfl

/-- The first index at or after `i` that is not whitespace; `bs.length` when the
rest of the input is whitespace. -/
def skipFrom (bs : Bytes) (i : Nat) : Nat := i + spaceRunAt bs (bs.size - i) i

/-- The arithmetic form of `skipFrom`: the index scan from `i` is the run at the
head of the dropped suffix, so the skip is that sum.  The lemma is the name the
parser's proofs rewrite with, and the equality is proved rather than definitional
because the scan reads the carrier at an index. -/
theorem skipFrom_def (bs : Bytes) (i : Nat) :
    skipFrom bs i = i + spaceRun (bs.drop i) := by
  rw [skipFrom, spaceRun,
    spaceRunAt_eq_list (bs.size - i) bs i (by omega),
    spaceRunAt_eq_list (bs.drop i).size (bs.drop i) 0 (by omega),
    List.drop_zero, ByteString.data_toList_drop]

/-- `bs[i…]` starts with exactly `p`. -/
def HasPrefix (bs : Bytes) (i : Nat) (p : Bytes) : Prop := (bs.drop i).take p.length = p

/-- The byte at `i` is `c`, read as a byte rather than as an `Option`: the
punctuation tests run once per token, and comparing `Option UInt8`s builds both
sides of the comparison. -/
@[inline] def ByteAtB (bs : Bytes) (i : Nat) (c : UInt8) : Bool :=
  match bs[i]? with
  | some b => decide (b = c)
  | none => false

/-- The byte test is the lookup at the same index, so it is `false` exactly where
the lookup found nothing: past the end there is no byte to compare. -/
@[simp] theorem byteAtB_eq_true_iff {bs : Bytes} {i : Nat} {c : UInt8} :
    ByteAtB bs i c = true ↔ bs[i]? = some c := by
  unfold ByteAtB
  cases h : bs[i]? with
  | none => simp
  | some b => simp

/-- The failing form: the byte test is `false` exactly when the lookup did not
find `c`, which is the denial a branch condition becomes. -/
@[simp] theorem byteAtB_eq_false_iff {bs : Bytes} {i : Nat} {c : UInt8} :
    ByteAtB bs i c = false ↔ bs[i]? ≠ some c := by
  constructor
  · intro h hc
    rw [byteAtB_eq_true_iff.mpr hc] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : ByteAtB bs i c with
    | false => rfl
    | true => exact absurd (byteAtB_eq_true_iff.mp hb) h

/-- The in-band form: a byte test holds at `i` exactly when `i` is inside the
carrier and the byte there is `c`. -/
theorem byteAtB_iff_getElem {bs : Bytes} {i : Nat} {c : UInt8} :
    ByteAtB bs i c = true ↔ ∃ (h : i < bs.size), bs[i] = c := by
  have h := ByteString.getElem?_eq_some_iff (bs := bs) (i := i) (b := c)
  rw [byteAtB_eq_true_iff]
  exact h

/-- `bs` starts with the UTF-8 byte-order mark, tested by three byte reads. -/
def HasBOMB (bs : Bytes) : Bool :=
  ByteAtB bs 0 0xEF && ByteAtB bs 1 0xBB && ByteAtB bs 2 0xBF

/-- The three reads hold exactly when the three lookups do. -/
theorem hasBOMB_reads {bs : Bytes} :
    HasBOMB bs = true ↔
      bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧ bs[2]? = some 0xBF := by
  simp [HasBOMB, and_assoc]

private theorem take_three_eq_iff {l : List UInt8} {a b c : UInt8} :
    l.take 3 = [a, b, c] ↔ l[0]? = some a ∧ l[1]? = some b ∧ l[2]? = some c := by
  cases l with
  | nil => simp
  | cons x l1 =>
    cases l1 with
    | nil => simp
    | cons y l2 =>
      cases l2 with
      | nil => simp
      | cons z l3 => simp [List.take]

private theorem data_list_getElem?_iff {bs : Bytes} {i : Nat} {c : UInt8} :
    bs.data.toList[i]? = some c ↔ bs[i]? = some c := by
  rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList]

/-- The three-read test and the `take 3` comparison agree on every input: a short
input fails both, because `take` stops at the input's length and one of the three
lookups then finds nothing. -/
theorem hasBOMB_take {bs : Bytes} :
    HasBOMB bs = true ↔ bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] := by
  rw [hasBOMB_reads]
  constructor
  · rintro ⟨h0, h1, h2⟩
    apply ByteString.eq_of_data_toList_eq
    rw [ByteString.data_toList_take, ByteString.data_toList_literal]
    refine take_three_eq_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [data_list_getElem?_iff]; exact h0
    · rw [data_list_getElem?_iff]; exact h1
    · rw [data_list_getElem?_iff]; exact h2
  · intro h
    have h' : bs.data.toList.take 3 = [0xEF, 0xBB, 0xBF] := by
      have := congrArg (fun x : Bytes => x.data.toList) h
      rwa [ByteString.data_toList_take, ByteString.data_toList_literal] at this
    obtain ⟨h0, h1, h2⟩ := take_three_eq_iff.mp h'
    refine ⟨?_, ?_, ?_⟩
    · exact (data_list_getElem?_iff (bs := bs) (i := 0) (c := 0xEF)).mp h0
    · exact (data_list_getElem?_iff (bs := bs) (i := 1) (c := 0xBB)).mp h1
    · exact (data_list_getElem?_iff (bs := bs) (i := 2) (c := 0xBF)).mp h2

/-- Compare `p` with the bytes of `bs` at `i`, one byte at a time: both sides are
read at an index, so neither the suffix of `bs` nor the pattern's list view is
materialised.  `k` counts the pattern bytes still to check, from `p.size` down. -/
private def hasPrefixAt (bs : Bytes) (i : Nat) (p : Array UInt8) : Nat → Bool
  | 0 => true
  | k + 1 =>
      match bs[i + k]? with
      | some c => decide (c = p.getD k 0) && hasPrefixAt bs i p k
      | none => false

def HasPrefixB (bs : Bytes) (i : Nat) (p : Bytes) : Bool :=
  hasPrefixAt bs i p.data p.data.size

/-- The index test checks the bytes at `i + k` against the pattern's bytes `k`,
so it holds exactly when the first `k` bytes of the suffix agree with the
pattern's first `k` - which is the prefix relation once `k` is the pattern's
length. -/
private theorem hasPrefixAt_spec (bs : Bytes) (i : Nat) (p : Array UInt8) :
    ∀ k, k ≤ p.size →
      (hasPrefixAt bs i p k = true ↔
        ∀ j, j < k → bs[i + j]? = some (p.getD j 0)) := by
  intro k
  induction k with
  | zero => intro _; simp [hasPrefixAt]
  | succ k ih =>
      intro hk
      have hk' : k < p.size := by omega
      rw [hasPrefixAt]
      cases hb : bs[i + k]? with
      | none =>
          simp only
          constructor
          · intro h; cases h
          · intro h
            rw [h k (by omega)] at hb
            cases hb
      | some c =>
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [ih (by omega)]
          constructor
          · rintro ⟨h1, h2⟩ j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · exact h2 j hj'
            · rw [← h1]; exact hb
          · intro h
            have hk0 := h k (by omega)
            rw [hb] at hk0
            exact ⟨Option.some.inj hk0, fun j hj => h j (by omega)⟩

private theorem take_eq_iff_getElem? {x l : List UInt8} {n : Nat} (hn : l.length = n) :
    x.take n = l ↔ ∀ j, j < n → x[j]? = l[j]? := by
  constructor
  · intro h j hj
    have h' := congrArg (fun z => z[j]?) h
    simp only [List.getElem?_take, hj, ↓reduceIte] at h'
    exact h'
  · intro h
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    by_cases hj : j < n
    · simp only [hj, ↓reduceIte]; exact h j hj
    · simp only [hj, ↓reduceIte]
      have : l[j]? = none := List.getElem?_eq_none (by omega)
      rw [this]

/-- The Boolean prefix test and the proposition agree. -/
theorem hasPrefixB_iff {bs : Bytes} {i : Nat} {p : Bytes} :
    HasPrefixB bs i p = true ↔ HasPrefix bs i p := by
  unfold HasPrefixB
  rw [hasPrefixAt_spec bs i p.data p.data.size (Nat.le_refl _), HasPrefix]
  have hlen : p.data.toList.length = p.data.size := Array.length_toList
  constructor
  · intro h
    apply ByteString.eq_of_data_toList_eq
    rw [ByteString.data_toList_take, ByteString.data_toList_drop,
      ByteString.length_eq_size, ← ByteArray.size_data]
    refine (take_eq_iff_getElem? (x := bs.data.toList.drop i) (l := p.data.toList)
      (n := p.data.size) hlen).mpr ?_
    intro j hj
    have h1 := h j hj
    rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList] at h1
    rw [List.getElem?_drop, h1, Array.getD,
      dite_eq_left (by simpa [ByteArray.size_data] using hj), Array.getElem?_toList,
      Array.getElem?_eq_getElem hj]
    rfl
  · intro h
    have h2 : (bs.data.toList.drop i).take p.data.size = p.data.toList := by
      have := congrArg (fun x : Bytes => x.data.toList) h
      rwa [ByteString.data_toList_take, ByteString.data_toList_drop,
        ByteString.length_eq_size, ← ByteArray.size_data] at this
    have h2 := (take_eq_iff_getElem? (x := bs.data.toList.drop i) (l := p.data.toList)
      (n := p.data.size) hlen).mp h2
    intro j hj
    rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList, ← List.getElem?_drop, h2 j hj,
      Array.getD, dite_eq_left (by simpa [ByteArray.size_data] using hj), Array.getElem?_toList,
      Array.getElem?_eq_getElem hj]
    rfl

/-- A byte that could continue a JSON number.  The number scan takes the maximal
run of these and then validates it with the grammar. -/
def NumConstituent (b : UInt8) : Bool :=
  IsDigitB b || decide (b = 0x2E) || decide (b = 0x65) || decide (b = 0x45) ||
    decide (b = 0x2B) || decide (b = 0x2D)

/-- The longest prefix of the argument consisting of number constituents, over
the carrier's list view: the reference form the cons equations and `numRun_spec`
are stated against. -/
private def numRunL : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if NumConstituent b then b :: numRunL rest else []

/-- The number constituents from index `i`, collected by index: the run's bytes
are built once and no suffix is materialised, and the lexeme is a `literal` of
that list rather than a slice of a dropped carrier.  `fuel` bounds the number of
steps, so a scan on concrete bytes computes definitionally. -/
private def numRunAt (bs : Bytes) (fuel i : Nat) : List UInt8 :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
      match bs[i]? with
      | none => []
      | some b => if NumConstituent b then b :: numRunAt bs fuel (i + 1) else []

/-- The longest prefix of the argument consisting of number constituents. -/
def numRun (bs : Bytes) : Bytes := literal (numRunAt bs bs.size 0)

/-- The number constituents from index `i`: the run's bytes are built once, and
the lexeme is a `literal` of that list, so a reader that knows its position reads
the carrier at that index instead of first dropping the suffix. -/
def numRunFrom (bs : Bytes) (i : Nat) : Bytes := literal (numRunAt bs (bs.size - i) i)

/-- The index scan is the list view's scan at every offset: the agreement the
cons equations and the spec lemmas are proved through. -/
private theorem numRunAt_eq_list (fuel : Nat) :
    ∀ (bs : Bytes) (i : Nat), bs.size ≤ i + fuel →
      numRunAt bs fuel i = numRunL (bs.data.toList.drop i) := by
  induction fuel with
  | zero =>
      intro bs i h
      have hge : bs.size ≤ i := by omega
      simp only [numRunAt, numRunL, data_toList_drop_eq_nil hge]
  | succ fuel ih =>
      intro bs i h
      cases hk : bs[i]? with
      | none =>
          have hge := ge_of_getElem?_eq_none hk
          simp only [numRunAt, numRunL, hk, data_toList_drop_eq_nil hge]
      | some a =>
          have hi : i < bs.size := (ByteString.getElem?_eq_some_iff.mp hk).1
          simp only [numRunAt, hk, data_toList_drop_eq_cons hk, numRunL]
          rw [ih bs (i + 1) (by omega)]

/-- The head of the argument under the list view: the form the cons equations
are proved through. -/
private theorem numRun_eq_list (bs : Bytes) :
    numRun bs = literal (numRunL bs.data.toList) := by
  rw [numRun, numRunAt_eq_list bs.size bs 0 (by omega), List.drop_zero]

theorem numRun_empty : numRun (empty : Bytes) = empty := by
  rw [numRun_eq_list, ByteString.data_toList_empty]
  rfl

theorem numRun_cons (b : UInt8) (bs : Bytes) :
    numRun (cons b bs) = if NumConstituent b then cons b (numRun bs) else empty := by
  rw [numRun_eq_list, numRun_eq_list, ByteString.data_toList_cons]
  by_cases h : NumConstituent b = true
  · simp [numRunL, h, ByteString.literal_cons]
  · simp [numRunL, h, ByteString.empty]

/-- The run at a position is the run at the head of the suffix that position
starts: the two reads are the same bytes, and the position form is the one a
caller holding an index uses. -/
theorem numRunFrom_eq (bs : Bytes) (i : Nat) : numRunFrom bs i = numRun (bs.drop i) := by
  rcases Nat.lt_or_ge i bs.size with hlt | hge
  · rw [numRunFrom, numRun, numRunAt_eq_list (bs.size - i) bs i (by omega),
      numRunAt_eq_list (bs.drop i).size (bs.drop i) 0 (by omega), List.drop_zero,
      ByteString.data_toList_drop]
  · have hnil : bs.data.toList.drop i = [] := data_toList_drop_eq_nil (by omega)
    have hd : bs.drop i = empty := by
      apply ByteString.eq_empty_of_data_toList
      rwa [ByteString.data_toList_drop]
    have hz : bs.size - i = 0 := by omega
    rw [numRunFrom, hz, numRunAt, hd, numRun_empty, ByteString.empty]

/-- A Unicode scalar value: a code point that is not a surrogate.  The
`≤ 0x10FFFF` bound is already imposed by `Utf8Char`, and is restated because this
predicate is also used where no encoding has been checked. -/
def IsScalar (n : Nat) : Prop := n ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF)

/-- Unicode noncharacters: U+FDD0..U+FDEF and every U+nFFFE / U+nFFFF. -/
def IsNoncharacter (n : Nat) : Bool :=
  (decide (0xFDD0 ≤ n) && decide (n ≤ 0xFDEF)) ||
    decide (n % 0x10000 = 0xFFFE) || decide (n % 0x10000 = 0xFFFF)

/-- The character a string may contain under RFC 7493 §2.1. -/
def CharAllowed (n : Nat) : Prop := IsScalar n ∧ IsNoncharacter n = false

/-- `IsScalar` is decided by ordinary arithmetic, so clients can `decide` a
concrete instance without unfolding the definition by hand. -/
instance (n : Nat) : Decidable (IsScalar n) := by
  unfold IsScalar
  infer_instance

instance (n : Nat) : Decidable (CharAllowed n) := by
  unfold CharAllowed
  infer_instance


def IsHighSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDBFF
def IsLowSurrogate (n : Nat) : Prop := 0xDC00 ≤ n ∧ n ≤ 0xDFFF

instance (n : Nat) : Decidable (IsHighSurrogate n) := by
  unfold IsHighSurrogate
  infer_instance

instance (n : Nat) : Decidable (IsLowSurrogate n) := by
  unfold IsLowSurrogate
  infer_instance

end LeanLLVM.JSON
