/-
The packed tape's Lean contract: the record layout, its view, the fold that
never builds the view, and the proof interface a native producer satisfies.

## The layout

A record is eight bytes, little-endian, holding two 32-bit fields:

    bytes 0..3   span start
    bytes 4..7   span stop

There is no kind field.  A token's kind is the byte at `start` in the caller's
input — `[ ] { } , :`, `"`, `t`, `f`, `n`, or the first byte of a number — and
`tokenAt` reads it there.  That is why the tape is source-backed: a record names
a span, and the span names its kind against the input.

Two 32-bit fields give `2^32 - 1` as the largest addressable offset, so an input
of up to `2^32 - 1` bytes is representable.  The rejected alternative spends
four bits on a kind plus two 30-bit offsets: `2^30 - 1` is then the largest
offset, half the reach, and a caller-supplied `maxInput` above it (or a producer
that honours only `maxInput`) leaves high bits that the field drops silently.
`LegacyTruncates` names that defect.

## The interface

`BufferLaw buf s` is the whole obligation on a producer that appends the record
for `s` to `buf`: the buffer is record-aligned, reads below the end are
unchanged, and the appended record reads back as `s`.  `BufferLawHolds` is the
same statement quantified over every aligned buffer and span; it is stated and
not proved here, so the concrete little-endian codec's round-trip is a named
obligation rather than a `sorry`.
-/
import LeanLLVM.JSON.Tape

namespace LeanLLVM.JSON

/-! ### The bound, and the rejected layout -/

/-- The largest offset a span-only 32+32 record holds: `2^32 - 1`. -/
def spanLimit : Nat := 2 ^ 32 - 1

/-- The largest offset the rejected 4+30+30 record holds: `2^30 - 1`. -/
def legacyBound : Nat := 2 ^ 30 - 1

theorem spanLimit_lt_two_pow_32 : spanLimit < 2 ^ 32 := by unfold spanLimit; omega

theorem legacyBound_lt_spanLimit : legacyBound < spanLimit := by decide

/-- The defect of the 4+30+30 layout, named: a span inside an input the caller
admits (up to `2^32 - 1` bytes) can start above `2^30 - 1`, and the 30-bit field
drops those high bits without an error.  A tape with a truncated span still
points at plausible bytes, so the corruption is silent. -/
def LegacyTruncates : Prop :=
  ∃ start : Nat, start < 2 ^ 32 ∧ ¬ start < 2 ^ 30

theorem legacyTruncates : LegacyTruncates :=
  ⟨2 ^ 30, by decide, by decide⟩

/-! ### The kind named by the leading byte -/

/-- The eleven token classes, as leading bytes name them. -/
inductive TokenClass where
  | openBracket | closeBracket | openBrace | closeBrace | comma | colon
  | null | boolTrue | boolFalse | number | string
deriving DecidableEq, Repr

/-- The token a class denotes at a span. -/
def TokenClass.token : TokenClass → Span → Token
  | .openBracket, s => .punct .openBracket s
  | .closeBracket, s => .punct .closeBracket s
  | .openBrace, s => .punct .openBrace s
  | .closeBrace, s => .punct .closeBrace s
  | .comma, s => .punct .comma s
  | .colon, s => .punct .colon s
  | .null, s => .null s
  | .boolTrue, s => .bool true s
  | .boolFalse, s => .bool false s
  | .number, s => .number s
  | .string, s => .string s

/-- The class a leading byte names.  Total: a byte that starts no JSON token
falls back to `.number`, and `WellFormed` is what excludes that case on a tape
the producer advertises. -/
def classOfByte (b : UInt8) : TokenClass :=
  match b with
  | 0x5B => .openBracket
  | 0x5D => .closeBracket
  | 0x7B => .openBrace
  | 0x7D => .closeBrace
  | 0x2C => .comma
  | 0x3A => .colon
  | 0x6E => .null
  | 0x74 => .boolTrue
  | 0x66 => .boolFalse
  | 0x22 => .string
  | _ => .number

/-- The bytes that start a JSON token: the six structural characters, the quote,
the three literal initials, `-`, and a digit. -/
def isKindStarter (b : UInt8) : Bool :=
  b == 0x5B || b == 0x5D || b == 0x7B || b == 0x7D || b == 0x2C || b == 0x3A ||
  b == 0x22 || b == 0x74 || b == 0x66 || b == 0x6E || b == 0x2D ||
  (0x30 ≤ b && b ≤ 0x39)

/-- The token a span denotes against `input`: its kind is the leading byte at
`start`, its extent the span. -/
def tokenAt (input : ByteArray) (s : Span) : Token :=
  (classOfByte (input.get! s.start)).token s

/-! ### The record codec -/

/-- The byte at `i`, or `0` past the end (`ByteArray.get!`'s default). -/
def byteAt (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat

/-- A 32-bit little-endian field at byte `i`. -/
def fieldNat (b : ByteArray) (i : Nat) : Nat :=
  byteAt b i + 256 * byteAt b (i + 1) + 65536 * byteAt b (i + 2) +
    16777216 * byteAt b (i + 3)

/-- One record is eight bytes. -/
def recordBytes : Nat := 8

/-- The `k`-th record, read as a span. -/
def spanAt (b : ByteArray) (k : Nat) : Span :=
  ⟨fieldNat b (recordBytes * k), fieldNat b (recordBytes * k + 4)⟩

/-- Four bytes of `n`, least significant first.  `n` is taken modulo `2^32`. -/
def leBytes4 (n : Nat) : List UInt8 :=
  [ (n % 256).toUInt8, ((n / 256) % 256).toUInt8,
    ((n / 65536) % 256).toUInt8, ((n / 16777216) % 256).toUInt8 ]

/-- Append a byte list to a buffer. -/
def pushBytes (b : ByteArray) (xs : List UInt8) : ByteArray :=
  xs.foldl (fun b x => b.push x) b

/-- The eight bytes a span is stored as. -/
def encodeSpan (s : Span) : List UInt8 :=
  leBytes4 s.start ++ leBytes4 s.stop

/-- Append one record. -/
def pushSpan (b : ByteArray) (s : Span) : ByteArray :=
  pushBytes b (encodeSpan s)

/-- Append the record for a token.  The kind is not written: `tokenAt` reads it
from the input at `t.span.start`, so `pushTok` and `pushSpan` differ only in
which spelling of the same span the caller has. -/
def pushTok (b : ByteArray) (t : Token) : ByteArray :=
  pushSpan b t.span

/-! ### The producer's obligation -/

/-- A buffer is record-aligned when its size is a multiple of eight. -/
def Aligned (b : ByteArray) : Prop := b.size % 8 = 0

/-- **The proof interface.**  Appending the record for `s` to an aligned `buf`
leaves every earlier record where it was and makes the new record read back as
`s`.  A native producer discharges this once for its codec; everything below is
derived from it. -/
structure BufferLaw (buf : ByteArray) (s : Span) : Prop where
  aligned : Aligned buf
  read_lt : ∀ k, k < buf.size / 8 → spanAt (pushSpan buf s) k = spanAt buf k
  read_last : spanAt (pushSpan buf s) (buf.size / 8) = s

/-- The interface quantified over every aligned buffer and span.  Stated, not
proved: the concrete little-endian codec's round-trip is the producer's
obligation, and this name is where it is owed.  Once discharged, `view_push`
becomes unconditional. -/
def BufferLawHolds : Prop := ∀ (buf : ByteArray) (s : Span), Aligned buf → BufferLaw buf s

/-- A well-formed packed buffer: every record's leading byte starts a token. -/
def WellFormed (input buf : ByteArray) : Prop :=
  ∀ k, k < buf.size / 8 → isKindStarter (input.get! (spanAt buf k).start) = true

/-! ### The view -/

/-- The first `k` records' tokens, in document order. -/
def viewRange (input buf : ByteArray) : Nat → List Token
  | 0 => []
  | k + 1 => viewRange input buf k ++ [tokenAt input (spanAt buf k)]

theorem viewRange_succ (input buf : ByteArray) (k : Nat) :
    viewRange input buf (k + 1) = viewRange input buf k ++ [tokenAt input (spanAt buf k)] :=
  rfl

/-- The whole buffer's tokens, in document order: the view a consumer folds
over and a caller materialises. -/
def view (input buf : ByteArray) : List Token := viewRange input buf (buf.size / 8)

theorem viewRange_length (input buf : ByteArray) :
    ∀ k, (viewRange input buf k).length = k
  | 0 => rfl
  | k + 1 => by simp [viewRange_succ, viewRange_length input buf k]

/-- The view has one token per complete record. -/
theorem view_length (input buf : ByteArray) : (view input buf).length = buf.size / 8 :=
  viewRange_length input buf (buf.size / 8)

theorem viewRange_eq_map (input buf : ByteArray) :
    ∀ k, viewRange input buf k =
      (List.range k).map (fun j => tokenAt input (spanAt buf j))
  | 0 => by simp [viewRange]
  | k + 1 => by
      rw [viewRange_succ, viewRange_eq_map input buf k, List.range_succ, List.map_append]
      simp

/-- The view is the map of `tokenAt` over the record indexes: the index
lemma's list form. -/
theorem view_eq_map (input buf : ByteArray) :
    view input buf =
      (List.range (buf.size / 8)).map (fun j => tokenAt input (spanAt buf j)) :=
  viewRange_eq_map input buf (buf.size / 8)

/-- The index lemma: the `k`-th token of the view is `tokenAt` at the `k`-th
record.  Stated with `getElem?` so the bound is a condition rather than a
dependent proof argument. -/
theorem view_getElem? (input buf : ByteArray) (k : Nat) :
    (view input buf)[k]? =
      if k < buf.size / 8 then some (tokenAt input (spanAt buf k)) else none := by
  rw [view_eq_map, List.getElem?_map]
  split
  · rename_i hk
    rw [List.getElem?_range hk]
    rfl
  · rename_i hk
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hk)]
    rfl

/-! ### The append lemma -/

theorem viewRange_push_eq (input buf : ByteArray) (s : Span)
    (h : ∀ k, k < buf.size / 8 → spanAt (pushSpan buf s) k = spanAt buf k) :
    ∀ k, k ≤ buf.size / 8 → viewRange input (pushSpan buf s) k = viewRange input buf k
  | 0, _ => rfl
  | k + 1, hk => by
      rw [viewRange_succ, viewRange_succ,
        viewRange_push_eq input buf s h k (by omega),
        h k (by omega)]

/-- The size of a pushed record, from `pushBytes`'s length law.  The codec's
byte plumbing is proved; only the read-back laws are the interface. -/
theorem pushBytes_size (b : ByteArray) (xs : List UInt8) :
    (pushBytes b xs).size = b.size + xs.length := by
  unfold pushBytes
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, ih (b := b.push x), ByteArray.size_push]
      simp only [List.length_cons]
      omega

theorem leBytes4_length (n : Nat) : (leBytes4 n).length = 4 := rfl

theorem encodeSpan_length (s : Span) : (encodeSpan s).length = 8 := by
  simp [encodeSpan, leBytes4_length]

/-- Appending one record grows the buffer by exactly eight bytes. -/
theorem pushSpan_size (b : ByteArray) (s : Span) :
    (pushSpan b s).size = b.size + 8 := by
  rw [pushSpan, pushBytes_size, encodeSpan_length]

/-- **The append lemma.**  Appending a record extends the view by exactly its
token, in document order. -/
theorem view_push (input buf : ByteArray) (s : Span) (law : BufferLaw buf s) :
    view input (pushSpan buf s) = view input buf ++ [tokenAt input s] := by
  unfold view
  rw [pushSpan_size]
  have hal : buf.size = 8 * (buf.size / 8) := by
    have h := Nat.mod_add_div buf.size 8
    have := law.aligned
    unfold Aligned at this
    omega
  have hcount : (buf.size + 8) / 8 = buf.size / 8 + 1 := by
    have hsplit : buf.size + 8 = 8 * (buf.size / 8) + 8 := by omega
    rw [hsplit,
      show 8 * (buf.size / 8) + 8 = 8 * (buf.size / 8 + 1) by omega,
      Nat.mul_div_right (buf.size / 8 + 1) (m := 8) (by decide)]
  rw [hcount, viewRange_succ,
    viewRange_push_eq input buf s law.read_lt (buf.size / 8) (Nat.le_refl _),
    law.read_last]

/-- **The append lemma for a token.**  A producer that appends `t`'s span and
knows the input names `t` there extends the view by `t`. -/
theorem view_pushTok (input buf : ByteArray) (t : Token) (law : BufferLaw buf t.span)
    (hkind : tokenAt input t.span = t) :
    view input (pushTok buf t) = view input buf ++ [t] := by
  unfold pushTok
  rw [view_push input buf t.span law, hkind]

/-! ### The direct fold -/

/-- Fold a pure step over the first `k` records, in document order.  This is the
packed consumer's shape: an index and a store, no token list. -/
def foldRange {α : Type} (step : α → Token → α) (a : α) (input buf : ByteArray) :
    Nat → α
  | 0 => a
  | k + 1 => step (foldRange step a input buf k) (tokenAt input (spanAt buf k))

/-- Fold over the whole buffer. -/
def fold {α : Type} (step : α → Token → α) (a : α) (input buf : ByteArray) : α :=
  foldRange step a input buf (buf.size / 8)

/-- **The fold agreement**, for every pure step and initial state: the direct
fold is the fold over the view.  The view appears only on the right; the shipped
fold never builds it. -/
theorem foldRange_eq_foldl {α : Type} (step : α → Token → α) (a : α)
    (input buf : ByteArray) :
    ∀ k, foldRange step a input buf k = (viewRange input buf k).foldl step a
  | 0 => rfl
  | k + 1 => by
      rw [foldRange, viewRange_succ, List.foldl_append,
        foldRange_eq_foldl step a input buf k]
      rfl

theorem fold_eq_foldl_view {α : Type} (step : α → Token → α) (a : α)
    (input buf : ByteArray) :
    fold step a input buf = (view input buf).foldl step a := by
  unfold fold view
  exact foldRange_eq_foldl step a input buf (buf.size / 8)

/-! ### The adapter

`toList` is the view as a shipped, linear function: one cons per record, no
`List.append`.  A caller that needs the token list calls it and pays the list;
the cost is the measured "token rebuild" row, priced in `docs/tape-contract.md`. -/

/-- Build the list from record `k` down to `0`, consing each token; the result is
`viewRange k ++ acc`, so the initial `[]` is document order. -/
def toListAux (input buf : ByteArray) : Nat → List Token → List Token
  | 0, acc => acc
  | k + 1, acc => toListAux input buf k (tokenAt input (spanAt buf k) :: acc)

/-- The view, materialised in linear time. -/
def toList (input buf : ByteArray) : List Token :=
  toListAux input buf (buf.size / 8) []

theorem toListAux_eq_viewRange (input buf : ByteArray) :
    ∀ k acc, toListAux input buf k acc = viewRange input buf k ++ acc
  | 0, acc => rfl
  | k + 1, acc => by
      have h : toListAux input buf (k + 1) acc =
          toListAux input buf k (tokenAt input (spanAt buf k) :: acc) := rfl
      rw [h, toListAux_eq_viewRange input buf k
            (tokenAt input (spanAt buf k) :: acc)]
      simp [viewRange_succ, List.append_assoc]

/-- The adapter is the view: the proof a caller needs to read `toList` as `view`. -/
theorem toList_eq_view (input buf : ByteArray) : toList input buf = view input buf := by
  unfold toList view
  rw [toListAux_eq_viewRange input buf (buf.size / 8) [], List.append_nil]

theorem toList_length (input buf : ByteArray) : (toList input buf).length = buf.size / 8 := by
  rw [toList_eq_view, view_length]

/-! ### What survives: the same `Tape` -/

/-- The `Tape` a packed buffer denotes.  `Tape` itself is unchanged — its
`tokens` field is the view — so every theorem stated over `Tape.tokens` applies
verbatim, and no caller of `parseBytes`/`parseBytesRev` changes. -/
def Tape.ofPacked (input buf : ByteArray) : Tape := ⟨input, view input buf⟩

@[simp] theorem Tape.ofPacked_input (input buf : ByteArray) :
    (Tape.ofPacked input buf).input = input := rfl

@[simp] theorem Tape.ofPacked_tokens (input buf : ByteArray) :
    (Tape.ofPacked input buf).tokens = view input buf := rfl

/-- The refinement a native entry owes to reach the public contract: its packed
tape denotes the reference entry's tape.  Stated here, not proved — this is the
producer's theorem, not a layout lemma. -/
def PackedRefines (input buf : ByteArray) (t : Tape) : Prop :=
  t.input = input ∧ t.tokens = view input buf

theorem packedRefines_iff (input buf : ByteArray) (t : Tape) :
    PackedRefines input buf t ↔ t.input = input ∧ t.tokens = view input buf :=
  Iff.rfl

end LeanLLVM.JSON
