/-
Fold variants over the packed records, measured beside
`StructuralSummary.summaryOfTape`.

Every fold here reads the same committed tape the shipped fold reads and
decides the same tags, so a digest difference is a difference about how the
records are read, never about what they mean.  The variants isolate two costs
of the shipped fold:

    F1  unboxed word   a `USize` cursor, an eight-byte word read as eight
                       unchecked byte loads, and the running digest and count
                       as `UInt64` locals instead of a `Summary` per record.
    F2  unboxed kind   the same, but reading only the byte that holds the
                       kind: `summaryOfTape` needs the kind and, for a string,
                       the next record's kind, and nothing else from the word.

The shipped fold carries a `Nat` index (bounds-checked `get!` per byte and
`Nat` arithmetic on it) and rebuilds a `Summary` per record.  F1 keeps the
eight-byte read and removes the boxing; F2 additionally removes the seven
bytes the fold never looks at.

The loops are tail recursion on `USize`/`UInt64` arguments rather than
`while` in `Id.run do`: the do-notation loop compiles through the monadic
`repeatM` machinery, which boxes its loop state (the generated C allocates a
small object per state, and the first build did exactly that).  The recursive
form takes plain C scalars and one pair allocation at the end.

The unchecked byte read is the tape ABI's own invariant: the producer returns
`16 + 8 * count` bytes, one little-endian word per record, so a cursor formed
by the loops below is in bounds by construction.  The proof is erased, and the
safe definitions that stand in for reasoning are the shipped fold.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.StructuralSummary
import LeanLLVM.JSON.StructuralFoldCorrect

namespace LeanLLVM.JSON.StructuralFoldVariants

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary

/-! ### Unchecked loads at a `USize` cursor -/

/-- An unchecked byte read at a `USize` offset.  The erased proof is the tape's
`16 + 8 * count` size invariant. -/
@[inline] unsafe def byteAt (b : ByteArray) (i : USize) : UInt8 :=
  b.uget i (unsafeCast ())

/-- A little-endian 64-bit word at a `USize` offset: eight byte loads, the
same encoding `ParseNative.readWord` decodes. -/
@[inline] unsafe def wordAt (b : ByteArray) (p : USize) : UInt64 :=
  (byteAt b p).toUInt64 ||| ((byteAt b (p + 1)).toUInt64 <<< 8) |||
  ((byteAt b (p + 2)).toUInt64 <<< 16) ||| ((byteAt b (p + 3)).toUInt64 <<< 24) |||
  ((byteAt b (p + 4)).toUInt64 <<< 32) ||| ((byteAt b (p + 5)).toUInt64 <<< 40) |||
  ((byteAt b (p + 6)).toUInt64 <<< 48) ||| ((byteAt b (p + 7)).toUInt64 <<< 56)

/-- One FNV-1a step on a `UInt64` accumulator. -/
@[inline] def fnv (h : UInt64) (t : UInt8) : UInt64 :=
  (h ^^^ t.toUInt64) * prime

/-- The tag of a kind word, in `stepRecord`'s decision: kinds 0..3 and 6..9
emit their tag, 4 and 5 emit nothing (0 is not a tag), 10 is the string whose
tag needs the next record's kind, and anything else emits the null tag. -/
@[inline] def tagOf (k : UInt64) : UInt8 :=
  if k == 0 then tagArrOpen
  else if k == 1 then tagArrClose
  else if k == 2 then tagObjOpen
  else if k == 3 then tagObjClose
  else if k == 4 then 0
  else if k == 5 then 0
  else if k == 6 then tagNull
  else if k == 7 then tagTrue
  else if k == 8 then tagFalse
  else if k == 9 then tagNumber
  else if k == 10 then tagString
  else tagNull

/-! ### F1: eight-byte words, unboxed accumulator -/

unsafe def foldWordLoop (b : ByteArray) (p remaining : USize) (h c : UInt64) :
    UInt64 × UInt64 :=
  if remaining = 0 then
    (h, c)
  else
    let k := wordAt b p &&& 0xF
    let tag :=
      if k == 10 then
        if remaining > 1 && (wordAt b (p + 8) &&& 0xF) == 5 then tagKey
        else tagString
      else tagOf k
    let h' := if tag != 0 then fnv h tag else h
    let c' := if tag != 0 then c + 1 else c
    foldWordLoop b (p + 8) (remaining - 1) h' c'

unsafe def summaryOfTapeWordImpl (t : NativeTape) : Summary :=
  let (h, c) := foldWordLoop t.buffer 16 t.count.toUSize seed 0
  { count := c.toNat, digest := h }

/-- F1, stated against the shipped fold for reasoning and replaced at codegen. -/
@[implemented_by summaryOfTapeWordImpl]
def summaryOfTapeWord (t : NativeTape) : Summary := summaryOfTape t

/-! ### F2: the kind byte only, unboxed accumulator -/

unsafe def foldKindLoop (b : ByteArray) (p remaining : USize) (h c : UInt64) :
    UInt64 × UInt64 :=
  if remaining = 0 then
    (h, c)
  else
    let k := (byteAt b p).toUInt64 &&& 0xF
    let tag :=
      if k == 10 then
        if remaining > 1 && ((byteAt b (p + 8)).toUInt64 &&& 0xF) == 5 then tagKey
        else tagString
      else tagOf k
    let h' := if tag != 0 then fnv h tag else h
    let c' := if tag != 0 then c + 1 else c
    foldKindLoop b (p + 8) (remaining - 1) h' c'

unsafe def summaryOfTapeKindImpl (t : NativeTape) : Summary :=
  let (h, c) := foldKindLoop t.buffer 16 t.count.toUSize seed 0
  { count := c.toNat, digest := h }

/-- F2, stated against the shipped fold for reasoning and replaced at codegen. -/
@[implemented_by summaryOfTapeKindImpl]
def summaryOfTapeKind (t : NativeTape) : Summary := summaryOfTape t

end LeanLLVM.JSON.StructuralFoldVariants
