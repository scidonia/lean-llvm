/-
The structural consumer both benchmark arms answer: an ordered summary of a
validated document, and the reference-derived oracle that checks it.

## The summary

In document order, emit one tag for each of:

    object open   '{' 0x7B      object close  '}' 0x7D
    array open    '[' 0x5B      array close   ']' 0x5D
    object key    'k' 0x6B      string value  '"' 0x22
    number        '#' 0x23      true          't' 0x74
    false         'f' 0x66      null          'n' 0x6E

Separators (`,` and `:`) emit nothing.  A string token is an object key when the
next token is a colon and a string value otherwise; that is the only contextual
rule, and it is why the summary preserves duplicate member occurrences and their
order while staying representation-independent.

Every tag is folded, in order, into one 64-bit checksum: FNV-1a with the
canonical 64-bit offset basis and prime.

    seed = 0xcbf29ce484222325
    step h t = (h XOR t) * 0x100000001b3        (modulo 2^64)

`count` is the number of emitted tags, containers included twice.  The pair is
the summary; there are no spans, token bytes or values in it.

## The two folds

`summaryOfTape` folds the packed records of the native entry directly: it reads
each record's kind word and, for a string, the next record's kind for the
key/string decision.  `summaryOfTokens` folds a token list.  The oracle,
`expectedSummary`, takes the *reference* parser's token list and folds that; it
shares the tag and step definitions with the native fold so that a disagreement
is a disagreement about tokens, not about the checksum.  `goldens` pins the fold
itself against digests computed by `structural-oracle.py`, which derives the tag
sequence from the parsed tree rather than from a token stream.

The record layout read here is `LeanLLVM.JSON.ParseNative`'s: bits 0..3 kind,
4..33 start, 34..63 stop, with the kind codes 0..10 of `recordToken`.
-/
import LeanLLVM.JSON.ParseNative

namespace LeanLLVM.JSON.StructuralSummary

open LeanLLVM.JSON

/-! ### The summary -/

/-- The structural summary of one document: how many tags were emitted, and the
ordered 64-bit fold over them. -/
structure Summary where
  count : Nat
  digest : UInt64
deriving DecidableEq, Repr

def tagObjOpen : UInt8 := 0x7B
def tagObjClose : UInt8 := 0x7D
def tagArrOpen : UInt8 := 0x5B
def tagArrClose : UInt8 := 0x5D
def tagKey : UInt8 := 0x6B
def tagString : UInt8 := 0x22
def tagNumber : UInt8 := 0x23
def tagTrue : UInt8 := 0x74
def tagFalse : UInt8 := 0x66
def tagNull : UInt8 := 0x6E

/-- FNV-1a 64's offset basis. -/
def seed : UInt64 := 0xcbf29ce484222325

/-- FNV-1a 64's prime. -/
def prime : UInt64 := 1099511628211

/-- Fold one tag into the running checksum and increment the count. -/
@[inline] def push (s : Summary) (t : UInt8) : Summary :=
  { count := s.count + 1
    digest := (s.digest ^^^ t.toUInt64) * prime }

/-- The ordered fold over a tag list.  The definition the other folds are
checked against. -/
def foldTags (ts : List UInt8) : Summary :=
  ts.foldl push { count := 0, digest := seed }

/-- The empty summary: no tags, the seed. -/
def empty : Summary := { count := 0, digest := seed }

/-! ### The token fold and the oracle -/

/-- Is the next token a colon?  The key/string decision for a string token. -/
def nextIsColon : Option Token → Bool
  | some (.punct .colon _) => true
  | _ => false

/-- The tag a non-string token emits, if any.  Separators emit nothing; a string
is decided by its successor, so it is not handled here. -/
def tokenTag (t : Token) : Option UInt8 :=
  match t with
  | .punct .openBrace _ => some tagObjOpen
  | .punct .closeBrace _ => some tagObjClose
  | .punct .openBracket _ => some tagArrOpen
  | .punct .closeBracket _ => some tagArrClose
  | .punct .comma _ => none
  | .punct .colon _ => none
  | .null _ => some tagNull
  | .bool true _ => some tagTrue
  | .bool false _ => some tagFalse
  | .number _ => some tagNumber
  | .string _ => some tagString

/-- The tag sequence a token list denotes, in document order. -/
def tagsOfTokens : List Token → List UInt8
  | [] => []
  | t :: rest =>
      let here :=
        match t with
        | .string _ => [if nextIsColon rest.head? then tagKey else tagString]
        | _ => match tokenTag t with
               | some tag => [tag]
               | none => []
      here ++ tagsOfTokens rest

/-- The summary of a token list. -/
def summaryOfTokens (ts : List Token) : Summary :=
  foldTags (tagsOfTokens ts)

/-- **The oracle.**  The reference parser's decision and, on acceptance, the
structural summary of its token list.  This is computed before any timed region
and is the expected count and digest for both arms. -/
def expectedSummary (l : Limits) (doc : ByteArray) : Except ParseError Summary :=
  match parseBytes l doc with
  | .ok tape => .ok (summaryOfTokens tape.tokens)
  | .error e => .error e

/-! ### The direct fold over packed records -/

/-- One record's contribution.  The kind codes are `ParseNative.recordToken`'s;
an unknown kind is `.null` there, so it emits the null tag here.  A string
record emits the key tag when the next record's kind is a colon (5). -/
@[inline] def stepRecord (t : NativeTape) (i : Nat) (s : Summary) : Summary :=
  let k := recKind (t.word i)
  match k with
  | 0 => push s tagArrOpen
  | 1 => push s tagArrClose
  | 2 => push s tagObjOpen
  | 3 => push s tagObjClose
  | 4 => s
  | 5 => s
  | 6 => push s tagNull
  | 7 => push s tagTrue
  | 8 => push s tagFalse
  | 9 => push s tagNumber
  | 10 =>
      if i + 1 < t.count && recKind (t.word (i + 1)) == 5 then
        push s tagKey
      else
        push s tagString
  | _ => push s tagNull

/-- The fold over records `i .. i + fuel`.  Fuel is the remaining record count,
so the recursion is structural and the loop reads each record once. -/
def summaryLoop (t : NativeTape) (i fuel : Nat) (s : Summary) : Summary :=
  match fuel with
  | 0 => s
  | f + 1 => summaryLoop t (i + 1) f (stepRecord t i s)

/-! ### The shipped fold's implementation

`summaryLoop` is the specification: it reads each record with a `Nat` index and
a `Summary` per step.  The implementation below keeps the cursor and the
accumulator as `USize`/`UInt64` scalars, reads each record as one little-endian
word, and carries the tape's `16 + 8 * count` bound as an erased proof.  It is
an ordinary safe definition: `ByteArray.uget` takes the bound proof as an
argument, so nothing here is `unsafe` and nothing is trusted.

`summaryOfTapeFast` checks the bound once and falls back to the specification
when it does not hold, which makes it total on every `NativeTape`.  On a tape
`decodeNativeOut` returned, the check is true by the tape ABI, so the shipped
`summaryOfTape` is replaced with this loop at codegen (`@[implemented_by]`) and
`StructuralFoldCorrect.summaryOfTapeFast_eq` proves the replacement returns the
same summary as `summaryLoop`. -/

/-- A bounds-checked byte read at a `USize` offset.  The proof is erased at
codegen; the read is the `uget` extern. -/
@[inline] def byteAt (b : ByteArray) (p : USize) (h : p.toNat < b.size) : UInt8 :=
  b.uget p h

/-- `(a + k).toNat` does not wrap when the sum fits a `USize`. -/
theorem usize_add_toNat_of_lt {a k : USize} (h : a.toNat + k.toNat < USize.size) :
    (a + k).toNat = a.toNat + k.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

private theorem usize_lt_size_of_le_seven (n : Nat) (h : n ≤ 7) : n < USize.size := by
  rcases USize.size_eq with hs | hs
  · rw [hs]; omega
  · rw [hs]; omega

theorem usize_zero_toNat : (0:USize).toNat = 0 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 0 (by omega)
theorem usize_one_toNat : (1:USize).toNat = 1 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 1 (by omega)
theorem usize_two_toNat : (2:USize).toNat = 2 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 2 (by omega)
theorem usize_three_toNat : (3:USize).toNat = 3 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 3 (by omega)
theorem usize_four_toNat : (4:USize).toNat = 4 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 4 (by omega)
theorem usize_five_toNat : (5:USize).toNat = 5 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 5 (by omega)
theorem usize_six_toNat : (6:USize).toNat = 6 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 6 (by omega)
theorem usize_seven_toNat : (7:USize).toNat = 7 := by
  apply USize.toNat_ofNat_of_lt; exact usize_lt_size_of_le_seven 7 (by omega)
theorem usize_eight_toNat : (8:USize).toNat = 8 := by
  apply USize.toNat_ofNat_of_lt
  rcases USize.size_eq with h | h
  · rw [h]; decide
  · rw [h]; decide
theorem usize_sixteen_toNat : (16:USize).toNat = 16 := by
  apply USize.toNat_ofNat_of_lt
  rcases USize.size_eq with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- A byte at offset `p + k`, with the bound expressed as a `Nat` sum. -/
@[inline] def byteAtOffset (b : ByteArray) (p k : USize)
    (h : p.toNat + k.toNat < b.size) (hu : b.size < USize.size) : UInt8 :=
  byteAt b (p + k) (by
    rw [usize_add_toNat_of_lt (by omega)]
    exact h)

/-- The `Nat` bound needed for a byte at `p + k`, from the word's own bound. -/
theorem boundOf (b : ByteArray) (p k : USize) (hp : p.toNat + 7 < b.size)
    (hu : b.size < USize.size) (hk : k.toNat ≤ 7) : p.toNat + k.toNat < b.size := by
  have : p.toNat + k.toNat ≤ p.toNat + 7 := by omega
  omega

/-- A little-endian 64-bit word at a `USize` offset: eight byte loads, the
encoding `readWord` decodes.  The compiler drops the seven loads whose bits the
fold never observes. -/
@[inline] def wordAt (b : ByteArray) (p : USize)
    (hp : p.toNat + 7 < b.size) (hu : b.size < USize.size) : UInt64 :=
  (byteAtOffset b p 0 (boundOf b p 0 hp hu (by rw [usize_zero_toNat]; omega)) hu).toUInt64 |||
  ((byteAtOffset b p 1 (boundOf b p 1 hp hu (by rw [usize_one_toNat]; omega)) hu).toUInt64 <<< 8) |||
  ((byteAtOffset b p 2 (boundOf b p 2 hp hu (by rw [usize_two_toNat]; omega)) hu).toUInt64 <<< 16) |||
  ((byteAtOffset b p 3 (boundOf b p 3 hp hu (by rw [usize_three_toNat]; omega)) hu).toUInt64 <<< 24) |||
  ((byteAtOffset b p 4 (boundOf b p 4 hp hu (by rw [usize_four_toNat]; omega)) hu).toUInt64 <<< 32) |||
  ((byteAtOffset b p 5 (boundOf b p 5 hp hu (by rw [usize_five_toNat]; omega)) hu).toUInt64 <<< 40) |||
  ((byteAtOffset b p 6 (boundOf b p 6 hp hu (by rw [usize_six_toNat]; omega)) hu).toUInt64 <<< 48) |||
  ((byteAtOffset b p 7 (boundOf b p 7 hp hu (by rw [usize_seven_toNat]; omega)) hu).toUInt64 <<< 56)

/-- One FNV-1a step on a `UInt64` accumulator. -/
@[inline] def fnv (h : UInt64) (t : UInt8) : UInt64 :=
  (h ^^^ t.toUInt64) * prime

/-- The tag of a kind word; kinds 4 and 5 emit nothing (`0` is not a tag), 10
is the string whose key/value decision needs the successor, and any other kind
emits the null tag (which is `stepRecord`'s default). -/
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

/-- The fold over `remaining` records from the `USize` cursor `p`, with the
accumulator as scalars.  The invariant is the tape's record bound: the eight
bytes of every remaining record lie inside the buffer. -/
def foldWordLoop (b : ByteArray) (p remaining : USize)
    (hp : p.toNat + 8 * remaining.toNat ≤ b.size) (hu : b.size < USize.size)
    (hash c : UInt64) : UInt64 × UInt64 :=
  if hr : remaining = 0 then
    (hash, c)
  else
    have h1 : 1 ≤ remaining.toNat := by
      have hz : (0 : USize) < remaining := USize.pos_iff_ne_zero.mpr hr
      have := (USize.lt_iff_toNat_lt).mp hz
      omega
    let hbyte : p.toNat + 7 < b.size := by omega
    let w := wordAt b p hbyte hu
    let k := w &&& 0xF
    let tag : UInt8 :=
      if k == 10 then
        if hr1 : (1 : USize) < remaining then
          have h8 : (p + 8).toNat = p.toNat + 8 := by
            rw [usize_add_toNat_of_lt (by rw [usize_eight_toNat]; omega), usize_eight_toNat]
          have hb2 : (p + 8).toNat + 7 < b.size := by
            rw [h8]
            have hlt : (1 : USize).toNat < remaining.toNat := (USize.lt_iff_toNat_lt).mp hr1
            rw [usize_one_toNat] at hlt
            omega
          let w2 := wordAt b (p + 8) hb2 hu
          if recKind w2 == 5 then tagKey else tagString
        else tagString
      else tagOf k
    let h' := if tag != 0 then fnv hash tag else hash
    let c' := if tag != 0 then c + 1 else c
    foldWordLoop b (p + 8) (remaining - 1) (by
        have h8 : (p + 8).toNat = p.toNat + 8 := by
          rw [usize_add_toNat_of_lt (by rw [usize_eight_toNat]; omega), usize_eight_toNat]
        have hsub : (remaining - 1).toNat = remaining.toNat - 1 := by
          rw [USize.toNat_sub_of_le (a := remaining) (b := 1) (by
            rw [USize.le_iff_toNat_le, usize_one_toNat]; exact h1), usize_one_toNat]
        rw [h8, hsub]
        omega) hu h' c'
termination_by remaining.toNat
decreasing_by
  have hsub : (remaining - 1).toNat = remaining.toNat - 1 := by
    rw [USize.toNat_sub_of_le (a := remaining) (b := 1) (by
      have hz : (0 : USize) < remaining := USize.pos_iff_ne_zero.mpr hr
      rw [USize.le_iff_toNat_le, usize_one_toNat]
      have := (USize.lt_iff_toNat_lt).mp hz
      omega), usize_one_toNat]
  rw [hsub]
  omega

/-- The tag of the record whose word is `w`, given the successor word when one
exists.  This is the fast loop's decision; `stepRecord_eq` proves it is
`stepRecord`'s. -/
@[inline] def stringTag (next : Option UInt64) : UInt8 :=
  match next with
  | some w2 => if recKind w2 == 5 then tagKey else tagString
  | none => tagString

@[inline] def tagOfRecord (w : UInt64) (next : Option UInt64) : UInt8 :=
  let k := w &&& 0xF
  if k == 10 then stringTag next else tagOf k

/-- **The proved implementation.**  Folds the packed records with scalar state.
The bound `16 + 8 * count ≤ size` is the tape's own invariant (`decodeNativeOut`
derives `count` from the size); when it does not hold the specification is used,
so this is total and safe for every `NativeTape`. -/
def summaryOfTapeFast (t : NativeTape) : Summary :=
  if h : 16 + 8 * t.count ≤ t.buffer.size then
    if hu : t.buffer.size < USize.size then
      have hcount : t.count < USize.size := by omega
      have hrem : t.count.toUSize.toNat = t.count := by
        rw [Nat.toUSize_eq, USize.toNat_ofNat_of_lt' hcount]
      have hp : (16 : USize).toNat + 8 * t.count.toUSize.toNat ≤ t.buffer.size := by
        rw [usize_sixteen_toNat, hrem]
        exact h
      let r := foldWordLoop t.buffer 16 t.count.toUSize hp hu seed 0
      { count := r.2.toNat, digest := r.1 }
    else summaryLoop t 0 t.count { count := 0, digest := seed }
  else summaryLoop t 0 t.count { count := 0, digest := seed }

/-- **Arm A's consumer.**  Folds the packed records in the buffer the native
entry returned, without materialising a token list.  The body is the
specification; code generation uses `summaryOfTapeFast`, whose agreement with
this body is `StructuralFoldCorrect.summaryOfTapeFast_eq`. -/
@[implemented_by summaryOfTapeFast]
def summaryOfTape (t : NativeTape) : Summary :=
  summaryLoop t 0 t.count empty

/-- The summary of an accepted native tape, or the refusal. -/
def summaryOfNative (r : Except ParseError NativeTape) : Except ParseError Summary :=
  match r with
  | .ok t => .ok (summaryOfTape t)
  | .error e => .error e

/-! ### The pinned fold vectors -/

/-- A document whose summary is pinned independently by
`probes/bench/structural-oracle.py` (a tree walk, not a token scan). -/
structure Golden where
  name : String
  bytes : ByteArray
  count : Nat
  digest : UInt64
deriving Inhabited

def lit (cs : List UInt8) : ByteArray := ByteString.literal cs

/-- Ten one-tag or few-tag documents, including both empty containers and a
duplicate-free mixed object.  The digests are `structural-oracle.py`'s. -/
def goldens : List Golden :=
  [ { name := "empty-array", bytes := lit [0x5B, 0x5D], count := 2,
      digest := 0x09612b07b5ecb5a5 },
    { name := "empty-object", bytes := lit [0x7B, 0x7D], count := 2,
      digest := 0x08f44b07b5901a25 },
    { name := "string", bytes := lit [0x22, 0x68, 0x65, 0x6C, 0x6C, 0x6F, 0x22],
      count := 1, digest := 0xaf639f4c860184e5 },
    { name := "int", bytes := lit [0x31, 0x32, 0x33], count := 1,
      digest := 0xaf639e4c86018332 },
    { name := "float", bytes := lit [0x31, 0x2E, 0x35], count := 1,
      digest := 0xaf639e4c86018332 },
    { name := "null", bytes := lit [0x6E, 0x75, 0x6C, 0x6C], count := 1,
      digest := 0xaf63e34c8601f871 },
    { name := "true", bytes := lit [0x74, 0x72, 0x75, 0x65], count := 1,
      digest := 0xaf63e94c860202a3 },
    { name := "array", bytes := lit [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x5D],
      count := 5, digest := 0xa7b43aa1b43d63c4 },
    { name := "object",
      bytes := lit [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x2C, 0x22, 0x6F, 0x6B,
                    0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D],
      count := 6, digest := 0xd812d400a9b459c6 },
    { name := "nested",
      bytes := lit [0x5B, 0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D, 0x2C, 0x7B,
                    0x22, 0x62, 0x22, 0x3A, 0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C,
                    0x6E, 0x75, 0x6C, 0x6C, 0x5D, 0x7D, 0x5D],
      count := 13, digest := 0x6a164762bb65e67a } ]

/-! ### Arithmetic helpers for the driver's rows -/

/-- Sixteen lowercase hex digits, zero padded, after `0x`. -/
def hexDigest (u : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 => go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  "0x" ++ String.ofList (go [] u 16)

/-- One line's worth of a summary: the count and the digest. -/
def Summary.render (s : Summary) : String :=
  s!"count={s.count} digest={hexDigest s.digest}"

end LeanLLVM.JSON.StructuralSummary
