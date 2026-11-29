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

/-- **Arm A's consumer.**  Folds the packed records in the buffer the native
entry returned, without materialising a token list. -/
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
