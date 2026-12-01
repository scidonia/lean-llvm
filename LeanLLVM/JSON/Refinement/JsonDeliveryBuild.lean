/-
The delivery builder's contract: `probes/bench/python-delivery/pdjson.c`'s fast
builder over `kernel/json/tape_deliver.h`'s records, and the theorem that the
Python object it constructs is the reference parser's value.

The delivery entry removes work from the producer and hands it to the consumer:
it writes no separator record, carries a number's converted value rather than
its lexeme, and writes an escaped string's decoded bytes into an arena.  The
builder therefore *is* the certified check on that path, and this module states
what it must produce.

## Three layers

* `PyObj` is the abstraction of an ordinary Python value: `None`, `bool`, `int`,
  `float`, `str` (a code-point list), `list`, and `dict`.  A `dict` keeps its
  insertion order and a repeated member keeps its first position and last value,
  which is CPython's own rule (`PyDict_SetItem` on an existing key updates in
  place).  The number rule is stated once, in `toPy`: a lexeme containing `.`,
  `e` or `E` is a float, every other lexeme an arbitrary-precision int.
* `Rec` is the record contract: the kind and the *carried value* each delivery
  record denotes.  A number record carries its converted `Int` or `Binary64`; an
  escaped string record carries the decoded bytes the arena holds.  The 64-bit
  word layout that spells those values is not modelled here — it is pinned by
  the fixture and named as the C refinement's job, exactly as
  `ParseNative.recordToken` decodes the packed tape's words.
* `encTokens` is the producer over a token list: a *linear* walk that emits one
  record per token, or two for an escaped string's key/value pair, and emits
  nothing for `,` and `:`.  That is `tape_deliver.h`'s producer: the nesting is
  implicit in the open/close records.  `buildVal` is the builder over the same
  flat stream.

`buildVal_encTokens` is the theorem: whenever the reference token decoder
(`parseValueTB`, and so `parseValueT`) reads a value from a token list, the
builder over the producer's flat records reads the Python image of that value
and leaves the records of the tokens the reference left.  It is proved by
induction on the fuel both reads decrease; the string leaves are the two
premises `SourceBodyRead` and `EscapedBodyRead` — the consumer's reading of a
source body or of the arena's decoded bytes as the reference scan's code points.
Those are the string half of the producer/consumer contract and are what the C
refinement owes; the number, container, literal and key-shape arms are proved
outright.

`build_delivery_eq_reference` composes it with `decodeTape` through the existing
`tokenDecoderAgrees_of_parse`: on a tape `parseBytes Limits.default doc` accepts,
the builder returns `toPy` of the value `decodeTape` reads.

## The one observable semantic difference

The builder memoises member names (`pd_memo_key`): a distinct name gets one
string object, reused for every occurrence, exactly as CPython's `_json` scanner
does with `scanner->memo`.  So within one built object, two members with equal
names have the *same* key object (`is`-identity), while `==` is unchanged.  The
memo is modelled below as an identity observation (`KeyMemo`), separate from
`PyObj`; `KeyMemo.key_reuses` is the sharing, and `PyObj` equality is untouched.
Outside the 64-slot table, or on a full probe chain, the builder builds the key
without memoising it — the C code's documented fallback — so the sharing is
guaranteed only for names the table holds.

The delivery entry also refuses a number that overflows binary64 (the record
carries an infinity and the builder raises `float_overflow`), where the
reference keeps the lexeme and CPython's `json` returns `inf`.  That is an
acceptance difference, not a value difference; the theorems below take the
finite-float premise `FloatFinite`, and the difference is stated here rather than
hidden.
-/
import LeanLLVM.JSON.Refinement.JsonEventDecode
import LeanLLVM.JSON.Refinement.JsonEventBridgeTokenB
import LeanLLVM.JSON.Refinement.JsonTapeValidate
import LeanLLVM.JSON.Strtod

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanLLVM.Refinement

open LeanLLVM.JSON

/-! ### The Python object abstraction -/

/-- A Python number: an arbitrary-precision `int`, or a binary64 `float`.  A
decimal lexeme's float is `strtodSpec`'s binary64 (`Strtod.lean`), so `-0.0` and
`0.0` stay distinct here as they are in CPython. -/
inductive PyNum where
  | pint (z : Int) : PyNum
  | pfloat (d : Binary64) : PyNum
deriving DecidableEq, Repr

/-- An ordinary Python value's object graph.  `pstr` is a code-point list, not a
byte string: a Python `str` is a sequence of code points, and the builder's
`PyUnicode_*` constructors are read through that abstraction.  A `pdict` is in
insertion order, with a repeated key collapsed to its first position and last
value. -/
inductive PyObj where
  | pnone : PyObj
  | pbool (b : Bool) : PyObj
  | pnum (n : PyNum) : PyObj
  | pstr (cs : List Nat) : PyObj
  | plist (vs : List PyObj) : PyObj
  | pdict (ms : List (List Nat × PyObj)) : PyObj
deriving Repr

/-- Number equality. -/
def PyNum.beq : PyNum → PyNum → Bool
  | .pint a, .pint b => decide (a = b)
  | .pfloat a, .pfloat b => decide (a = b)
  | _, _ => false

/- Computable structural equality on the object graph.  `deriving DecidableEq`
does not generate an instance for a nested inductive like `pdict
(List (List Nat × PyObj))`, so the equality the fixtures use is written out as a
Boolean, as `Spec.Value`'s equality is. -/
mutual
/-- Object equality: kind and contents. -/
def PyObj.beq : PyObj → PyObj → Bool
  | .pnone, .pnone => true
  | .pbool a, .pbool b => decide (a = b)
  | .pnum a, .pnum b => PyNum.beq a b
  | .pstr a, .pstr b => decide (a = b)
  | .plist a, .plist b => PyObj.listBeq a b
  | .pdict a, .pdict b => PyObj.memberBeq a b
  | _, _ => false

/-- Element-list equality. -/
def PyObj.listBeq : List PyObj → List PyObj → Bool
  | [], [] => true
  | a :: as, b :: bs => PyObj.beq a b && PyObj.listBeq as bs
  | _, _ => false

/-- Member-list equality, in insertion order. -/
def PyObj.memberBeq : List (List Nat × PyObj) → List (List Nat × PyObj) → Bool
  | [], [] => true
  | (k, v) :: as, (k', v') :: bs =>
      decide (k = k') && PyObj.beq v v' && PyObj.memberBeq as bs
  | _, _ => false
end

/-- `Option` equality under `PyObj.beq`, for the fixtures. -/
def PyObj.optBeq : Option PyObj → Option PyObj → Bool
  | some a, some b => PyObj.beq a b
  | none, none => true
  | _, _ => false

/-! ### The number rule -/

/-- The number rule's tag: a lexeme containing `.`, `e` or `E` is a Python
float, every other lexeme an int. -/
def isFloatLexeme (lex : Bytes) : Bool :=
  lex.data.toList.any (fun b => b == 0x2E || b == 0x65 || b == 0x45)

/-- The decimal digits of an integer lexeme, after its optional sign. -/
def intDigits : Int → List UInt8 → Int
  | acc, [] => acc
  | acc, b :: rest =>
      if 0x30 ≤ b && b ≤ 0x39 then
        intDigits (acc * 10 + Int.ofNat (b.toNat - 0x30)) rest
      else acc

/-- An integral lexeme's value, as Python's arbitrary-precision int parser reads
it.  A `-0` lexeme is `0`. -/
def intOfLexeme (lex : Bytes) : Int :=
  match lex.data.toList with
  | 0x2D :: rest => - intDigits 0 rest
  | l => intDigits 0 l

/-- Split at the first exponent marker, `[ e [sign] digits ]`. -/
def splitExpL : List UInt8 → List UInt8 × Option (Bool × List UInt8)
  | [] => ([], none)
  | b :: rest =>
      if b == 0x65 || b == 0x45 then
        match rest with
        | 0x2D :: ds => ([], some (true, ds))
        | 0x2B :: ds => ([], some (false, ds))
        | ds => ([], some (false, ds))
      else
        let p := splitExpL rest
        (b :: p.1, p.2)

/-- Split at the first radix point, `[ . digits ]`. -/
def splitFracL : List UInt8 → List UInt8 × Option (List UInt8)
  | [] => ([], none)
  | b :: rest =>
      if b == 0x2E then ([], some rest)
      else
        let p := splitFracL rest
        (b :: p.1, p.2)

/-- A decimal lexeme's RFC 8259 decomposition, in the shape `strtodSpec` takes.
`none` when there are no integer digits; the caller only reaches it on a
lexeme a successful parse produced, which always has them. -/
def decimalOf (lex : Bytes) : Option Decimal :=
  let l := lex.data.toList
  let (neg, body) :=
    match l with
    | 0x2D :: r => (true, r)
    | _ => (false, l)
  let (mant, ex) := splitExpL body
  let (ip, fr) := splitFracL mant
  if ip = [] then none
  else
    some
      { neg := neg
        ip := ByteString.literal ip
        fr := fr.map ByteString.literal
        ex := ex.map (fun p => (p.1, ByteString.literal p.2)) }

/-- The binary64 a decimal lexeme denotes, per the certified number rule.  The
fallback is only for a lexeme with no integer digits, which no accepted document
contains. -/
def floatOfLexeme (lex : Bytes) : Binary64 :=
  match decimalOf lex with
  | some d => strtodSpec d
  | none => .fin false 0 0

/-- The builder refuses a carried infinity; this is `Py_IS_FINITE`'s test.  A
plain function rather than a `Binary64` method, because a `Binary64.foo` defined
here would land in this module's namespace and not on the type's. -/
def isFinite : Binary64 → Bool
  | .inf _ => false
  | .fin _ _ _ => true

/-! ### Dict insertion -/

/-- A key's value in a member list, if any. -/
def lookupKey (k : List Nat) : List (List Nat × PyObj) → Option PyObj
  | [] => none
  | (k', v') :: rest => if k' = k then some v' else lookupKey k rest

/-- Drop every entry for a key. -/
def eraseKey (k : List Nat) : List (List Nat × PyObj) → List (List Nat × PyObj)
  | [] => []
  | (k', v') :: rest =>
      if k' = k then eraseKey k rest else (k', v') :: eraseKey k rest

/-- Insert a member at the head as CPython's `PyDict_SetItem` does, when the list
is the *later* members in document order: a key already present keeps its later
value and moves to the head, so the result is first-position/last-value in
document order.  The reference reader and the builder both use this form. -/
def consMember (k : List Nat) (v : PyObj) (ms : List (List Nat × PyObj)) :
    List (List Nat × PyObj) :=
  match lookupKey k ms with
  | some v' => (k, v') :: eraseKey k ms
  | none => (k, v) :: ms

/-! ### The reference object

`toPy` is what the reference value denotes as an ordinary Python value: numbers
by the number rule, strings by their code points, containers recursively, and
members through `consMember`. -/

mutual
/-- The Python image of a value. -/
def toPy : JSON.Value → PyObj
  | .null => .pnone
  | .bool b => .pbool b
  | .string cs => .pstr cs
  | .number lex =>
      if isFloatLexeme lex then .pnum (.pfloat (floatOfLexeme lex))
      else .pnum (.pint (intOfLexeme lex))
  | .array vs => .plist (toPyList vs)
  | .object ms => .pdict (toPyMembers ms)

/-- The Python image of an array's elements.  Spelled as its own recursion so
`toPy`'s structural decrease is visible: `List.map` would hide the recursive
call from the equation compiler. -/
def toPyList : List JSON.Value → List PyObj
  | [] => []
  | v :: vs => toPy v :: toPyList vs

/-- The Python image of an ordered member list. -/
def toPyMembers : List (List Nat × JSON.Value) → List (List Nat × PyObj)
  | [] => []
  | (k, v) :: rest => consMember k (toPy v) (toPyMembers rest)
end

/-! ### The record contract

Each record denotes a kind and the value the delivery producer carried.  A
number record's two packed words decode to the `Int` or `Binary64` written here;
an escaped string record's span points at the arena bytes written here.  THE
WORD LAYOUT IS NOT THIS MODULE'S CLAIM: `tape_deliver.h` fixes it, the fixture
below pins the semantic records, and the C refinement that the packed words
decode to them is owed. -/
inductive Rec where
  /-- `[` -/
  | obracket : Rec
  /-- `]` -/
  | cbracket : Rec
  /-- `{` -/
  | obrace : Rec
  /-- `}` -/
  | cbrace : Rec
  /-- `null` -/
  | nullR : Rec
  /-- `true` -/
  | trueR : Rec
  /-- `false` -/
  | falseR : Rec
  /-- `TAPE_DELIVER_NUMBER_INT`: the carried two's-complement int64 as an
  `Int`, and word 1's source start. -/
  | intR (z : Int) (src : Nat) : Rec
  /-- `TAPE_DELIVER_NUMBER_FLOAT`: the carried binary64, and word 1's source
  start (the refusal offset for an infinity). -/
  | floatR (d : Binary64) (src : Nat) : Rec
  /-- `TAPE_DELIVER_NUMBER_BIGINT`: the lexeme's source span, for Python's
  arbitrary-precision parse. -/
  | bigintR (start stop : Nat) : Rec
  /-- `TAPE_DELIVER_STRING`: the source span, quotes included; the body needs no
  decoding. -/
  | sourceStr (start stop : Nat) : Rec
  /-- `TAPE_DELIVER_STRING_ARENA`: the decoded bytes the arena holds for this
  member. -/
  | arenaStr (bytes : List UInt8) : Rec
deriving DecidableEq, Repr

/-- A source span of `bs`: `bs[a, b)` as bytes.  The same expression
`parseValueTB` uses for a number's lexeme. -/
def spanOf (bs : Bytes) (a b : Nat) : Bytes := (bs.drop a).take (b - a)

/-- A string token's body, the bytes between its quotes. -/
def bodyOf (doc : Bytes) (s : Span) : List UInt8 :=
  ((doc.drop (s.start + 1)).take (s.stop - 1 - (s.start + 1))).data.toList

/-- Whether a body has a backslash.  The delivery producer's source/arena choice
is "no stage-1 special byte", and an accepted document has no raw control byte,
so this is that rule at our level. -/
def hasBackslash (l : List UInt8) : Bool := l.any (fun b => b == 0x5C)

/-- The certified expander's write for a body: the bytes the arena holds for an
escaped string.  `escapeDecode` at the body's own positions; a control byte
makes it refuse, and an accepted document has none, so this is the write the
producer performs. -/
def expandBody (body : List UInt8) : List UInt8 :=
  match escapeDecode body (bodyPositions body) with
  | .decoded out _ => out
  | .refused _ _ => []

/-- An `Int` that fits a signed 64-bit integer, the `intR`/`bigintR` split. -/
def isInt64 (z : Int) : Bool := decide (-(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63)

/-- The record a number token denotes. -/
def numberRec (doc : Bytes) (s : Span) : Rec :=
  let lex := spanOf doc s.start s.stop
  let z := intOfLexeme lex
  if isFloatLexeme lex then .floatR (floatOfLexeme lex) s.start
  else if isInt64 z then .intR z s.start
  else .bigintR s.start s.stop

/-- The records a string token denotes, and the source/arena choice. -/
def stringRec (doc : Bytes) (s : Span) : List Rec :=
  let body := bodyOf doc s
  if hasBackslash body then [.arenaStr (expandBody body)]
  else [.sourceStr s.start s.stop]

/-- The producer's flat record stream for a token list: one record per token,
nothing for `,` and `:`, and a string token's records in place.  The nesting is
implicit in the open/close records, which is exactly the delivery entry's
record shape. -/
def encTokens (doc : Bytes) : List Token → List Rec
  | [] => []
  | .null _ :: rest => .nullR :: encTokens doc rest
  | .bool true _ :: rest => .trueR :: encTokens doc rest
  | .bool false _ :: rest => .falseR :: encTokens doc rest
  | .number s :: rest => numberRec doc s :: encTokens doc rest
  | .string s :: rest => stringRec doc s ++ encTokens doc rest
  | .punct .openBracket _ :: rest => .obracket :: encTokens doc rest
  | .punct .closeBracket _ :: rest => .cbracket :: encTokens doc rest
  | .punct .openBrace _ :: rest => .obrace :: encTokens doc rest
  | .punct .closeBrace _ :: rest => .cbrace :: encTokens doc rest
  | .punct .comma _ :: rest => encTokens doc rest
  | .punct .colon _ :: rest => encTokens doc rest

/-! ### The builder

The model of `deliver_value_fast`.  `sourceStr`/`arenaStr` are read through
`escapeCodePoints`, the read of a validated UTF-8 body; a big integer's lexeme is
read by `intOfLexeme`; a key is inserted by `consMember`.  The memo is not a
parameter because it changes only identity, which is modelled separately below.
-/

mutual
/-- Build one value at the head of the record stream. -/
def buildVal (doc : Bytes) (fuel : Nat) (recs : List Rec) : Option (PyObj × List Rec) :=
  match fuel, recs with
  | 0, _ => none
  | _, [] => none
  | f + 1, r :: rest =>
      match r with
      | .nullR => some (.pnone, rest)
      | .trueR => some (.pbool true, rest)
      | .falseR => some (.pbool false, rest)
      | .intR z _ => some (.pnum (.pint z), rest)
      | .floatR d _ =>
          if isFinite d then some (.pnum (.pfloat d), rest) else none
      | .bigintR a b => some (.pnum (.pint (intOfLexeme (spanOf doc a b))), rest)
      | .sourceStr a b =>
          match escapeCodePoints (bodyOf doc ⟨a, b⟩) with
          | some cs => some (.pstr cs, rest)
          | none => none
      | .arenaStr bytes =>
          match escapeCodePoints bytes with
          | some cs => some (.pstr cs, rest)
          | none => none
      | .obracket =>
          match buildElems doc f rest with
          | some (vs, rest') => some (.plist vs, rest')
          | none => none
      | .obrace =>
          match buildMembers doc f rest with
          | some (ms, rest') => some (.pdict ms, rest')
          | none => none
      | .cbracket => none
      | .cbrace => none

/-- Build an array's elements, up to and consuming the closing record. -/
def buildElems (doc : Bytes) (fuel : Nat) (recs : List Rec) :
    Option (List PyObj × List Rec) :=
  match fuel, recs with
  | 0, _ => none
  | _, [] => none
  | f + 1, .cbracket :: rest => some ([], rest)
  | f + 1, r :: rest =>
      match buildVal doc f (r :: rest) with
      | none => none
      | some (v, rest') =>
          match buildElems doc f rest' with
          | some (vs, r') => some (v :: vs, r')
          | none => none

/-- The key a string record denotes. -/
def keyOf (doc : Bytes) (r : Rec) : Option (List Nat) :=
  match r with
  | .sourceStr a b =>
      match escapeCodePoints (bodyOf doc ⟨a, b⟩) with
      | some cs => some cs
      | none => none
  | .arenaStr bytes => escapeCodePoints bytes
  | _ => none

/-- Build an object's members, up to and consuming the closing record. -/
def buildMembers (doc : Bytes) (fuel : Nat) (recs : List Rec) :
    Option (List (List Nat × PyObj) × List Rec) :=
  match fuel, recs with
  | 0, _ => none
  | _, [] => none
  | f + 1, .cbrace :: rest => some ([], rest)
  | f + 1, r :: rest =>
      match keyOf doc r with
      | none => none
      | some k =>
          match buildVal doc f rest with
          | none => none
          | some (v, rest') =>
              match buildMembers doc f rest' with
              | some (ms, r') => some (consMember k v ms, r')
              | none => none
end

/-! ### The string leaves, and the finite-float premise -/

/-- The consumer's reading of a source body is the reference scan's code points. -/
def SourceBodyRead (doc : Bytes) : Prop :=
  ∀ (s : Span) (cs : List Nat),
    (∃ stop, scanCharsEnd doc (s.start + 1) 0 = .ok (cs, stop)) →
    hasBackslash (bodyOf doc s) = false →
    escapeCodePoints (bodyOf doc s) = some cs

/-- The consumer's reading of the arena's decoded bytes is the reference scan's
code points. -/
def EscapedBodyRead (doc : Bytes) : Prop :=
  ∀ (s : Span) (cs : List Nat),
    (∃ stop, scanCharsEnd doc (s.start + 1) 0 = .ok (cs, stop)) →
    hasBackslash (bodyOf doc s) = true →
    escapeCodePoints (expandBody (bodyOf doc s)) = some cs

/-- Every float lexeme presents a finite binary64, so the builder never refuses
one.  The reference accepts an overflowing lexeme; the delivery entry does not. -/
def FloatFinite (doc : Bytes) : Prop :=
  ∀ (lex : Bytes) (neg : Bool), isFloatLexeme lex = true → floatOfLexeme lex ≠ .inf neg

/-! ### Leaf build lemmas, with an arbitrary continuation -/

/-- A number record builds the Python number the rule names, leaving the rest of
the stream to the caller. -/
theorem build_numberRec_cons (doc : Bytes) (hfin : FloatFinite doc) (fuel : Nat)
    (s : Span) (rest : List Rec) :
    buildVal doc (fuel + 1) (numberRec doc s :: rest) =
      some (toPy (.number (spanOf doc s.start s.stop)), rest) := by
  unfold numberRec
  cases hf : isFloatLexeme (spanOf doc s.start s.stop) with
  | true =>
      have hfin' : isFinite (floatOfLexeme (spanOf doc s.start s.stop)) = true := by
        cases h : floatOfLexeme (spanOf doc s.start s.stop) with
        | inf neg => exact absurd h (hfin _ neg hf)
        | fin neg e m => rfl
      simp [hf, toPy, buildVal, hfin']
  | false =>
      cases hi : isInt64 (intOfLexeme (spanOf doc s.start s.stop)) with
      | true => simp [hf, hi, toPy, buildVal]
      | false => simp [hf, hi, toPy, buildVal]

/-- A source string record builds the code points the reference scan read. -/
theorem build_sourceStr_cons (doc : Bytes) (fuel : Nat) (s : Span) (cs : List Nat)
    (rest : List Rec)
    (h : escapeCodePoints (bodyOf doc s) = some cs) :
    buildVal doc (fuel + 1) (.sourceStr s.start s.stop :: rest) = some (.pstr cs, rest) := by
  simp only [buildVal, h]

/-- An arena string record builds the code points the reference scan read. -/
theorem build_arenaStr_cons (doc : Bytes) (fuel : Nat) (s : Span) (cs : List Nat)
    (rest : List Rec)
    (h : escapeCodePoints (expandBody (bodyOf doc s)) = some cs) :
    buildVal doc (fuel + 1) (.arenaStr (expandBody (bodyOf doc s)) :: rest) =
      some (.pstr cs, rest) := by
  simp only [buildVal, h]

/-! ### Reading a non-closing first record

`parseElemsTB` and the builder both single out their closing token/record, so a
first element that is not `]` (resp. `}`) unfolds through the general arm.  These
two lemmas state that unfolding once, for proofs that cannot see the token's
constructor. -/

/-- `parseElemsTB` at a first token that is not `]`. -/
theorem parseElemsTB_cons_of_not_close {bs : Bytes} {f : Nat} {tok : Token}
    {rest : List Token}
    (hne : ∀ s, tok ≠ .punct .closeBracket s) :
    parseElemsTB bs (f + 1) (tok :: rest) =
      (match parseValueTB bs f (tok :: rest) with
       | some (v, r) =>
           match r with
           | .punct .comma _ :: rest'' =>
               (match parseElemsTB bs f rest'' with
                | some (vs, r') => some (v :: vs, r')
                | none => none)
           | .punct .closeBracket _ :: rest'' => some ([v], rest'')
           | _ => none
       | none => none) := by
  cases tok with
  | punct k s =>
      cases k with
      | closeBracket => exact absurd rfl (hne s)
      | openBracket => rfl
      | openBrace => rfl
      | closeBrace => rfl
      | comma => rfl
      | colon => rfl
  | null s => rfl
  | bool b s => rfl
  | number s => rfl
  | string s => rfl

/-- `parseMembersTB` at a string key: the exact shape its equation unfolds to. -/
theorem parseMembersTB_cons_of_string {bs : Bytes} {f : Nat} {s : Span}
    {rest : List Token} :
    parseMembersTB bs (f + 1) (.string s :: rest) =
      (match scanCharsEnd bs (s.start + 1) 0 with
       | .error _ => none
       | .ok (cs, _) =>
           match rest with
           | .punct .colon _ :: rest1 =>
               match rest1 with
               | [] => none
               | v :: vs =>
                   match parseValueTB bs f (v :: vs) with
                   | some (val, rest') =>
                       match rest' with
                       | .punct .comma _ :: rest'' =>
                           (match parseMembersTB bs f rest'' with
                            | some (ms, r) => some ((cs, val) :: ms, r)
                            | none => none)
                       | .punct .closeBrace _ :: rest'' => some ([(cs, val)], rest'')
                       | _ => none
                   | none => none
           | _ => none) := rfl

/-- A value read at positive fuel leaves the element builder at its closing
`]`.  The fuel's zero case is impossible because the value read refused it. -/
theorem buildElems_cbracket_of_parse {doc : Bytes} {fuel : Nat} {tok : Token}
    {rest : List Token} {v : JSON.Value} {s : Span} {rest2 : List Token} {rs : List Rec}
    (hv : parseValueTB doc fuel (tok :: rest) = some (v, .punct .closeBracket s :: rest2)) :
    buildElems doc fuel (.cbracket :: rs) = some ([], rs) := by
  cases fuel with
  | zero => simp [parseValueTB] at hv
  | succ f => simp [buildElems]

/-- A value read at positive fuel leaves the member builder at its closing `}`. -/
theorem buildMembers_cbrace_of_parse {doc : Bytes} {fuel : Nat} {tok : Token}
    {rest : List Token} {v : JSON.Value} {s : Span} {rest2 : List Token} {rs : List Rec}
    (hv : parseValueTB doc fuel (tok :: rest) = some (v, .punct .closeBrace s :: rest2)) :
    buildMembers doc fuel (.cbrace :: rs) = some ([], rs) := by
  cases fuel with
  | zero => simp [parseValueTB] at hv
  | succ f => simp [buildMembers]

/-- `buildElems` at a first record that is not `]`. -/
theorem buildElems_cons_of_not_close {doc : Bytes} {f : Nat} {r : Rec} {rs : List Rec}
    (hr : r ≠ .cbracket) :
    buildElems doc (f + 1) (r :: rs) =
      (match buildVal doc f (r :: rs) with
       | none => none
       | some (v, rest') =>
           match buildElems doc f rest' with
           | some (vs, r') => some (v :: vs, r')
           | none => none) := by
  cases r <;> simp_all [buildElems]

/-- A token the value read accepts is a value-start token, so its record stream
is nonempty and its first record is not the closing `]`.  (A `,`- or
`:`-prefixed list may encode to an empty stream or to one beginning with a later
`]`, which is why the hypothesis is the value read, not nonemptiness.) -/
theorem encTokens_value_head {doc : Bytes} {fuel : Nat} {tok : Token}
    {rest : List Token} {v : JSON.Value} {restv : List Token}
    (hv : parseValueTB doc fuel (tok :: rest) = some (v, restv)) :
    ∃ r rs, encTokens doc (tok :: rest) = r :: rs ∧ r ≠ .cbracket := by
  cases fuel with
  | zero => simp [parseValueTB] at hv
  | succ f =>
      cases tok with
      | punct k s =>
          cases k with
          | closeBracket => simp [parseValueTB] at hv
          | closeBrace => simp [parseValueTB] at hv
          | comma => simp [parseValueTB] at hv
          | colon => simp [parseValueTB] at hv
          | openBracket => exact ⟨.obracket, _, rfl, by simp⟩
          | openBrace => exact ⟨.obrace, _, rfl, by simp⟩
      | null s => exact ⟨.nullR, _, rfl, by simp⟩
      | bool b s => cases b <;> exact ⟨_, _, rfl, by simp [encTokens]⟩
      | number s =>
          refine ⟨numberRec doc s, _, rfl, ?_⟩
          unfold numberRec
          by_cases h1 : isFloatLexeme (spanOf doc s.start s.stop) = true
          · simp [h1]
          · by_cases h2 : isInt64 (intOfLexeme (spanOf doc s.start s.stop)) = true
            · simp [h1, h2]
            · simp [h1, h2]
      | string s =>
          cases hb : hasBackslash (bodyOf doc s) with
          | true =>
              exact ⟨.arenaStr (expandBody (bodyOf doc s)), encTokens doc rest,
                by simp [encTokens, stringRec, hb], by simp⟩
          | false =>
              exact ⟨.sourceStr s.start s.stop, encTokens doc rest,
                by simp [encTokens, stringRec, hb], by simp⟩

/-! ### The theorem

The builder and the reference read consume the same tokens at the same fuel;
each recursive call decreases the fuel.  The producer's stream is flat, so the
builder's remainder is exactly `encTokens` of the reference's remaining tokens —
no record-list composition is needed. -/

mutual
/-- The value read's records build the Python image of the value. -/
theorem buildVal_encTokens (doc : Bytes) (hsrc : SourceBodyRead doc)
    (hesc : EscapedBodyRead doc) (hfin : FloatFinite doc) :
    ∀ (fuel : Nat) (toks : List Token) (v : JSON.Value) (rest : List Token),
      parseValueTB doc fuel toks = some (v, rest) →
      buildVal doc fuel (encTokens doc toks) = some (toPy v, encTokens doc rest)
  | 0, toks, v, rest, h => by simp [parseValueTB] at h
  | fuel + 1, [], v, rest, h => by simp [parseValueTB] at h
  | fuel + 1, .null s :: rest, v, rest', h => by
      simp only [parseValueTB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [encTokens, buildVal, toPy]
  | fuel + 1, .bool true s :: rest, v, rest', h => by
      simp only [parseValueTB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [encTokens, buildVal, toPy]
  | fuel + 1, .bool false s :: rest, v, rest', h => by
      simp only [parseValueTB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [encTokens, buildVal, toPy]
  | fuel + 1, .number s :: rest, v, rest', h => by
      simp only [parseValueTB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact build_numberRec_cons doc hfin fuel s (encTokens doc rest)
  | fuel + 1, .string s :: rest, v, rest', h => by
      cases hs : scanCharsEnd doc (s.start + 1) 0 with
      | error e => simp [parseValueTB, hs] at h
      | ok p =>
          obtain ⟨cs, stop⟩ := p
          simp only [parseValueTB, hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          by_cases hb : hasBackslash (bodyOf doc s) = true
          · simpa [encTokens, stringRec, hb, toPy] using
              build_arenaStr_cons doc fuel s cs (encTokens doc rest)
                (hesc s cs ⟨stop, hs⟩ hb)
          · have hbf : hasBackslash (bodyOf doc s) = false := by
              cases hbc : hasBackslash (bodyOf doc s) <;> simp_all
            have hkey := hsrc s cs ⟨stop, hs⟩ hbf
            simpa [encTokens, stringRec, hbf, toPy] using
              build_sourceStr_cons doc fuel s cs (encTokens doc rest) hkey
  | fuel + 1, .punct .openBracket s :: rest, v, rest', h => by
      simp only [parseValueTB] at h
      cases he : parseElemsTB doc fuel rest with
      | none => simp only [he] at h; cases h
      | some p =>
          obtain ⟨vs, rest1⟩ := p
          simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [encTokens, buildVal, he,
            buildElems_encTokens doc hsrc hesc hfin fuel rest vs rest1 he, toPy]
  | fuel + 1, .punct .openBrace s :: rest, v, rest', h => by
      simp only [parseValueTB] at h
      cases he : parseMembersTB doc fuel rest with
      | none => simp only [he] at h; cases h
      | some p =>
          obtain ⟨ms, rest1⟩ := p
          simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [encTokens, buildVal, he,
            buildMembers_encTokens doc hsrc hesc hfin fuel rest ms rest1 he, toPy]
  | fuel + 1, .punct .closeBracket s :: rest, v, rest', h => by
      simp [parseValueTB] at h
  | fuel + 1, .punct .closeBrace s :: rest, v, rest', h => by
      simp [parseValueTB] at h
  | fuel + 1, .punct .comma s :: rest, v, rest', h => by
      simp [parseValueTB] at h
  | fuel + 1, .punct .colon s :: rest, v, rest', h => by
      simp [parseValueTB] at h

/-- The element read's records build the Python image of the elements. -/
theorem buildElems_encTokens (doc : Bytes) (hsrc : SourceBodyRead doc)
    (hesc : EscapedBodyRead doc) (hfin : FloatFinite doc) :
    ∀ (fuel : Nat) (toks : List Token) (vs : List JSON.Value) (rest : List Token),
      parseElemsTB doc fuel toks = some (vs, rest) →
      buildElems doc fuel (encTokens doc toks) = some (toPyList vs, encTokens doc rest)
  | 0, toks, vs, rest, h => by simp [parseElemsTB] at h
  | fuel + 1, [], vs, rest, h => by simp [parseElemsTB] at h
  | fuel + 1, .punct .closeBracket s :: rest, vs, rest', h => by
      simp only [parseElemsTB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [encTokens, buildElems, toPyList]
  | fuel + 1, tok :: rest, vs, rest', h => by
      by_cases hcl : ∃ s, tok = .punct .closeBracket s
      · obtain ⟨s, rfl⟩ := hcl
        simp only [parseElemsTB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [encTokens, buildElems, toPyList]
      · have hne : ∀ s, tok ≠ .punct .closeBracket s := by
          intro s hs; exact hcl ⟨s, hs⟩
        rw [parseElemsTB_cons_of_not_close (bs := doc) (f := fuel) (tok := tok)
          (rest := rest) hne] at h
        cases hv : parseValueTB doc fuel (tok :: rest) with
        | none => simp [hv] at h
        | some p =>
            obtain ⟨v, rest1⟩ := p
            obtain ⟨r, rs, hhead, hr⟩ := encTokens_value_head hv
            have hbval : buildVal doc fuel (r :: rs) =
                some (toPy v, encTokens doc rest1) := by
              rw [← hhead]
              exact buildVal_encTokens doc hsrc hesc hfin fuel (tok :: rest) v rest1 hv
            rw [hhead] at ⊢
            cases rest1 with
            | nil => simp only [hv] at h; cases h
            | cons tok1 rest2 =>
                cases tok1 with
                | punct k1 s1 =>
                    cases k1 with
                    | comma =>
                        cases hm : parseElemsTB doc fuel rest2 with
                        | none => simp only [hv, hm] at h; cases h
                        | some pm =>
                            obtain ⟨vst, restm⟩ := pm
                            simp only [hv, hm, Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨rfl, rfl⟩ := h
                            rw [buildElems_cons_of_not_close (doc := doc)
                              (f := fuel) (r := r) (rs := rs) hr, hbval]
                            simp only [encTokens,
                              buildElems_encTokens doc hsrc hesc hfin fuel rest2 vst restm hm,
                              toPyList]
                    | closeBracket =>
                        simp only [hv, Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        rw [buildElems_cons_of_not_close (doc := doc)
                          (f := fuel) (r := r) (rs := rs) hr, hbval]
                        simp only [encTokens]
                        rw [buildElems_cbracket_of_parse hv]
                        simp [buildElems, toPyList]
                    | openBracket => simp only [hv] at h; cases h
                    | openBrace => simp only [hv] at h; cases h
                    | closeBrace => simp only [hv] at h; cases h
                    | colon => simp only [hv] at h; cases h
                | null s1 => simp only [hv] at h; cases h
                | bool b s1 => simp only [hv] at h; cases h
                | number s1 => simp only [hv] at h; cases h
                | string s1 => simp only [hv] at h; cases h

/-- The member read's records build the Python image of the members. -/
theorem buildMembers_encTokens (doc : Bytes) (hsrc : SourceBodyRead doc)
    (hesc : EscapedBodyRead doc) (hfin : FloatFinite doc) :
    ∀ (fuel : Nat) (toks : List Token) (ms : List (List Nat × JSON.Value))
      (rest : List Token),
      parseMembersTB doc fuel toks = some (ms, rest) →
      buildMembers doc fuel (encTokens doc toks) = some (toPyMembers ms, encTokens doc rest)
  | 0, toks, ms, rest, h => by simp [parseMembersTB] at h
  | fuel + 1, [], ms, rest, h => by simp [parseMembersTB] at h
  | fuel + 1, tok :: rest, ms, rest', h => by
      cases tok with
      | punct k s =>
          cases k with
          | closeBrace =>
              simp only [parseMembersTB, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [encTokens, buildMembers, toPyMembers]
          | _ => simp [parseMembersTB] at h
      | string s =>
          rw [parseMembersTB_cons_of_string] at h
          cases hs : scanCharsEnd doc (s.start + 1) 0 with
          | error e => simp [hs] at h
          | ok p =>
              obtain ⟨cs, stop⟩ := p
              simp only [hs] at h
              cases rest with
              | nil => simp at h
              | cons tok1 rest1 =>
                  cases tok1 with
                  | punct k1 s1 =>
                      cases k1 with
                      | colon =>
                          cases rest1 with
                          | nil => simp at h
                          | cons vhead vtail =>
                              cases hv : parseValueTB doc fuel (vhead :: vtail) with
                              | none => simp [hv] at h
                              | some pv =>
                                  obtain ⟨v, restv⟩ := pv
                                  simp only [hv] at h
                                  cases restv with
                                  | nil => simp at h
                                  | cons tok2 rest2 =>
                                      cases tok2 with
                                      | punct k2 s2 =>
                                          cases k2 with
                                          | comma =>
                                              cases hm : parseMembersTB doc fuel rest2 with
                                              | none => simp [hm] at h
                                              | some pm =>
                                                  obtain ⟨mst, restm⟩ := pm
                                                  simp only [hm] at h
                                                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                  obtain ⟨hms, hrest⟩ := h
                                                  subst hms; subst hrest
                                                  by_cases hb : hasBackslash (bodyOf doc s) = true
                                                  · have hkey := hesc s cs ⟨stop, hs⟩ hb
                                                    simp only [encTokens, stringRec, hb,
                                                      List.cons_append, List.nil_append, toPyMembers]
                                                    simp [buildMembers, keyOf, hkey,
                                                      buildVal_encTokens doc hsrc hesc hfin fuel
                                                        (vhead :: vtail) v
                                                        (.punct .comma s2 :: rest2) hv,
                                                      encTokens,
                                                      buildMembers_encTokens doc hsrc hesc hfin fuel
                                                        rest2 mst restm hm,
                                                      toPyMembers, consMember]
                                                  · have hbf : hasBackslash (bodyOf doc s) = false := by
                                                      cases hbc : hasBackslash (bodyOf doc s)
                                                        <;> simp_all
                                                    have hkey := hsrc s cs ⟨stop, hs⟩ hbf
                                                    simp only [encTokens, stringRec, hbf,
                                                      Bool.false_eq_true, if_false,
                                                      List.cons_append, List.nil_append]
                                                    simp [buildMembers, keyOf, hkey,
                                                      buildVal_encTokens doc hsrc hesc hfin fuel
                                                        (vhead :: vtail) v
                                                        (.punct .comma s2 :: rest2) hv,
                                                      encTokens,
                                                      buildMembers_encTokens doc hsrc hesc hfin fuel
                                                        rest2 mst restm hm,
                                                      toPyMembers, consMember]
                                          | closeBrace =>
                                              simp only [hv, Option.some.injEq, Prod.mk.injEq] at h
                                              obtain ⟨hms, hrest⟩ := h
                                              subst hms; subst hrest
                                              by_cases hb : hasBackslash (bodyOf doc s) = true
                                              · have hkey := hesc s cs ⟨stop, hs⟩ hb
                                                simp only [encTokens, stringRec, hb,
                                                  List.cons_append, List.nil_append]
                                                simp [buildMembers, keyOf, hkey,
                                                  buildVal_encTokens doc hsrc hesc hfin fuel
                                                    (vhead :: vtail) v
                                                    (.punct .closeBrace s2 :: rest2) hv,
                                                  encTokens]
                                                rw [buildMembers_cbrace_of_parse hv]
                                                simp [buildMembers, toPyMembers, consMember]
                                              · have hbf : hasBackslash (bodyOf doc s) = false := by
                                                  cases hbc : hasBackslash (bodyOf doc s)
                                                    <;> simp_all
                                                have hkey := hsrc s cs ⟨stop, hs⟩ hbf
                                                simp only [encTokens, stringRec, hbf,
                                                  Bool.false_eq_true, if_false,
                                                  List.cons_append, List.nil_append]
                                                simp [buildMembers, keyOf, hkey,
                                                  buildVal_encTokens doc hsrc hesc hfin fuel
                                                    (vhead :: vtail) v
                                                    (.punct .closeBrace s2 :: rest2) hv,
                                                  encTokens]
                                                rw [buildMembers_cbrace_of_parse hv]
                                                simp [buildMembers, toPyMembers, consMember]
                                          | _ => simp [hv] at h
                                      | null s2 => simp [hv] at h
                                      | bool b s2 => simp [hv] at h
                                      | number s2 => simp [hv] at h
                                      | string s2 => simp [hv] at h
                      | _ => simp at h
                  | null s1 => simp at h
                  | bool b s1 => simp at h
                  | number s1 => simp at h
                  | string s1 => simp at h
      | null s => simp [parseMembersTB] at h
      | bool b s => simp [parseMembersTB] at h
      | number s => simp [parseMembersTB] at h

end

/-! ### The public statement -/

/-- **The builder delivers the reference's value.**  On a document the reference
entry accepts at the default limits, the records the delivery producer writes for
the reference tape, read by the builder, produce `toPy` of the value `decodeTape`
reads.  The tape's tokens are the reference's, so the only premises are the two
string-leaf readings and the finite-float acceptance premise. -/
theorem build_delivery_eq_reference (doc : Bytes) (hsrc : SourceBodyRead doc)
    (hesc : EscapedBodyRead doc) (hfin : FloatFinite doc) {t : Tape}
    (hparse : parseBytes Limits.default doc = .ok t) :
    ∃ v, decodeTape t = some v ∧
      buildVal doc (t.tokens.length + 1) (encTokens doc t.tokens) = some (toPy v, []) := by
  obtain ⟨v, hdec, hin, -⟩ := decodeTape_correct Limits.default doc t hparse
  have hlit : ByteString.literal doc.data.toList = doc := by
    rw [← ByteString.toList_eq_data_toList]
    exact ByteString.literal_toList doc
  have hagree : parseValueT t = decodeTape t := by
    apply tokenDecoderAgrees_of_parse (bs := doc.data.toList)
    rw [hlit]
    exact hparse
  rw [hdec] at hagree
  unfold parseValueT at hagree
  rw [hin] at hagree
  -- `parseValueT` is the token read at the token count's fuel; its match on
  -- `some (v, [])` is where the whole-list consumption is recorded.
  cases hpt : parseValueTB doc (t.tokens.length + 1) t.tokens with
  | none => simp [parseValueT, hpt] at hagree
  | some p =>
      obtain ⟨v0, r0⟩ := p
      cases r0 with
      | nil =>
          simp only [hpt, Option.some.injEq] at hagree
          subst hagree
          rw [buildVal_encTokens doc hsrc hesc hfin (t.tokens.length + 1) t.tokens v0 [] hpt]
          exact ⟨v0, hdec, by simp [encTokens]⟩
      | cons tok r => simp [hpt] at hagree

/-! ### Identity: the key memo

The memo is the C builder's 64-slot table (`pd_memo_key`).  It is an identity
observation: a name's bytes pick one allocated string object, and a later
member with the same bytes gets the same object.  CPython's `_json` scanner
memoises keys the same way (`scanner->memo`), so across members that hit the
table a key reads as the *same* object there too, and `==` is unaffected either
way.  The model keeps the map the probes implement rather than the hash
arithmetic; the table's size, its probe order and its full-table fallback only
decide *whether* a name is shared, never whether the value is right. -/

/-- An allocated key object's identity. -/
abbrev KeyId := Nat

/-- The memo's observable state: name bytes to the object allocated for them,
and the next identity to hand out. -/
structure KeyMemo where
  entries : List (List UInt8 × KeyId)
  next : KeyId
deriving Repr

namespace KeyMemo

/-- The table's entries, in order. -/
private def lookupGo (k : List UInt8) : List (List UInt8 × KeyId) → Option KeyId
  | [] => none
  | (k', i) :: rest => if k' = k then some i else lookupGo k rest

/-- A name's object in the table, if it has one. -/
def lookup (m : KeyMemo) (k : List UInt8) : Option KeyId :=
  lookupGo k m.entries

/-- Build or reuse a key object: the `pd_memo_key` hit path is `lookup`, and a
miss allocates one identity and records it. -/
def key (m : KeyMemo) (k : List UInt8) : KeyId × KeyMemo :=
  match m.lookup k with
  | some i => (i, m)
  | none => (m.next, { entries := (k, m.next) :: m.entries, next := m.next + 1 })

/-- **The sharing clause.**  A name the table holds reads back as its recorded
object, so two members with equal name bytes that both hit the table carry the
same key object — the `is`-identity `pd_memo_key` and CPython's `scanner->memo`
both produce.  Equality of the delivered value does not mention this identity. -/
theorem key_reuses (m : KeyMemo) (k : List UInt8) (i : KeyId)
    (h : m.lookup k = some i) : (m.key k).1 = i := by
  simp only [key, h]

/-- A miss records the name, so a later equal name is a hit. -/
theorem key_records (m : KeyMemo) (k : List UInt8) (h : m.lookup k = none) :
    (m.key k).2.lookup k = some (m.key k).1 := by
  simp only [key, h]
  simp [lookup, lookupGo]

end KeyMemo

/-! ### The fixture

`{"a":1,"b":[true,2.5,"x"]}`.  The record stream is pinned record by record, so
a change to the producer's choice (a string tag, an int/float split, a span) is a
failed pin, and the built object is pinned against the reference reader.  The
spans are the token spans: `"a"` is `1..4`, `1` is `5..6`, `"b"` is `7..10`,
`true` is `12..16`, `2.5` is `17..20`, `"x"` is `21..24`. -/

/-- The fixture document. -/
def fixtureDoc : Bytes :=
  ByteString.literal
    [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x2C, 0x22, 0x62, 0x22, 0x3A, 0x5B,
     0x74, 0x72, 0x75, 0x65, 0x2C, 0x32, 0x2E, 0x35, 0x2C, 0x22, 0x78, 0x22,
     0x5D, 0x7D]

/-- The producer's record stream for the fixture document. -/
def fixtureRecords (doc : Bytes) : Option (List Rec) :=
  match parseBytes Limits.default doc with
  | .ok t => some (encTokens doc t.tokens)
  | .error _ => none

/-- The built object for the fixture document. -/
def fixtureBuilt (doc : Bytes) : Option PyObj :=
  match parseBytes Limits.default doc with
  | .ok t =>
      match buildVal doc (t.tokens.length + 1) (encTokens doc t.tokens) with
      | some (v, []) => some v
      | _ => none
  | .error _ => none

/-- The reference reader's object for the fixture document. -/
def fixtureReference (doc : Bytes) : Option PyObj :=
  match parseBytes Limits.default doc with
  | .ok t => (parseValueT t).map toPy
  | .error _ => none

/- The producer's record stream: nested containers are open/close records in
order, `,` and `:` emit nothing, the string bodies are source spans, `1` is an
int record and `2.5` a float record. -/
#guard decide (fixtureRecords fixtureDoc = some
  [.obrace, .sourceStr 1 4, .intR 1 5, .sourceStr 7 10, .obracket, .trueR,
   .floatR (floatOfLexeme (spanOf fixtureDoc 17 20)) 17, .sourceStr 21 24,
   .cbracket, .cbrace])

/- The built object, exactly: the dict's members in document order, the int and
float the number rule names, and the list. -/
#guard PyObj.optBeq (fixtureBuilt fixtureDoc) (some
  (.pdict
    [([0x61], .pnum (.pint 1)),
     ([0x62], .plist
       [.pbool true, .pnum (.pfloat (floatOfLexeme (spanOf fixtureDoc 17 20))),
        .pstr [0x78]])]))

/- The builder and the reference reader agree on the fixture. -/
#guard PyObj.optBeq (fixtureBuilt fixtureDoc) (fixtureReference fixtureDoc)

/- The number rule, stated as fixtures: a radix point, `e` and `E` select a
float, and an integral lexeme is an int (with `-0` the int `0`). -/
#guard decide (isFloatLexeme (ByteString.literal [0x32, 0x2E, 0x35]) = true)
#guard decide (isFloatLexeme (ByteString.literal [0x31, 0x65, 0x33]) = true)
#guard decide (isFloatLexeme (ByteString.literal [0x31, 0x45, 0x33]) = true)
#guard decide (isFloatLexeme (ByteString.literal [0x31, 0x32]) = false)
#guard decide (intOfLexeme (ByteString.literal [0x31, 0x32]) = 12)
#guard decide (intOfLexeme (ByteString.literal [0x2D, 0x30]) = 0)
#guard decide (intOfLexeme (ByteString.literal [0x2D, 0x31, 0x32]) = -12)

/- A repeated member keeps its first position and last value, as
`PyDict_SetItem` does. -/
#guard PyObj.beq
  (toPy (JSON.Value.object [([0x61], .number (ByteString.literal [0x31])),
                            ([0x61], .number (ByteString.literal [0x32]))]))
  (.pdict [([0x61], .pnum (.pint 2))])

/- `2.5` is `1.25 * 2^1`: exponent field 1024 and trailing significand
`2^52 + 2^50`. -/
#guard decide
  ((decimalOf (ByteString.literal [0x32, 0x2E, 0x35])).map strtodSpec =
   some (.fin false 1024 (2 ^ 52 + 2 ^ 50)))

/-! ### The key memo's observable contract, pinned -/

/- A name already in the table reads back as the same object id, which is the
`is`-identity the C builder shares with CPython's `_json` scanner
(`Modules/_json.c`, `scanner->memo`): `d1[k] is d2[k]` across members that hit
the memo, while `==` never changes. -/
#guard decide
  ((KeyMemo.key ({ entries := [([0x6B], 7)], next := 8 } : KeyMemo) [0x6B]).1 = 7)

/- A miss allocates a fresh id and records it, so the next equal name hits. -/
#guard decide
  (((KeyMemo.key ({ entries := [], next := 0 } : KeyMemo) [0x6B]).2.lookup [0x6B]) =
   some (KeyMemo.key ({ entries := [], next := 0 } : KeyMemo) [0x6B]).1)

/-! ### The two C refinements this module does not prove

The Lean statement is closed, but the connection to the built binary has two
honest gaps, each a fixture-and-steps theorem of the kernel pattern:

1. **The producer's records.**  `leanllvm_json_tape_deliver` must emit, for the
   document, the semantic record stream `encTokens doc (parseBytes ...).tokens`:
   its packed words decode to the `.intR`/`.floatR` values, its arena span to
   the `.arenaStr` bytes `expandBody` writes, its `sourceStr` spans to the token
   spans, and its source/arena choice to `hasBackslash`.  The word layout is
   `tape_deliver.h`'s two-word number record and 30-bit spans; the `#guard`
   above pins the specification side of the fixture.
2. **The builder's code.**  `deliver_value_fast` in
   `probes/bench/python-delivery/pdjson.c` must compute `buildVal` over that
   stream, with `pd_memo_key` refining the `KeyMemo` sharing (and its full-table
   fallback refining the miss arm).

The string leaves are named separately: `SourceBodyRead` and `EscapedBodyRead`
are the consumer's reading of a source body and of the arena's decoded bytes;
they are CPython's `PyUnicode_FromStringAndSize` and the certified expander's
write at the code-point level, and the `#guard` fixture checks one instance of
each.  `FloatFinite` is the acceptance difference stated at the top.
-/

/-! ### Axiom pins -/

#print axioms build_numberRec_cons
#print axioms build_sourceStr_cons
#print axioms build_arenaStr_cons
#print axioms buildVal_encTokens
#print axioms buildElems_encTokens
#print axioms buildMembers_encTokens
#print axioms build_delivery_eq_reference
#print axioms KeyMemo.key_reuses
#print axioms KeyMemo.key_records

end LeanLLVM.Refinement
