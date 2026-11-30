/-
The paired delivery instrument: bytes to a Lean `Spec.Value`, for our native
tape and for simdjson.

## What both arms deliver

One `LeanLLVM.JSON.Value`.  Our arm parses with the delivery entry
(`parseBytesNativeTapeDelivery`) and materialises the packed records directly.
simdjson's arm runs the ondemand parser in the adapter and emits the same
packed record stream, whose spans index the input the two arms share; the same
Lean materialiser then runs over it.  The conversion on simdjson's side is the
DOM walk that emits those records; on our side the native producer has already
emitted them.  The materialiser is one function, so the difference between the
arms is the parser and that walk, not the builder.

The materialiser also owns the number grammar: it validates each lexeme from
its span with `tape_delivery.h`'s bitmap form in the same read that copies the
lexeme into the value.  Both arms pay it once, so a comparator that skips
number validation (the ondemand raw-token path does) is no longer cheaper for
that reason.  A malformed lexeme abandons the walk and the pair replays
`parseBytes` for the refusal, so the reason and position are the certified
parser's.  The delivery producer validates no lexeme; the certified producer
keeps its own check and its records.

The packed record is `LeanLLVM.JSON.ParseNative`'s: bits 0..3 kind, 4..33
start, 34..63 stop.  A string record's span covers the quoted source text and
a number record's span covers the lexeme, so the materialiser reads every
payload out of the input the caller already holds.  Nothing is copied into a
side buffer by either arm.

## What is timed

Per document and round:

  parse      our native tape entry, or simdjson's `iterate` (stage 1)
  stream     simdjson's ondemand walk that emits the record stream
  delivery   parse + materialise (our arm), or stream + materialise (theirs)
  ref-tape   `parseBytes`: the proved entry's token tape
  ref-value  `parseBytes` + `decodeTape`: the reference materialiser

`ref-*` rows are the reference stack and are reported as options, not in the
delivery ratio.  The delivery ratio is ours divided by simdjson on `delivery`;
`parse`, `stream` and the builder delta (`delivery - parse`, `delivery -
stream`) separate the parser from the conversion.

## Verification

Before any clock is read, every document's value is built by both arms and by
`parseBytes` + `decodeTape`, and the three `valueDigest`s must agree.  A
disagreement stops the run.

Arms alternate between rounds: `--order ab` runs our pair first, `--order ba`
runs simdjson's first.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.StructuralDriver
import LeanLLVM.JSON.StructuralArmB
import LeanLLVM.JSON.StructuralSummary

namespace LeanLLVM.JSON.ValuePair

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralDriver
open LeanLLVM.JSON.StructuralArmB

/-! ### Reading a packed record stream -/

/-- The word at record `i` of a buffer whose records begin at `base`. -/
@[inline] def recWord (buffer : ByteArray) (base i : Nat) : UInt64 :=
  readWord buffer (base + 8 * i)

/-- The code points of a string record, read through its span in the arena, or
`none` when `scanCharsEnd` refuses the body.  `scanCharsEnd` is the reference
decoder: it handles escapes and validates the UTF-8 as it copies the code
points.  A delivery tape can carry a body the reference refuses, because the
delivery producer leaves string validation to this read; the refusal is then
reported here and the caller replays the certified parser for its text.  On a
body either parser accepts the result is the code-point list it always was. -/
@[inline] def stringOfRecord (arena : ByteArray) (w : UInt64) :
    Option (List Nat) :=
  match scanCharsEnd arena (recStart w + 1) 0 with
  | .ok (cs, _) => some cs
  | .error _ => none

/-- The materialiser's number read: the lexeme's span copied into the value and
validated against the RFC 8259 grammar in the same read.  The check is the
bitmap grammar of `kernel/json/tape_delivery.h`, the form the certified
producer uses, so the lexeme is read once and no second pass over the source is
added.  A number record's span is non-empty, so the empty result is the invalid
marker.

This is the shared materialiser's only number work: both arms pay it where they
already read the lexeme, which is what makes the pair like-for-like on number
grammar.  The delivery producer no longer checks it; the certified producer
keeps its own check and its records. -/
@[extern "leanllvm_json_num_lexeme"]
opaque numLexemeRun (arena : @& ByteArray) (start stop : UInt64) : ByteArray

/-- The lexeme of a number record: the exact source bytes between its span's
bounds, copied once into the value, or empty when the lexeme is not a number. -/
@[inline] def numberOfRecord (arena : ByteArray) (w : UInt64) : Bytes :=
  numLexemeRun arena (recStart w).toUInt64 (recStop w).toUInt64

/-- The refused index.  A successful walk never returns record `0` as the next
index: the root starts at `0` and every value consumes at least one record, so
the index it returns is at least `1`.  The number case returns `0` for a
malformed lexeme and each container returns `0` instead of continuing; the walk
is then abandoned and the pair replays the certified parser for the refusal.
`0` is used rather than a high bit because a large `Nat` literal is a
`lean_cstr_to_nat` parse in the generated code, which would cost once per
record in the hot loop. -/
@[inline] def refused (j : Nat) : Bool := j == 0

@[inline] def markRefused (_j : Nat) : Nat := 0

/-! ### The materialiser

One structural walk over the packed records.  It is used by both arms, so a
difference in the delivered value is a difference in the stream, never in the
builder.  Container tails loop while skipping the separator records (comma,
colon); fuel is the record count and every iteration consumes at least one
record, so the recursion is structural in the fuel. -/

mutual

/-- Materialise the value that starts at record `i`.  Returns the value and the
index of the first record after it. -/
def buildValue (arena buffer : ByteArray) (base i : Nat) : Nat → Value × Nat
  | 0 => (.null, i)
  | fuel + 1 =>
      let w := recWord buffer base i
      match recKind w with
      | 0 =>
          let (es, j) := buildArray arena buffer base (i + 1) fuel []
          (.array es, j)
      | 1 => (.null, i + 1)
      | 2 =>
          let (ms, j) := buildObject arena buffer base (i + 1) fuel []
          (.object ms, j)
      | 3 => (.null, i + 1)
      | 6 => (.null, i + 1)
      | 7 => (.bool true, i + 1)
      | 8 => (.bool false, i + 1)
      | 9 =>
          let lex := numberOfRecord arena w
          if lex.size == 0 then
            (.number lex, markRefused (i + 1))
          else
            (.number lex, i + 1)
      | 10 =>
          match stringOfRecord arena w with
          | some cs => (.string cs, i + 1)
          | none => (.string [], markRefused (i + 1))
      | _ => (.null, i + 1)

/-- The elements of an array whose first record is at `i`, until its closing
bracket. -/
def buildArray (arena buffer : ByteArray) (base i : Nat) :
    Nat → List Value → List Value × Nat
  | 0, acc => (acc.reverse, i)
  | fuel + 1, acc =>
      let k := recKind (recWord buffer base i)
      if k == 1 then
        (acc.reverse, i + 1)
      else if k == 4 then
        buildArray arena buffer base (i + 1) fuel acc
      else
        let (v, j) := buildValue arena buffer base i fuel
        if refused j then (acc.reverse, j)
        else buildArray arena buffer base j fuel (v :: acc)

/-- The members of an object whose first record is at `i`, until its closing
brace.  A key is a string record, then a colon, then the value. -/
def buildObject (arena buffer : ByteArray) (base i : Nat) :
    Nat → List (List Nat × Value) → List (List Nat × Value) × Nat
  | 0, acc => (acc.reverse, i)
  | fuel + 1, acc =>
      let k := recKind (recWord buffer base i)
      if k == 3 then
        (acc.reverse, i + 1)
      else if k == 4 then
        buildObject arena buffer base (i + 1) fuel acc
      else
        match stringOfRecord arena (recWord buffer base i) with
        | none => (acc.reverse, 0)
        | some key =>
            let (v, j) := buildValue arena buffer base (i + 2) fuel
            if refused j then (acc.reverse, j)
            else buildObject arena buffer base j fuel ((key, v) :: acc)

end

/-- The value a packed record buffer denotes, or `none` when its read refuses a
number lexeme or a string body.  `base` is 16 for the native producer's object
(a two-word header) and 32 for the adapter's (a four-word header). -/
def materialise (arena buffer : ByteArray) (base count : Nat) : Option Value :=
  if count == 0 then
    some .null
  else
    let (v, j) := buildValue arena buffer base 0 count
    if refused j then none else some v

/-- Our arm's materialiser: the native entry's records over the caller's bytes. -/
def materialiseNative (t : NativeTape) : Option Value :=
  materialise t.input t.buffer 16 t.count

/-! ### The adapter's stream -/

/-- simdjson's ondemand walk, emitted as packed records whose spans index the
input.  One fresh `ByteArray` per call. -/
@[extern "leanllvm_json_simdjson_stream"]
opaque simdjsonStreamRun (input : @& ByteArray) : ByteArray

/-- The adapter's `iterate` only: stage 1, no traversal. -/
@[extern "leanllvm_json_simdjson_iterate"]
opaque simdjsonIterateRun (input : @& ByteArray) : ByteArray

/-- A decoded stream: the record buffer, the base of its first record, and the
number of records.  The arena is the caller's input, which the spans index. -/
structure Stream where
  buffer : ByteArray
  base : Nat
  count : Nat

/-- Decode the adapter's four-word header.  Status is `ParseError`'s four
outcomes; on success word 2 is the record count. -/
def decodeStream (out : ByteArray) : Except String Stream :=
  if out.size < 32 then
    .error s!"adapter returned {out.size} bytes, expected at least 32"
  else
    let w0 := readWord out 0
    let status := (w0 &&& 0xFF).toNat
    let err := ((w0 >>> 8) &&& 0xFF).toNat
    let offset := (readWord out 8).toNat
    let count := (readWord out 16).toNat
    match status with
    | 0 =>
        if out.size != 32 + 8 * count then
          .error s!"adapter stream size {out.size} != 32 + 8*{count}"
        else
          .ok { buffer := out, base := 32, count := count }
    | 1 => .error s!"invalid err={err} offset={offset}"
    | 2 => .error s!"inputTooLong offset={offset}"
    | 3 => .error s!"depthExceeded offset={offset}"
    | 4 => .error s!"outOfCapacity offset={offset}"
    | s => .error s!"unknown status {s} offset={offset}"

/-! ### The digest over the delivered value

FNV-1a 64 over a canonical encoding: a tag per constructor, the length of every
container and payload, then the payload — code points as eight-byte words,
number lexemes as bytes.  Two values agree on the digest only if they agree on
this encoding, and the encoding reads every part of the value, so a value that
was not built cannot pass. -/

def dSeed : UInt64 := 0xcbf29ce484222325
def dPrime : UInt64 := 1099511628211

@[inline] def dB (h : UInt64) (b : UInt8) : UInt64 := (h ^^^ b.toUInt64) * dPrime

@[inline] def dW (h : UInt64) (x : UInt64) : UInt64 :=
  let h := dB h (x &&& 0xFF).toUInt8
  let h := dB h ((x >>> 8) &&& 0xFF).toUInt8
  let h := dB h ((x >>> 16) &&& 0xFF).toUInt8
  let h := dB h ((x >>> 24) &&& 0xFF).toUInt8
  let h := dB h ((x >>> 32) &&& 0xFF).toUInt8
  let h := dB h ((x >>> 40) &&& 0xFF).toUInt8
  let h := dB h ((x >>> 48) &&& 0xFF).toUInt8
  dB h ((x >>> 56) &&& 0xFF).toUInt8

def dCodePoints (h : UInt64) (cs : List Nat) : UInt64 :=
  cs.foldl (fun h c => dW h (UInt64.ofNat c)) (dW h (UInt64.ofNat cs.length))

def dBytes (h : UInt64) (bs : Bytes) : UInt64 :=
  ByteArray.foldl (fun h b => dB h b) (dW h (UInt64.ofNat bs.size)) bs

mutual

/-- The digest of one value. -/
def valueDigest : Value → UInt64
  | .null => dB dSeed 0
  | .bool b => dB dSeed (if b then 2 else 1)
  | .string cs => dB (dCodePoints dSeed cs) 3
  | .number lex => dB (dBytes dSeed lex) 4
  | .array es =>
      dB (digestValues (dW dSeed (UInt64.ofNat es.length)) es) 5
  | .object ms =>
      dB (digestMembers (dW dSeed (UInt64.ofNat ms.length)) ms) 6

/-- Fold the elements' digests into `h`. -/
def digestValues (h : UInt64) : List Value → UInt64
  | [] => h
  | v :: vs => digestValues (dW h (valueDigest v)) vs

/-- Fold the members' keys and value digests into `h`. -/
def digestMembers (h : UInt64) : List (List Nat × Value) → UInt64
  | [] => h
  | m :: ms => digestMembers (dCodePoints (dW h (valueDigest m.2)) m.1) ms

end

/-! ### The corpus: the repository manifest -/

structure DocRow where
  name : String
  bytes : Nat
  sha : String
  tags : Nat
  digest : UInt64

def parseDocRow (line : String) : Option DocRow :=
  match line.splitOn "\t" with
  | name :: bytes :: sha :: tags :: digest :: _ =>
      match bytes.toNat?, tags.toNat?, hexUInt64? digest with
      | some b, some t, some d => some { name, bytes := b, sha, tags := t, digest := d }
      | _, _, _ => none
  | _ => none

def loadManifest (path : String) : IO (List DocRow) := do
  let text ← IO.FS.readFile path
  pure ((text.splitOn "\n").filterMap parseDocRow
    |>.filter (fun r => r.name != "name" && r.sha.length == 64))

def isShape (name : String) : Bool :=
  ["dense-1m.json", "escaped-1m.json", "nested-1m.json", "numeric-1m.json"].contains name

def loadDocs (corpus manifest : String) (want : Option Bool) : IO (List (DocRow × ByteArray)) := do
  let rows ← loadManifest manifest
  let rows := rows.filter (fun r => match want with
    | some shape => isShape r.name == shape
    | none => true)
  let mut out := []
  for r in rows do
    let doc ← IO.FS.readBinFile s!"{corpus}/{r.name}"
    if doc.size != r.bytes then
      throw (IO.userError s!"{r.name}: manifest bytes={r.bytes}, file bytes={doc.size}")
    out := out ++ [(r, doc)]
  pure out

def docSet (name : String) : String := if isShape name then "shape" else "heldout"

/-! ### Verification -/

/-- The reference value: `parseBytes` + `decodeTape`. -/
def referenceValue (doc : ByteArray) : Except String (Value × Nat) :=
  match parseBytes Limits.default doc with
  | .ok t =>
      match decodeTape t with
      | some v => .ok (v, t.tokens.length)
      | none => .error "decodeTape refused the reference tape"
  | .error e => .error (repr e).pretty

/-- The certified parser's refusal of the same bytes.  The materialiser's
number grammar is the reference's (`numLexB`'s, in `tape_delivery.h`'s bitmap
form) and its string read is the reference decoder, so a body or lexeme it
refuses is a document `parseBytes` refuses; the pair returns that `ParseError`
itself.  The fallback is unreachable while the two reads agree and exists so
the function is total. -/
def certifiedError (doc : ByteArray) : Except String ParseError :=
  match parseBytes Limits.default doc with
  | .error e => .ok e
  | .ok _ => .error "materialiser refused a body or lexeme the reference accepts"

def refusalText (doc : ByteArray) : String :=
  match certifiedError doc with
  | .ok e => (repr e).pretty
  | .error s => s

/-- Our arm's refusal, as a `ParseError`: the entry's own replay on a producer
refusal, or the certified parser's on a lexeme the materialiser refuses. -/
def nativeArmError (doc : ByteArray) : Except ParseError (Value × Nat) :=
  match parseBytesNativeTapeDelivery Limits.default doc with
  | .ok t =>
      match materialiseNative t with
      | some v => .ok (v, t.count)
      | none =>
          match certifiedError doc with
          | .ok e => .error e
          | .error _ => .error (.invalid (.badNumber 0))
  | .error e => .error e

/-- simdjson's arm: its stream and the shared materialiser.  A lexeme the
materialiser refuses reports the certified parser's text. -/
def simdjsonArm (doc : ByteArray) : Except String (Value × Nat) :=
  match decodeStream (simdjsonStreamRun doc) with
  | .ok st =>
      match materialise doc st.buffer st.base st.count with
      | some v => .ok (v, st.count)
      | none => .error (refusalText doc)
  | .error e => .error e

/-- Our value and the record count of the native tape: the delivery producer
over the shared materialiser, so the delivered `Value` is built by the same
function as simdjson's. -/
def nativeValue (doc : ByteArray) : Except String (Value × Nat) :=
  match nativeArmError doc with
  | .ok p => .ok p
  | .error e => .error (repr e).pretty

/-- simdjson's value and the emitted record count. -/
def simdjsonValue (doc : ByteArray) : Except String (Value × Nat) :=
  simdjsonArm doc

/-- Build all three values and require their digests to agree.  A mismatch is a
failure the caller stops the run on; the row is printed either way. -/
def verifyDoc (name : String) (doc : ByteArray) : IO (Bool × Option (Value × Nat) × Option (Value × Nat)) := do
  let ref := referenceValue doc
  let nat := nativeValue doc
  let sim := simdjsonValue doc
  let dg (r : Except String (Value × Nat)) : String :=
    match r with
    | .ok (v, _) => hexDigest (valueDigest v)
    | .error _ => "refused"
  let ok :=
    match ref, nat, sim with
    | .ok (vr, _), .ok (vn, _), .ok (vs, _) =>
        valueDigest vr == valueDigest vn && valueDigest vr == valueDigest vs
    | _, _, _ => false
  let rc := match ref with | .ok (_, n) => n | .error _ => 0
  let nc := match nat with | .ok (_, n) => n | .error _ => 0
  let sc := match sim with | .ok (_, n) => n | .error _ => 0
  IO.println s!"VALUE doc={name} ref={dg ref} native={dg nat} simdjson={dg sim} ref_tokens={rc} native_records={nc} simdjson_records={sc} result={if ok then "agree" else "MISMATCH"}"
  let natv := match nat with | .ok p => some p | .error _ => none
  let simv := match sim with | .ok p => some p | .error _ => none
  pure (ok, natv, simv)

/-- Verify every document, stopping at the first disagreement. -/
def checkAll : List (DocRow × ByteArray) → IO UInt32
  | [] => pure 0
  | (r, doc) :: rest => do
      let (ok, _, _) ← verifyDoc r.name doc
      if ok then checkAll rest else pure 1

/-! ### Timing -/

@[noinline] def timedValue (core : ByteArray → IO (Except String Value))
    (doc : ByteArray) : IO (Nat × Except String Value) := do
  let t0 ← IO.monoNanosNow
  let r ← core doc
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

@[noinline] def timedNat (core : ByteArray → IO (Except String Nat))
    (doc : ByteArray) : IO (Nat × Except String Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← core doc
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

@[noinline] def collectValue (act : ByteArray → IO (Nat × Except String Value))
    (reps : Nat) (doc : ByteArray) : IO (Array Nat × Option Value × Nat) := do
  let mut ts : Array Nat := #[]
  let mut last : Option Value := none
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let (d, r) ← act doc
    ts := ts.push d
    match r with
    | .ok v => last := some v; consumed := consumed + (valueDigest v % (1024 : UInt64)).toNat
    | .error _ => consumed := consumed + 1
  pure (ts, last, consumed)

@[noinline] def collectNat (act : ByteArray → IO (Nat × Except String Nat))
    (reps : Nat) (doc : ByteArray) : IO (Array Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let (d, r) ← act doc
    ts := ts.push d
    match r with
    | .ok v => consumed := consumed + v
    | .error _ => consumed := consumed + 1
  pure (ts, consumed)

/-! ### The cores -/

def ourParseCore (doc : ByteArray) : IO (Except String Nat) := do
  match parseBytesNativeTapeDelivery Limits.default doc with
  | .ok t => pure (.ok t.count)
  | .error e => pure (.error (repr e).pretty)

def ourValueCore (doc : ByteArray) : IO (Except String Value) := do
  match parseBytesNativeTapeDelivery Limits.default doc with
  | .ok t =>
      match materialiseNative t with
      | some v => pure (.ok v)
      | none => pure (.error (refusalText doc))
  | .error e => pure (.error (repr e).pretty)

def simdjsonIterateCore (doc : ByteArray) : IO (Except String Nat) := do
  let out := simdjsonIterateRun doc
  let w0 := readWord out 0
  let status := (w0 &&& 0xFF).toNat
  if out.size >= 32 && status == 0 then pure (.ok (readWord out 16).toNat)
  else pure (.error s!"iterate status={status}")

@[noinline] def simdjsonStream (doc : ByteArray) : Except String Stream :=
  decodeStream (simdjsonStreamRun doc)

def simdjsonEmitCore (doc : ByteArray) : IO (Except String Nat) := do
  match simdjsonStream doc with
  | .ok st => pure (.ok st.count)
  | .error e => pure (.error e)

def simdjsonValueCore (doc : ByteArray) : IO (Except String Value) := do
  match simdjsonArm doc with
  | .ok (v, _) => pure (.ok v)
  | .error e => pure (.error e)

def refTapeCore (doc : ByteArray) : IO (Except String Nat) := do
  match parseBytes Limits.default doc with
  | .ok t => pure (.ok t.tokens.length)
  | .error e => pure (.error (repr e).pretty)

def refValueCore (doc : ByteArray) : IO (Except String Value) := do
  match referenceValue doc with
  | .ok (v, _) => pure (.ok v)
  | .error e => pure (.error e)

/-- simdjson's DOM parse only, the comparator the endpoint gate measured. -/
def simdjsonParseOnlyCore (doc : ByteArray) : IO (Except String Nat) := do
  match simdjsonParseOnly doc with
  | .ok v => pure (.ok v)
  | .error e => pure (.error e)

/-! ### One document's rows -/

def timeValueRow (run : String) (k : Nat) (set : String) (name : String)
    (doc : ByteArray) (arm : String) (core : ByteArray → IO (Except String Value))
    (reps : Nat) : IO (Option Nat) := do
  let _ ← core doc
  let (ts, last, consumed) ← collectValue (timedValue core) reps doc
  let st := statOf ts
  let dg := match last with
    | some v => hexDigest (valueDigest v)
    | none => "none"
  IO.println s!"ROW run={run} round={k} doc={name} set={set} arm={arm} mode=delivery bytes={doc.size} consumed={consumed} digest={dg} {renderStat "" st false 1}"
  pure (some st.median)

def timeNatRow (run : String) (k : Nat) (set : String) (name : String)
    (doc : ByteArray) (arm : String) (mode : String)
    (core : ByteArray → IO (Except String Nat)) (reps : Nat) : IO Unit := do
  let _ ← core doc
  let (ts, consumed) ← collectNat (timedNat core) reps doc
  let st := statOf ts
  IO.println s!"ROW run={run} round={k} doc={name} set={set} arm={arm} mode={mode} bytes={doc.size} consumed={consumed} {renderStat "" st false 1}"

/-- Time one accepted document.  `order` picks which of the two delivery arms
runs first; the decomposition rows follow in the same order. -/
def benchDoc (run : String) (k reps refReps : Nat) (order : Bool)
    (name : String) (doc : ByteArray) : IO Unit := do
  let set := docSet name
  -- verification before every timed document
  let (ok, _, _) ← verifyDoc name doc
  if !ok then
    IO.eprintln s!"value-pair: digest mismatch on {name}; stopping"
    throw (IO.userError "digest mismatch")
  if order then
    timeNatRow run k set name doc "A-native" "parse" ourParseCore reps
    let _ ← timeValueRow run k set name doc "A-native" ourValueCore reps
    timeNatRow run k set name doc "B-simdjson" "iterate" simdjsonIterateCore reps
    timeNatRow run k set name doc "B-simdjson" "stream" simdjsonEmitCore reps
    let _ ← timeValueRow run k set name doc "B-simdjson" simdjsonValueCore reps
    timeNatRow run k set name doc "B-simdjson-dom" "parse" simdjsonParseOnlyCore reps
  else
    timeNatRow run k set name doc "B-simdjson-dom" "parse" simdjsonParseOnlyCore reps
    let _ ← timeValueRow run k set name doc "B-simdjson" simdjsonValueCore reps
    timeNatRow run k set name doc "B-simdjson" "stream" simdjsonEmitCore reps
    timeNatRow run k set name doc "B-simdjson" "iterate" simdjsonIterateCore reps
    let _ ← timeValueRow run k set name doc "A-native" ourValueCore reps
    timeNatRow run k set name doc "A-native" "parse" ourParseCore reps
  if k == 1 then
    timeNatRow run k set name doc "R-reference" "ref-tape" refTapeCore refReps
    let _ ← timeValueRow run k set name doc "R-reference" refValueCore refReps

/-! ### The delivery differential

`parseBytes` and the delivery entry must agree on acceptance, and on a refusal
they must agree on the whole `ParseError` (constructor, position, payload).
On acceptance the delivered value must carry the reference's digest.  One line
per document; a disagreement is a `DIVERGE` row and a nonzero exit. -/

def diffOne (strictSim : Bool) (name : String) (doc : ByteArray) : IO Bool := do
  let refr : Except ParseError Nat :=
    match parseBytes Limits.default doc with
    | .ok t => .ok t.tokens.length
    | .error e => .error e
  let natr := nativeArmError doc
  let simr := simdjsonArm doc
  let refv : Except String (Option (Value × Nat)) :=
    match refr with
    | .ok _ =>
        match referenceValue doc with
        | .ok p => .ok (some p)
        | .error e => .error e
    | .error _ => .ok none
  let same :=
    match refr, natr with
    | .ok _, .ok (vn, _) =>
        match referenceValue doc with
        | .ok (vr, _) => valueDigest vr == valueDigest vn
        | .error _ => false
    | .error e, .error e' => decide (e = e')
    | _, _ => false
  -- The simdjson arm must accept exactly what the reference accepts.  On a
  -- refusal its own parser or the shared materialiser reports it; the
  -- materialiser reports the certified parser's text by construction.  Only
  -- the malformed-lexeme set requires this of the comparator; on the general
  -- corpus its acceptance is printed but the verdict is the delivery entry's.
  let simOk :=
    match refv, simr with
    | .ok none, .error _ => true
    | .ok (some (vr, _)), .ok (vs, _) => valueDigest vr == valueDigest vs
    | .ok none, .ok _ => false
    | .ok (some _), .error _ => false
    | .error _, _ => false
  let rv := match refr with | .ok _ => "accept" | .error e => (repr e).pretty
  let nv := match natr with | .ok _ => "accept" | .error e => (repr e).pretty
  let sv := match simr with | .ok _ => "accept" | .error e => e
  let result := if same && (simOk || !strictSim) then "agree" else "DIVERGE"
  IO.println s!"DIFF doc={name} ref={rv} native={nv} simdjson={sv} result={result}"
  pure (same && (simOk || !strictSim))

def diffAll (strictSim : Bool) : List String → IO UInt32
  | [] => pure 0
  | name :: rest => do
      let doc ← IO.FS.readBinFile name
      let ok ← diffOne strictSim name doc
      let bad ← diffAll strictSim rest
      pure (if ok then bad else bad + 1)

def loadFileList (path : String) : IO (List String) := do
  let text ← IO.FS.readFile path
  pure ((text.splitOn "\n").filter (fun s => !s.isEmpty))

/-! ### Command line -/

structure Opts where
  mode : String := "check"
  corpus : String := ""
  manifest : String := ""
  files : String := ""
  set : Option Bool := none
  run : String := "value-pair"
  round : Nat := 1
  reps : Nat := 21
  refReps : Nat := 3
  order : Bool := true

def parseArgs : List String → Opts
  | [] => {}
  | "--mode" :: v :: rest => { parseArgs rest with mode := v }
  | "--corpus" :: v :: rest => { parseArgs rest with corpus := v }
  | "--manifest" :: v :: rest => { parseArgs rest with manifest := v }
  | "--files" :: v :: rest => { parseArgs rest with files := v }
  | "--set" :: v :: rest =>
      { parseArgs rest with set := some (v == "shape") }
  | "--run" :: v :: rest => { parseArgs rest with run := v }
  | "--round" :: v :: rest => { parseArgs rest with round := v.toNat?.getD 1 }
  | "--reps" :: v :: rest => { parseArgs rest with reps := v.toNat?.getD 21 }
  | "--ref-reps" :: v :: rest => { parseArgs rest with refReps := v.toNat?.getD 3 }
  | "--order" :: v :: rest => { parseArgs rest with order := v != "ba" }
  | _ :: rest => parseArgs rest

def runMain (args : List String) : IO UInt32 := do
  let o := parseArgs args
  if o.mode == "diff" || o.mode == "numbers" then
    if o.files.isEmpty then
      IO.eprintln "usage: value-pair --mode diff|numbers --files LIST (one path per line)"
      return 2
    let strictSim := o.mode == "numbers"
    let names ← loadFileList o.files
    let bad ← diffAll strictSim names
    IO.println s!"DIFFSUM mode={o.mode} docs={names.length} result={if bad == 0 then "agree" else "mismatch"} divergences={bad}"
    return (if bad == 0 then 0 else 1)
  if o.corpus.isEmpty || o.manifest.isEmpty then
    IO.eprintln "usage: value-pair --mode check|bench --corpus DIR --manifest TSV [--set heldout|shape] [--run LABEL] [--round N] [--order ab|ba]"
    return 2
  let docs ← loadDocs o.corpus o.manifest o.set
  if docs.isEmpty then
    IO.eprintln "value-pair: no documents selected"
    return 2
  match o.mode with
  | "check" =>
      let bad ← checkAll docs
      IO.println s!"CHECKSUM mode=check docs={docs.length} result={if bad == 0 then "agree" else "mismatch"}"
      pure bad
  | "bench" =>
      for (r, doc) in docs do
        benchDoc o.run o.round o.reps o.refReps o.order r.name doc
      pure 0
  | _ =>
      IO.eprintln s!"value-pair: unknown mode {o.mode}"
      pure 2

end LeanLLVM.JSON.ValuePair

def main (args : List String) : IO UInt32 :=
  LeanLLVM.JSON.ValuePair.runMain args
