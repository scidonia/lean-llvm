/-
The C producer against the reference parser, on a pinned fixture.

`kernel/json/tape_flat.c` is the whole-document producer behind the ABI's
`parseBytesNativeTape`: one staging pass over the document, then
`kernel/json/tape_flat_walk.c`'s grammar over the staged entry stream.  This
module writes that producer down as an executable model — staging included, not
assumed — and states the refinement to `parseBytes` and `decodeTape` on a
fixture pinned from the producer itself.

# What is modelled

* **Staging.**  `stage1Word` (`JsonEntSpec.lean`) is the entry word of a
  sixty-four-byte block: the unescaped quotes, the delimiters outside strings
  and the scalar run starts of `JsonScanSpec`'s masks, clamped to the document's
  end.  `entryPositions` reads the stream the emitter writes: the set lanes of
  each block's word, in block order.  The escape list is `escapePositions` on
  the zero-padded window, which is what the producer's block loop reads — the
  padding's zero bytes are control bytes, and inside an unterminated string they
  are positions too.
* **The gate order.**  `inputTooLong`, then the byte-order mark, then the
  whole-document UTF-8 unit, exactly as the C checks them before the walk.
* **Record emission.**  The walk's grammar, translated label by label from
  `tape_flat_walk.c`: the entry stream read with the document's length as its
  sentinel, the separator records written where the grammar consumes them, the
  number grammar, the keyword comparison, and the body validation through
  `escapeDecode` (`JsonEscapeSpec.lean`) followed by the decoded-body scan of
  `tape_bodyscan.h`.  Every refusal carries the producer's own word: status,
  reason, offset, `found` and `lit`.

# What is proved, and what is pinned

`parseBytes` does not reduce in the kernel — `tests/counterexamples/parser-half-outcome.lean`
records the fact — so no proof below evaluates the reference parser.  The
reference side of every row is therefore a `#guard`: the compiled evaluator runs
`parseBytes` when this module elaborates, and the producer side is proved from
the model.  The split is deliberate: a `#guard`-pinned fixture, and a theorem
over the producer's side; what ties it to the reference tokens is the guard's
observation, not the theorem.

The pins are produced by `probes/bench/native-tape/capture.sh`, which compiles
`tape_flat.c` with `FLAT_DUMP_IR` and reads the staged stream and the record
words out of the producer itself.  The fixture's bytes are
`probes/bench/native-tape/fixture.json` (sha256
`7ecb63ed9db90c45c771d196a088954f24b7b30640d6c8f5d812e60c1dd1f6ff`).

# The delivery entry

`leanllvm_json_tape_flat_delivery` shares the staging block loop and the record
shape, skips the escape list (the materialiser validates a body in the decode
that copies its code points), and withholds the number-lexeme check — the
documented reason its acceptance on its own is wider than the reference
(`ParseNative.lean`).  `capture.sh` prints its staged entry positions beside the
certified entry's; the refinement below is stated for the entry whose refusals
are the producer's own, the certified one.

# The gaps, stated

* **The fixture, not the universe.**  The statement is a theorem over a
  pinned fixture and a model, and that is what is proved: `fixture_staging`,
  `fixture_producer`, `fixture_steps` and `fixture_refinement` are about the
  pinned document, and `refusal_pins` and `refusal_rows` about the sixteen
  minimized ones.  No statement here quantifies over all documents.
* **The reference side is a `#guard`.**  `parseBytes` does not reduce in the
  kernel, so every reference observation is the compiled evaluator's, run when
  this module elaborates; the theorems' premises name those observations and
  the producer side is proved.
* **The fast path only.**  The model is the entry's `cap >= n` and
  `max_tokens >= n` branch.  The delegate branch, taken when those bounds are
  not met, is the committed producer's and is not modelled.
* **The body scan is a transcription.**  `bodyScanGo` follows
  `tape_bodyscan.h`; the `0xEE`-as-four-byte advance it once carried was
  refuted in `JsonTapeBodyScan` and is corrected here with the kernel.  None of
  the pinned bodies reaches that lead.
* **`od_gap_recover` is not modelled.**  On a failing scalar with internal
  whitespace (e.g. `1 x`) the committed walk re-scans to the second token and
  reports that offset; the model refuses at the grammar's own index.  None of
  the pinned documents reaches that branch, and the entry's observation is the
  reference's either way, since a refusal is replayed.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Refinement.JsonEntSpec
import LeanLLVM.JSON.Refinement.JsonEscapeSpec

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The producer's words -/

/-- A refusal word: the ABI's `status | reason << 8 | found << 16 | lit << 24`
with its offset and record count. -/
structure PRefusal where
  status : Nat
  reason : Nat
  offset : Nat
  found : Nat := 0
  lit : Nat := 0
  count : Nat := 0
deriving DecidableEq, Repr

/-- The producer's outcome: the packed records, or a refusal word. -/
inductive POut where
  | ok (records : List UInt64)
  | refused (r : PRefusal)
deriving DecidableEq, Repr

/-- One record, `TapePacked.enc tag start stop` as one word, spelled the way
`tape_flat_walk.c`'s `TW_REC` spells it. -/
def recWord (tag start stop : Nat) : UInt64 :=
  UInt64.ofNat tag ||| (UInt64.ofNat start <<< 4) ||| (UInt64.ofNat stop <<< 34)

/-- The ABI's status words. -/
def statusOk : Nat := 0
def statusInvalid : Nat := 1
def statusInputTooLong : Nat := 2
def statusDepthExceeded : Nat := 3
def statusOutOfCapacity : Nat := 4

/-- The producer's reason words, `tape_native.h`'s order. -/
def rUnexpectedEnd : Nat := 1
def rUnexpectedByte : Nat := 2
def rBadLiteral : Nat := 3
def rBadNumber : Nat := 4
def rUnterminatedString : Nat := 5
def rBadEscape : Nat := 6
def rBadUtf8 : Nat := 7
def rUnpairedSurrogate : Nat := 8
def rNoncharacter : Nat := 9
def rControlCharacter : Nat := 10
def rExpectedColon : Nat := 11
def rExpectedComma : Nat := 12
def rExpectedCloseBracket : Nat := 13
def rExpectedCloseBrace : Nat := 14
def rTrailingData : Nat := 15
def rByteOrderMark : Nat := 16

/-! ### RFC 3629 validation

The staging gate validates the whole document, including bytes outside a string.
`utf8Ok` is RFC 3629's well-formed byte sequence: no overlong form, no surrogate,
nothing above U+10FFFF, and a truncated sequence is not a sequence. -/

/-- A trailing byte `10xxxxxx`. -/
def isTrailB (b : UInt8) : Bool := decide (0x80 ≤ b) && decide (b ≤ 0xBF)

/-- The code point of a three-byte sequence's bytes. -/
def producerCp3 (b0 b1 b2 : UInt8) : Nat :=
  ((b0.toNat &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)

/-- The code point of a four-byte sequence's bytes. -/
def producerCp4 (b0 b1 b2 b3 : UInt8) : Nat :=
  ((b0.toNat &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
    ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)

/-- **The document is valid UTF-8.** -/
def utf8Ok : List UInt8 → Bool
  | [] => true
  | b0 :: r =>
      if b0 < 0x80 then utf8Ok r
      else if decide (0xC2 ≤ b0) && decide (b0 ≤ 0xDF) then
        match r with
        | b1 :: r' => isTrailB b1 && utf8Ok r'
        | [] => false
      else if decide (0xE0 ≤ b0) && decide (b0 ≤ 0xEF) then
        match r with
        | b1 :: b2 :: r' =>
            isTrailB b1 && isTrailB b2 && decide (0x800 ≤ producerCp3 b0 b1 b2) &&
              decide (¬(0xD800 ≤ producerCp3 b0 b1 b2 ∧ producerCp3 b0 b1 b2 ≤ 0xDFFF)) &&
              utf8Ok r'
        | _ => false
      else if decide (0xF0 ≤ b0) && decide (b0 ≤ 0xF4) then
        match r with
        | b1 :: b2 :: b3 :: r' =>
            isTrailB b1 && isTrailB b2 && isTrailB b3 &&
              decide (0x10000 ≤ producerCp4 b0 b1 b2 b3) &&
              decide (producerCp4 b0 b1 b2 b3 ≤ 0x10FFFF) && utf8Ok r'
        | _ => false
      else false

/-! ### Staging

`tape_flat.c`'s block loop, in `JsonEntSpec`'s vocabulary.  The window is the
document padded to a whole number of blocks; the entry word of the last block is
clamped at the document's last byte, and the entry stream is every block's set
lanes from its own base.  The walk reads the stream with the document's length
as its end: the producer writes `n` into the slots past the last entry. -/

/-- The producer's entry stream: the set lanes of each block's entry word, in
block order. -/
def entryPositions (bs : List UInt8) : List Nat :=
  ((List.range (blocksOf bs.length)).map
    (fun i => positionsOf (stage1Word bs i) (64 * i))).flatten

/-- The block's unescaped-quote mask, at the carry the document's prefix leaves. -/
def quoteWord (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specQuote64 (blockLo (padded bs) i) (blockHi (padded bs) i)
    (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))

/-- The producer's prefilter: the document held a string (a quote lane anywhere)
and a `0xB7` or `0xBF` byte, so a source body may hold a noncharacter. -/
def anyHi (bs : List UInt8) : Bool :=
  ((List.range (blocksOf bs.length)).any (fun i => decide (quoteWord bs i ≠ 0))) &&
    bs.any (fun b => b = 0xB7 || b = 0xBF)

/-- The staged escape list: the escape positions of the padded window. -/
def stagedEscapes (bs : List UInt8) : List Nat := escapePositions (padded bs)

/-- The staging outcome the walk consumes. -/
structure Staged where
  ep : List Nat
  xp : List Nat
  hi : Bool
deriving DecidableEq, Repr

/-- **Staging, and the gate order before it.**  The three document checks are
the producer's, in its order; a document that passes them is staged. -/
def stage (l : Limits) (bs : List UInt8) : Except PRefusal Staged :=
  if bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1 then
    .error { status := statusInputTooLong, reason := 0, offset := bs.length }
  else if bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
      bs[2]? = some 0xBF then
    .error { status := statusInvalid, reason := rByteOrderMark, offset := 0 }
  else if !utf8Ok bs then
    .error { status := statusInvalid, reason := rBadUtf8, offset := bs.length }
  else
    .ok { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs }

/-! ### The grammar's helpers -/

/-- The four JSON whitespace bytes. -/
def isWsB (b : UInt8) : Bool :=
  b = 0x20 || b = 0x09 || b = 0x0A || b = 0x0D

/-- The byte at an index, `0` past the end: the producer reads the zero padding
there. -/
def atB (bs : List UInt8) (i : Nat) : UInt8 := bs.getD i 0

/-- The entry stream's value at an index, the document's length past the end. -/
def epAt (ep : List Nat) (n k : Nat) : Nat := ep.getD k n

/-- `i` advanced past the ASCII digits at `i`. -/
def skipDigits (p : List UInt8) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i =>
      if h : i < p.length then
        (if IsDigitB p[i] then skipDigits p f (i + 1) else i)
      else i

/-- The exponent part and the end test, from a fraction boundary. -/
def numExp (p : List UInt8) (i : Nat) : Option Nat :=
  let n := p.length
  if decide (i < n) && (decide (p.getD i 0 = 0x65) || decide (p.getD i 0 = 0x45)) then
    let i := i + 1
    let i := if decide (i < n) &&
        (decide (p.getD i 0 = 0x2B) || decide (p.getD i 0 = 0x2D)) then i + 1 else i
    if decide (i < n) && IsDigitB (p.getD i 0) then
      let i := skipDigits p (n + 1) i
      if i = n then none else some i
    else some i
  else if i = n then none else some i

/-- The number grammar's tail from `i`: the fraction, then the exponent and the
end test.  `some e` is a refusal at `e`, `none` a well-formed lexeme. -/
def numTail (p : List UInt8) (i : Nat) : Option Nat :=
  let n := p.length
  if decide (i < n) && decide (p.getD i 0 = 0x2E) then
    let i := i + 1
    if decide (i < n) && IsDigitB (p.getD i 0) then
      numExp p (skipDigits p (n + 1) i)
    else some i
  else numExp p i

/-- **The number grammar.**  `none` is a well-formed lexeme; `some e` is a
refusal at `e`, which is `num_grammar`'s `*err`. -/
def numGrammar (p : List UInt8) : Option Nat :=
  let n := p.length
  let i0 := if decide (0 < n) && decide (p.getD 0 0 = 0x2D) then 1 else 0
  if decide (i0 ≥ n) then some i0
  else
    let b0 := p.getD i0 0
    if b0 = 0x30 then numTail p (i0 + 1)
    else if IsDigitB b0 then numTail p (skipDigits p (n + 1) (i0 + 1))
    else some i0

/-- The keyword comparison: `none` when `p` is exactly `lit`, `some e` at the
first difference or at the length mismatch, which is `ne_lit`'s `*ei`. -/
def neLitErr : List UInt8 → List UInt8 → Nat → Option Nat
  | [], q, i => if q.isEmpty then none else some i
  | _ :: _, [], i => some i
  | l :: ls, b :: qs, i => if b = l then neLitErr ls qs (i + 1) else some i

/-- A non-whitespace scan from `i`, no further than `ip`. -/
def scanNonWs (bs : List UInt8) (i ip : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => if i < ip && !isWsB (atB bs i) then scanNonWs bs (i + 1) ip f else i

/-- The scalar's end: the next entry if it directly follows, else the first
whitespace before it. -/
def scalarEnd (bs : List UInt8) (p ip : Nat) : Nat :=
  if ip > p && !isWsB (atB bs (ip - 1)) then ip
  else scanNonWs bs p ip (ip - p + 1)

/-- A whitespace scan from `q`, no further than `ip`. -/
def skipWsFrom (bs : List UInt8) (q ip : Nat) : Nat → Nat
  | 0 => q
  | f + 1 => if q < ip && isWsB (atB bs q) then skipWsFrom bs (q + 1) ip f else q

/-- `i` advanced past whitespace, no further than `ip`. -/
def skipWsTo (bs : List UInt8) (i ip : Nat) : Nat := skipWsFrom bs i ip (ip - i + 1)

/-- The keyword a first byte starts: its bytes, its length, and its class
(0 null, 1 true, 2 false). -/
def keywordOf (b : UInt8) : Option (List UInt8 × Nat × Nat) :=
  if b = 0x74 then some ([0x74, 0x72, 0x75, 0x65], 4, 1)
  else if b = 0x66 then some ([0x66, 0x61, 0x6C, 0x73, 0x65], 5, 2)
  else if b = 0x6E then some ([0x6E, 0x75, 0x6C, 0x6C], 4, 0)
  else none

/-- Scan back over ASCII letters, `tape_literal_of`'s word walk. -/
def backLetters (bs : List UInt8) : Nat → Nat → Nat
  | i, 0 => i
  | i, f + 1 =>
      if i > 0 then
        let c := atB bs (i - 1)
        if (0x61 ≤ c && c ≤ 0x7A) || (0x41 ≤ c && c ≤ 0x5A) then backLetters bs (i - 1) f else i
      else i

/-- The literal a `badLiteral` refusal was checking, `tape_literal_of`'s rule:
0 null, 1 true, 2 false. -/
def literalOf (bs : List UInt8) (off : Nat) : Nat :=
  if bs.length = 0 then 0
  else
    let i0 := if off ≥ bs.length then bs.length - 1 else off
    let i := backLetters bs i0 (bs.length + 1)
    if atB bs i = 0x6E then 0 else if atB bs i = 0x74 then 1 else if atB bs i = 0x66 then 2 else 0

/-! ### The body scan

`tw_body_scan`'s one pass: a surrogate's byte index and a noncharacter's, when
either was found.  A surrogate ends the scan. -/

/-- The decoded-body scan's answer. -/
structure ProducerBodyScan where
  sur : Option Nat := none
  nc : Option Nat := none
deriving DecidableEq, Repr

/-- The next byte at or above `0xED`, the body scan's candidate filter. -/
def findCand (p : List UInt8) (i : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => if i < p.length && atB p i < 0xED then findCand p (i + 1) f else i

/-- `tw_body_scan` from `i`, with fuel for the index walk. -/
def bodyScanGo (p : List UInt8) : Nat → Nat → ProducerBodyScan → ProducerBodyScan
  | 0, _, acc => acc
  | f + 1, i, acc =>
      let n := p.length
      let j := findCand p i n
      if j < n then
        let c := atB p j
        if c = 0xED then
          if decide (j + 1 < n) && decide (0xA0 ≤ atB p (j + 1)) &&
              decide (atB p (j + 1) ≤ 0xBF) then
            { acc with sur := some j }
          else bodyScanGo p f (j + 3) acc
        else if c < 0xF0 then
          let acc :=
            if decide (j + 2 < n) then
              let cp := producerCp3 c (atB p (j + 1)) (atB p (j + 2))
              if (cp ≥ 0xFDD0 && cp ≤ 0xFDEF) || (cp &&& 0xFFFE) = 0xFFFE then
                if acc.nc.isSome then acc else { acc with nc := some j }
              else acc
            else acc
          bodyScanGo p f (j + 3) acc
        else if c < 0xF5 then
          let acc :=
            if decide (j + 3 < n) then
              let cp := producerCp4 c (atB p (j + 1)) (atB p (j + 2)) (atB p (j + 3))
              if 0xD800 ≤ cp && cp ≤ 0xDFFF then
                { acc with sur := some j }
              else if (cp ≥ 0xFDD0 && cp ≤ 0xFDEF) || (cp &&& 0xFFFE) = 0xFFFE then
                if acc.nc.isSome then acc else { acc with nc := some j }
              else acc
            else acc
          bodyScanGo p f (j + 4) acc
        else
          bodyScanGo p f (j + 1) acc
      else acc

/-- The scan of a whole body. -/
def bodyScan (p : List UInt8) : ProducerBodyScan := bodyScanGo p (p.length + 4) 0 {}

/-- A hexadecimal digit's value, `0` for a non-digit (the expander has already
validated the four it reads). -/
def hexv (c : UInt8) : Nat :=
  if 0x30 ≤ c && c ≤ 0x39 then c.toNat - 0x30
  else if 0x61 ≤ c && c ≤ 0x66 then c.toNat - 0x61 + 10
  else if 0x41 ≤ c && c ≤ 0x46 then c.toNat - 0x41 + 10
  else 0

/-- The four hex digits at `j`, big-endian. -/
def hex4At (body : List UInt8) (j : Nat) : Nat :=
  (hexv (atB body j) <<< 12) ||| (hexv (atB body (j + 1)) <<< 8) |||
    (hexv (atB body (j + 2)) <<< 4) ||| hexv (atB body (j + 3))

/-- The source byte that produced decoded byte `d`, `tw_source_offset`'s second
pass over the body.  A refusal is its only caller. -/
def sourceOffsetGo (body : List UInt8) (d : Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | s, dec, f + 1 =>
      if s < body.length then
        if atB body s ≠ 0x5C then
          if dec = d then s else sourceOffsetGo body d (s + 1) (dec + 1) f
        else if decide (s + 5 < body.length) && decide (atB body (s + 1) = 0x75) then
          let cpv := hex4At body (s + 2)
          let width :=
            if cpv ≥ 0xD800 && cpv ≤ 0xDBFF && s + 11 < body.length &&
                atB body (s + 6) = 0x5C && atB body (s + 7) = 0x75 then 4
            else if cpv < 0x80 then 1 else if cpv < 0x800 then 2 else 3
          if dec ≤ d && d < dec + width then s
          else sourceOffsetGo body d (s + (if width = 4 then 12 else 6)) (dec + width) f
        else if dec = d then s else sourceOffsetGo body d (s + 2) (dec + 1) f
      else 0

def sourceOffset (body : List UInt8) (d : Nat) : Nat :=
  sourceOffsetGo body d 0 0 (2 * body.length + 4)

/-! ### The walk -/

/-- The walk's state: the entry cursor, the depth and its frame stack, the
current start, and the records in reverse. -/
structure WSt where
  k : Nat := 0
  sp : Nat := 0
  frame : Nat := 0
  stk : List Nat := []
  p : Nat := 0
  out : List UInt64 := []
deriving Repr

/-- The walk's labels, `tape_flat_walk.c`'s. -/
inductive Phase where
  | value | objFirst | objKey | keyBody | stringValue | expectColon
  | arrFirst | afterValue | closeObj | closeArr | accept
deriving DecidableEq, Repr

/-- One step's answer. -/
inductive WRes where
  | cont (ph : Phase) (s : WSt)
  | halt (o : POut)

/-- A refusal word, with `found` and `lit` filled from the rule the C uses. -/
def refAt (bs : List UInt8) (reason offset : Nat) : POut :=
  .refused
    { status := statusInvalid, reason := reason, offset := offset,
      found := if reason = rUnexpectedByte then (atB bs offset).toNat else 0,
      lit := if reason = rBadLiteral then literalOf bs offset else 0 }

/-- The escape positions of a body, relative to its first byte. -/
def bodyEscapes (xp : List Nat) (quote close : Nat) : List Nat :=
  (xp.filter (fun q => decide (quote + 1 ≤ q) && decide (q < close))).map
    (fun q => q - (quote + 1))

/-- One key's or string's body: validate it the way the certified walk does.
A body with no escape-list entry is delivered as its source bytes (with the
source noncharacter policy only on the guarded walk); an escaped body is decoded
by the certified expander and the decoded bytes are scanned for the surrogate
and noncharacter policies. -/
def walkBody (bs : List UInt8) (xp : List Nat) (hi : Bool) (quote close : Nat) :
    Except PRefusal Unit :=
  let pos0 := quote + 1
  let len := close - pos0
  let body := (bs.drop pos0).take len
  let ps := bodyEscapes xp quote close
  if ps.isEmpty then
    if hi then
      match (bodyScan body).nc with
      | some ncat =>
          .error { status := statusInvalid, reason := rNoncharacter, offset := pos0 + ncat }
      | none => .ok ()
    else .ok ()
  else
    match escapeDecode body ps with
    | .refused q _ =>
        let off := pos0 + q
        .error
          { status := statusInvalid,
            reason := if atB bs off < 0x20 then rControlCharacter else rBadEscape,
            offset := off }
    | .decoded bytes _ =>
        let sc := bodyScan bytes
        match sc.sur with
        | some sur =>
            .error { status := statusInvalid, reason := rUnpairedSurrogate, offset := pos0 + sur }
        | none =>
            match sc.nc with
            | some nc =>
                .error { status := statusInvalid, reason := rNoncharacter,
                         offset := pos0 + sourceOffset body nc }
            | none => .ok ()

/-- The walk's depth bound: `MAXD` is 520 and the call's limit is clamped to
it. -/
def depthLimit (l : Limits) : Nat := min l.maxDepth 520

/-- The scalar label: `step` dispatches to it so the number and keyword bodies
live in one place.  The state is destructured once, so a kernel reduction of the
walk forces each step's state a single time rather than once per field. -/
def scalarStep (bs : List UInt8) (ep : List Nat) (n : Nat) : WSt → WRes
  | ⟨k, sp, frame, stk, p, out⟩ =>
      let ip := epAt ep n k
      let ee := scalarEnd bs p ip
      let body := (bs.drop p).take (ee - p)
      let c0 := atB bs p
      if c0 = 0x2D || IsDigitB c0 then
        match numGrammar body with
        | some ei => .halt (refAt bs rBadNumber (p + ei))
        | none =>
            let st : WSt := ⟨k, sp, frame, stk, p, recWord 9 p ee :: out⟩
            if ee < ip then
              let q := skipWsTo bs ee ip
              if q < ip then .halt (refAt bs rUnexpectedByte q) else .cont .afterValue st
            else .cont .afterValue st
      else
        match keywordOf c0 with
        | none => .halt (refAt bs rUnexpectedByte p)
        | some (lit, ln, cls) =>
            match neLitErr body lit 0 with
            | some ei => .halt (refAt bs rBadLiteral (p + ei))
            | none =>
                let tag := if cls = 1 then 7 else if cls = 2 then 8 else 6
                let st : WSt := ⟨k, sp, frame, stk, p, recWord tag p (p + ln) :: out⟩
                if ee < ip then
                  let q := skipWsTo bs ee ip
                  if q < ip then .halt (refAt bs rUnexpectedByte q)
                  else .cont .afterValue st
                else .cont .afterValue st

/-- One step of the grammar. -/
def step (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    Phase → WSt → WRes
  | .value, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      let c := atB bs p
      if c = 0x7B then
        if sp ≥ depthLimit l then
          .halt (.refused { status := statusDepthExceeded, reason := 0, offset := p })
        else
          .cont .objFirst
            ⟨k + 1, sp + 1, 0, (if sp = 0 then stk else frame :: stk), p,
             recWord 2 p (p + 1) :: out⟩
      else if c = 0x5B then
        if sp ≥ depthLimit l then
          .halt (.refused { status := statusDepthExceeded, reason := 0, offset := p })
        else
          .cont .arrFirst
            ⟨k + 1, sp + 1, 1, (if sp = 0 then stk else frame :: stk), p,
             recWord 0 p (p + 1) :: out⟩
      else if c = 0x22 then .cont .stringValue ⟨k + 1, sp, frame, stk, p, out⟩
      else scalarStep bs ep n ⟨k + 1, sp, frame, stk, p, out⟩
  | .objFirst, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p = 0x7D then
        .cont .closeObj ⟨k + 1, sp, frame, stk, p, recWord 3 p (p + 1) :: out⟩
      else if atB bs p ≠ 0x22 then .halt (refAt bs rUnexpectedByte p)
      else .cont .keyBody ⟨k + 1, sp, frame, stk, p, out⟩
  | .objKey, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p ≠ 0x22 then .halt (refAt bs rUnexpectedByte p)
      else .cont .keyBody ⟨k + 1, sp, frame, stk, p, out⟩
  | .keyBody, ⟨k, sp, frame, stk, p, out⟩ =>
      let close := epAt ep n k
      if close ≥ n then
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p })
      else
        match walkBody bs xp hi p close with
        | .error r => .halt (.refused r)
        | .ok () =>
            .cont .expectColon ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩
  | .stringValue, ⟨k, sp, frame, stk, p, out⟩ =>
      let close := epAt ep n k
      if close ≥ n then
        .halt (.refused { status := statusInvalid, reason := rUnexpectedEnd, offset := p })
      else
        match walkBody bs xp hi p close with
        | .error r => .halt (.refused r)
        | .ok () =>
            .cont .afterValue ⟨k + 1, sp, frame, stk, p, recWord 10 p (close + 1) :: out⟩
  | .expectColon, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p ≠ 0x3A then .halt (refAt bs rExpectedColon p)
      else .cont .value ⟨k + 1, sp, frame, stk, p, recWord 5 p (p + 1) :: out⟩
  | .arrFirst, ⟨k, sp, frame, stk, _, out⟩ =>
      let p := epAt ep n k
      if atB bs p = 0x5D then
        .cont .closeArr ⟨k + 1, sp, frame, stk, p, recWord 1 p (p + 1) :: out⟩
      else .cont .value ⟨k, sp, frame, stk, p, out⟩
  | .afterValue, ⟨k, sp, frame, stk, _, out⟩ =>
      if sp = 0 then
        let next := epAt ep n k
        if next < n then .halt (refAt bs rTrailingData next)
        else .halt (.ok out.reverse)
      else
        let p := epAt ep n k
        if frame = 0 then
          if atB bs p = 0x7D then
            .cont .closeObj ⟨k + 1, sp, frame, stk, p, recWord 3 p (p + 1) :: out⟩
          else if atB bs p ≠ 0x2C then .halt (refAt bs rExpectedComma p)
          else .cont .objKey ⟨k + 1, sp, frame, stk, p, recWord 4 p (p + 1) :: out⟩
        else
          if atB bs p = 0x5D then
            .cont .closeArr ⟨k + 1, sp, frame, stk, p, recWord 1 p (p + 1) :: out⟩
          else if atB bs p ≠ 0x2C then .halt (refAt bs rExpectedComma p)
          else .cont .value ⟨k + 1, sp, frame, stk, p, recWord 4 p (p + 1) :: out⟩
  | .closeObj, ⟨k, sp, frame, stk, p, out⟩ =>
      if sp = 0 then .cont .afterValue ⟨k, 0, frame, stk, p, out⟩
      else .cont .afterValue ⟨k, sp - 1, stk.headD 0, stk.tail, p, out⟩
  | .closeArr, ⟨k, sp, frame, stk, p, out⟩ =>
      if sp = 0 then .cont .afterValue ⟨k, 0, frame, stk, p, out⟩
      else .cont .afterValue ⟨k, sp - 1, stk.headD 0, stk.tail, p, out⟩
  | .accept, s => .halt (.ok s.out.reverse)

def walkGo (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool) (n : Nat) :
    Nat → Phase → WSt → POut
  | 0, _, _ => .refused { status := statusInvalid, reason := 0, offset := 0 }
  | f + 1, ph, s =>
      let r :=
        match ph with
        | .accept => WRes.halt (.ok s.out.reverse)
        | _ => step l bs ep xp hi n ph s
      match r with
      | .cont ph' s' => walkGo l bs ep xp hi n f ph' s'
      | .halt o => o

def walkRun (l : Limits) (bs : List UInt8) (st : Staged) : POut :=
  walkGo l bs st.ep st.xp st.hi bs.length (st.ep.length + 8) .value {}

/-- **The producer.**  The staging gates, then the walk over the staged stream. -/
def producer (l : Limits) (bs : List UInt8) : POut :=
  match stage l bs with
  | .error r => .refused r
  | .ok st => walkRun l bs st

/-- The producer's header word for an outcome. -/
def producerHead : POut → PRefusal
  | .ok ws => { status := statusOk, reason := 0, offset := 0, count := ws.length }
  | .refused r => r

/-! ### The reference observation

`parseBytes` does not reduce in the kernel, so the reference side is evaluated
by the compiler at elaboration (`#guard` below) and these definitions are the
names the theorems read that observation through. -/

/-- The reference parser's tape, or its error. -/
def referenceTape (l : Limits) (bs : Bytes) : Option Tape :=
  match parseBytes l bs with
  | .ok t => some t
  | .error _ => none

/-- The reference parser's outcome, at the ABI's observation: the token list it
produced, or its error. -/
def referenceOutcome (l : Limits) (bs : Bytes) : Except ParseError (List Token) :=
  match parseBytes l bs with
  | .ok t => .ok t.tokens
  | .error e => .error e

/-- The entry's observation on the model's outcome: on an acceptance the
producer's records, on a refusal the reference parser's error — which is what
`decodeNativeOut` returns, since the producer decides refusal and the reference
supplies the word. -/
def entryOutcome (l : Limits) (bs : Bytes) : Except ParseError (List UInt64) :=
  match producer l bs.data.toList with
  | .ok ws => .ok ws
  | .refused r =>
      match parseBytes l bs with
      | .ok _ =>
          .error (producerRefusal r.status r.reason r.offset.toUInt64
            (UInt8.ofNat r.found) r.lit)
      | .error e => .error e

/-! ### The fixture -/

/-- The pinned document, `probes/bench/native-tape/fixture.json`. -/
def fixtureBytes : List UInt8 :=
  [   0x7B, 0x22, 0x6B, 0x22, 0x3A, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
   0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
   0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30, 0x31,
   0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30, 0x31, 0x32, 0x33,
   0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
   0x36, 0x37, 0x38, 0x39, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
   0x38, 0x39, 0x30, 0x2C, 0x22, 0x73, 0x22, 0x3A, 0x22, 0xC3, 0xA9, 0x22,
   0x2C, 0x22, 0x71, 0x22, 0x3A, 0x22, 0x61, 0x5C, 0x75, 0x30, 0x30, 0x65,
   0x39, 0x5C, 0x6E, 0x22, 0x2C, 0x22, 0x65, 0x22, 0x3A, 0x6E, 0x75, 0x6C,
   0x6C, 0x2C, 0x22, 0x74, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D,]

/-- The fixture as the parser's carrier. -/
def fixture : Bytes := ByteString.literal fixtureBytes

-- The pins below are the capture's words; the `#guard`s check the model and
-- the reference against them.

/-- The staged entry positions, from `capture.sh`. -/
def fixtureEp : List Nat :=
  [0, 1, 3, 4, 5, 75, 76, 78, 79, 80, 83, 84, 85, 87, 88, 89, 99, 100, 101,
   103, 104, 105, 109, 110, 112, 113, 114, 118]

/-- The staged escape positions, from `capture.sh`. -/
def fixtureXp : List Nat := [91, 97]

/-- The producer's records on the fixture, from `capture.sh`. -/
def fixtureWords : List UInt64 :=
  [0x0000000400000002, 0x000000100000001a, 0x0000001400000045,
   0x0000012c00000059, 0x00000130000004b4, 0x0000013c000004ca,
   0x00000140000004f5, 0x000001500000050a, 0x0000015400000544,
   0x000001600000055a, 0x0000016400000585, 0x000001900000059a,
   0x0000019400000644, 0x000001a00000065a, 0x000001a400000685,
   0x000001b400000696, 0x000001b8000006d4, 0x000001c4000006ea,
   0x000001c800000715, 0x000001d800000727, 0x000001dc00000763]

/-! ### The sixteen minimized refusal documents

`probes/bench/native-tape-errors/`, the documents `docs/json-native-tape-pipeline.md`
records.  The producer's words are the capture's; the entry's observation is the
reference's by the replay, which the theorem below states. -/

def refusalDocs : List (List UInt8) :=
  [[0x22, 0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A, 0x22],
   [0x22, 0x5C, 0x75, 0x31, 0x32, 0x22],
   [0x6E, 0x75, 0x6C],
   [0x6E, 0x75, 0x6C, 0x6C, 0x00],
   [0x22, 0x61, 0x5C, 0x75, 0x46, 0x44, 0x44, 0x30, 0x22],
   [0x31, 0x2E],
   [0x30, 0x78, 0x31, 0x30],
   [0x30, 0x31],
   [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x20, 0x22, 0x62, 0x22, 0x3A, 0x32, 0x7D],
   [0x5B, 0x31, 0x20, 0x32, 0x5D],
   [0x22, 0x5C, 0x6E, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22],
   [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30],
   [0x22, 0xE3],
   [0x22, 0xFF, 0x22],
   [0xC8],
   [0x30, 0x31, 0xC8]]

/-- The producer's refusal words on `refusalDocs`, from `capture.sh`. -/
def refusalPins : List PRefusal :=
  [ { status := 1, reason := 6, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 6, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 3, offset := 3, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 3, offset := 4, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 9, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 4, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 4, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 4, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 12, offset := 7, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 12, offset := 3, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 8, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 1, offset := 0, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 2, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 3, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 1, found := 0, lit := 0, count := 0 },
    { status := 1, reason := 7, offset := 3, found := 0, lit := 0, count := 0 } ]

/-! ### Model against capture -/

-- The staging pins: the model's staged stream is the producer's.
#guard (match stage Limits.default fixtureBytes with
  | .ok s => decide (s.ep = fixtureEp ∧ s.xp = fixtureXp ∧ s.hi = false)
  | .error _ => false)

-- The record pins: the model's words are the producer's.
#guard decide (producer Limits.default fixtureBytes = .ok fixtureWords)

-- The refusal pins: the model's words are the producer's on all sixteen.
#guard decide (refusalDocs.map (fun d => producerHead (producer Limits.default d)) = refusalPins)

-- The reference pins, evaluated by the compiler: `parseBytes` does not reduce.
#guard (match parseBytes Limits.default fixture with
  | .ok t => decide (t.tokens = fixtureWords.map recordToken)
  | .error _ => false)

#guard (refusalDocs.all (fun d =>
  match parseBytes Limits.default (ByteString.literal d) with
  | .error _ => true
  | .ok _ => false))

-- The entry's rows on the sixteen: the reference's error, as `decodeNativeOut`
-- returns it.
#guard (refusalDocs.all (fun d => match entryOutcome Limits.default (ByteString.literal d) with
  | .error _ => true
  | .ok _ => false))

/-! ### The theorems -/

/-- **The staging is the producer's.**  The model's staged stream on the fixture
is the entry and escape stream `capture.sh` read out of `tape_flat.c`. -/
theorem fixture_staging :
    (match stage Limits.default fixtureBytes with
     | .ok s => (s.ep, s.xp, s.hi)
     | .error _ => ([], [], true)) = (fixtureEp, fixtureXp, false) := by
  decide

/-- **The records are the producer's.**  The model's outcome on the fixture is
the acceptance and the twenty-one record words the producer wrote. -/
theorem fixture_producer :
    producer Limits.default fixtureBytes = .ok fixtureWords := by
  decide

/-- **The records decode to the reference's tokens.**  This is the steps
theorem: from the pinned fixture through the model's staging and grammar, the
record stream is the reference parser's token list.  The reference side is the
`#guard` above, `parseBytes`'s compiled evaluation; this theorem proves the
producer side. -/
theorem fixture_steps (_h : referenceOutcome Limits.default fixture =
    .ok (fixtureWords.map recordToken)) :
    (match producer Limits.default fixtureBytes with
     | .ok ws => some (ws.map recordToken)
     | .refused _ => none) = some (fixtureWords.map recordToken) := by
  rw [fixture_producer]

/-- **The refinement to `parseBytes` and `decodeTape` on the fixture.**  Given
the reference parser's observation — the tape the `#guard` above pins — the
producer's records decode to that tape's tokens, and the meaning read back from
the packed tape is the meaning read back from the reference tape. -/
theorem fixture_refinement (t : Tape)
    (h : referenceTape Limits.default fixture = some t)
    (hin : t.input = fixture)
    (ht : t.tokens = fixtureWords.map recordToken) :
    producer Limits.default fixtureBytes = .ok fixtureWords ∧
      decodeTape ⟨fixture, fixtureWords.map recordToken⟩ = decodeTape t := by
  refine ⟨fixture_producer, ?_⟩
  cases t with
  | mk inp toks =>
    simp only at hin ht
    subst hin
    subst ht
    rfl

/-- The producer refused a document exactly when the model's outcome is a
refusal. -/
def producerRefused (d : List UInt8) : Bool :=
  match producer Limits.default d with
  | .ok _ => false
  | .refused _ => true

/-- **The model refuses all sixteen.**  The compiled decision over the pinned
set. -/
theorem refusal_all : refusalDocs.all producerRefused = true := by
  decide

/-- **The model's refusal rows are the producer's.**  Status, reason, offset,
`found` and `lit` on all sixteen are the words `capture.sh` read out of the
producer. -/
theorem refusal_pins :
    refusalDocs.map (fun d => producerHead (producer Limits.default d)) = refusalPins := by
  decide

/-- A member of the pinned set is refused by the model. -/
theorem refusal_refused (d : List UInt8) (hd : d ∈ refusalDocs) :
    ∃ r, producer Limits.default d = .refused r := by
  have h := (List.all_eq_true.mp refusal_all) d hd
  unfold producerRefused at h
  cases hp : producer Limits.default d with
  | ok ws => rw [hp] at h; exact absurd h (by simp)
  | refused r => exact ⟨r, rfl⟩

/-- The entry's error on a refused document is the reference parser's error: the
producer decides the refusal and `decodeNativeOut` supplies the reference's
word, which is `entryOutcome`'s second branch. -/
theorem entry_error_is_reference (d : List UInt8) (r : PRefusal)
    (hrej : producer Limits.default d = .refused r) (e : ParseError)
    (href : parseBytes Limits.default (ByteString.literal d) = .error e) :
    entryOutcome Limits.default (ByteString.literal d) = .error e := by
  unfold entryOutcome
  have hd : (ByteString.literal d).data.toList = d := rfl
  rw [hd, hrej, href]

/-- **The refusal rows are the reference's, on all sixteen documents.**  The
model's refusal word is the producer's (`refusal_pins`), and wherever the
reference parser refuses one of the pinned documents — the `#guard` above
shows it does on every one — the entry's observation is that same error. -/
theorem refusal_rows :
    ∀ d ∈ refusalDocs, ∀ e : ParseError,
      parseBytes Limits.default (ByteString.literal d) = .error e →
      entryOutcome Limits.default (ByteString.literal d) = .error e := by
  intro d hd e he
  obtain ⟨r, hr⟩ := refusal_refused d hd
  exact entry_error_is_reference d r hr e he

/-- The fixture's record stream is not empty: twenty-one records, one per
reference token. -/
theorem fixture_record_count : fixtureWords.length = 21 := by
  decide

/-- The refused set is the sixteen minimized documents. -/
theorem refusal_set_size : refusalDocs.length = 16 := by
  decide

/-- Decoding the packed records yields the same number of tokens, so the
refinement's left side is a real token list and not the empty one. -/
theorem fixture_decoded_count : (fixtureWords.map recordToken).length = 21 := by
  decide

#print axioms fixture_staging
#print axioms fixture_producer
#print axioms fixture_steps
#print axioms fixture_refinement
#print axioms refusal_all
#print axioms refusal_pins
#print axioms refusal_refused
#print axioms entry_error_is_reference
#print axioms refusal_rows
#print axioms fixture_record_count
#print axioms refusal_set_size
#print axioms fixture_decoded_count

end LeanLLVM.Refinement
