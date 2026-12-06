/-
The native tape entry: one `@[extern]` call, and the packed result it returns.

`parseBytes` (and `parseDocument`) build a `List Token`; this entry asks the
native producer for the same observation in packed form and never builds the
list.  The producer is `kernel/json/tape_native.c`: the proved stage-1 units,
the sink-driven no-event walk, and a sink that writes `TapePacked`'s 64-bit
records.  Nothing in this module is a theorem about that object: the extern is
`nativeTapeRunNative`, and `nativeTapeRun` is a definition delegating to it.  The
proof-visible packing composition, its observable theorem and the single bridge
premise relating the two live in `JsonTapeNativeIR.lean`; the differential
(`probes/bench/NativeTapeCheck.lean`) remains the runtime evidence.

## The record

One `UInt64` per token, in document order:

    bits  0..3   kind, `Token.tag`
    bits  4..33  start
    bits 34..63  stop

which is `TapePacked.enc tag start stop` for both offsets below `2^30`.
`TapePacked.lean` is the record's own module (its `enc`, `view`, `fold` and the
round-trip theorems); it is not on this tree's base, so the decode below is
written here in the same vocabulary and `recordToken` should be replaced by
`TapePacked.tokenOf` when that module lands.  The entry refuses an input at or
above `2^30` bytes before any span can truncate, which is `parsePacked`'s bound.

## The ABI

`leanllvm_json_tape_native(ByteArray input, u64 maxInput, u64 maxDepth,
u64 maxTokens) -> ByteArray` (`kernel/json/tape_abi.c`).  The input is owned by
the runtime for the call's duration and released by the adapter; the returned
object is owned by the caller.  The returned bytes are

    [0..8)   status | reason << 8 | found << 16 | lit << 24
    [8..16)  offset
    [16..)   one little-endian 64-bit record per token, `count` of them

and the object's size is `16 + 8 * count`, so the records are the object's tail
and are not copied.  `status` is `ParseError`'s four outcomes in its own order
(0 ok, 1 invalid, 2 inputTooLong, 3 depthExceeded, 4 outOfCapacity); a staging
allocation failure panics the runtime in the adapter rather than becoming a
fifth outcome.
-/
import LeanLLVM.JSON.Parse

namespace LeanLLVM.JSON

/-! ### The record -/

/-- The record's kind field, the same `Token.tag` the packed probe digests. -/
@[inline] def recKind (w : UInt64) : Nat := (w &&& 0xF).toNat

/-- The record's start field. -/
@[inline] def recStart (w : UInt64) : Nat := ((w >>> 4) &&& 0x3FFFFFFF).toNat

/-- The record's stop field. -/
@[inline] def recStop (w : UInt64) : Nat := ((w >>> 34) &&& 0x3FFFFFFF).toNat

/-- Decode one record into the token it denotes.  The inverse of the producer's
one-word encoding; `TapePacked.tokenOf` is the same function. -/
def recordToken (w : UInt64) : Token :=
  let s : Span := ⟨recStart w, recStop w⟩
  match recKind w with
  | 0 => .punct .openBracket s
  | 1 => .punct .closeBracket s
  | 2 => .punct .openBrace s
  | 3 => .punct .closeBrace s
  | 4 => .punct .comma s
  | 5 => .punct .colon s
  | 6 => .null s
  | 7 => .bool true s
  | 8 => .bool false s
  | 9 => .number s
  | 10 => .string s
  | _ => .null s

/-- The producer's input bound, `kernel/json/tape_native.h`'s
`TAPE_INPUT_BOUND`: a record holds 30-bit offsets.  This is the one constant
both the Lean entry and the C entry name. -/
def nativeInputBound : Nat := 2 ^ 30 - 1

/-! ### The result -/

/-- A successful native parse.  `buffer` is the packed tape and `count` its
record count; `input` is the caller's bytes, which the spans index. -/
structure NativeTape where
  input : ByteArray
  buffer : ByteArray
  count : Nat

/-- The byte offset of record `i` in the packed buffer. -/
@[inline] def recordOffset (i : Nat) : Nat := 16 + 8 * i

/-- Read a little-endian 64-bit word at `i`.  A bounds-checked read: the header
and a record are eight bytes each inside `buffer`. -/
@[inline] def readWord (b : ByteArray) (i : Nat) : UInt64 :=
  (b.get! i).toUInt64 ||| ((b.get! (i + 1)).toUInt64 <<< 8) |||
  ((b.get! (i + 2)).toUInt64 <<< 16) ||| ((b.get! (i + 3)).toUInt64 <<< 24) |||
  ((b.get! (i + 4)).toUInt64 <<< 32) ||| ((b.get! (i + 5)).toUInt64 <<< 40) |||
  ((b.get! (i + 6)).toUInt64 <<< 48) ||| ((b.get! (i + 7)).toUInt64 <<< 56)

/-- Record `i` of the tape. -/
@[inline] def NativeTape.word (t : NativeTape) (i : Nat) : UInt64 :=
  readWord t.buffer (recordOffset i)

/-- Token `i` of the tape, in document order. -/
@[inline] def NativeTape.token (t : NativeTape) (i : Nat) : Token :=
  recordToken (t.word i)

/-- The tape's tokens, in document order.  This materialises the list the entry
does not build; a consumer folds the records instead. -/
def NativeTape.tokens (t : NativeTape) : List Token :=
  (List.range t.count).map t.token

/-! ### The call -/

/-- The native producer's extern.  Declared `opaque`: no Lean term is this function;
the adapter in `kernel/json/tape_abi.c` is its body, and its source-to-object link is
documented at the entry below. -/
@[extern "leanllvm_json_tape_native"]
opaque nativeTapeRunNative (input : ByteArray) (maxInput maxDepth maxTokens : UInt64) :
    ByteArray

/-- **The native entry.**  One call to the native producer.  This is a definition, not
the extern: `JsonTapeNativeIR.nativeTapeRunIR` is the proof-visible packing composition
and `JsonTapeNativeIR.nativeTapeRunBridge` is the single named premise relating this
entry to it. -/
def nativeTapeRun (input : ByteArray) (maxInput maxDepth maxTokens : UInt64) : ByteArray :=
  nativeTapeRunNative input maxInput maxDepth maxTokens

/-- The reason word as `Reject`, with the payload the constructor carries. -/
def rejectOfWord (reason : Nat) (offset : UInt64) (found : UInt8) (lit : Nat) :
    Reject :=
  match reason with
  | 1 => .unexpectedEnd offset.toNat
  | 2 => .unexpectedByte offset.toNat found
  | 3 => .badLiteral offset.toNat (match lit with
    | 1 => ByteString.literal [0x74, 0x72, 0x75, 0x65]
    | 2 => ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]
    | _ => ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])
  | 4 => .badNumber offset.toNat
  | 5 => .unterminatedString offset.toNat
  | 6 => .badEscape offset.toNat
  | 7 => .badUTF8 offset.toNat
  | 8 => .unpairedSurrogate offset.toNat
  | 9 => .noncharacter offset.toNat
  | 10 => .controlCharacter offset.toNat
  | 11 => .expectedColon offset.toNat
  | 12 => .expectedComma offset.toNat
  | 13 => .expectedCloseBracket offset.toNat
  | 14 => .expectedCloseBrace offset.toNat
  | 15 => .trailingData offset.toNat
  | _ => .byteOrderMark

/-- The producer's own refusal, decoded from the header.  This is the fallback
the entry keeps for a refusal the reference does not share; on every input whose
decision the two entries agree on, it is not what the entry returns. -/
def producerRefusal (status reason : Nat) (offset : UInt64) (found : UInt8)
    (lit : Nat) : ParseError :=
  match status with
  | 1 => .invalid (rejectOfWord reason offset found lit)
  | 2 => .inputTooLong
  | 3 => .depthExceeded
  | _ => .outOfCapacity

/-- Decode a packed tape object and, on a refusal, the reference parser's error
for the same bytes.  The header is decoded here and nowhere else; the records
stay in the buffer the adapter returned.  `out` is the object an entry
returned (or a caller's buffer that an entry filled); its size is
`16 + 8 * count` on success.

The producer decides *whether* an input is refused.  On a refusal the scalar
reference entry is replayed on the same limits and bytes and its `ParseError` is
returned verbatim, so the reason, its payload, the exposed offset and the
precedence between a syntax refusal and a limit outcome are the reference's by
construction; the producer's own diagnostic word is used only if the replay
accepts, which a disagreement about the decision would have to explain.  A
success never enters that branch and never calls the reference.

The replay is sound under one hypothesis: the producer accepts exactly the
documents the reference accepts.  That is what makes every refusal the entry
reaches a refusal with a reference error to report.  For `Limits.default` the
decision is proved by `producerSound`, from the two-case agreement; for other
limits it remains the hypothesis. -/
def decodeNativeOut (l : Limits) (input out : ByteArray) : Except ParseError NativeTape :=
  let h := readWord out 0
  let status := (h &&& 0xFF).toNat
  let reason := ((h >>> 8) &&& 0xFF).toNat
  let found := ((h >>> 16) &&& 0xFF).toUInt8
  let lit := ((h >>> 24) &&& 0xFF).toNat
  let offset := readWord out 8
  match status with
  | 0 => .ok { input := input, buffer := out, count := (out.size - 16) / 8 }
  | _ =>
      match parseBytes l input with
      | .error e => .error e
      | .ok _ => .error (producerRefusal status reason offset found lit)

/-! ### The packed object's header

The adapter writes two 64-bit words before the records
(`kernel/json/tape_abi.c`): the outcome word
`status | reason << 8 | found << 16 | lit << 24`, and the refusal's offset.  The
accessors below are `decodeNativeOut`'s reads of those words, named so the
execution's header is a definition rather than an expression repeated at every
consumer.  `tapeHeaderBytes` and `tapeRecordBytes` are the adapter's
`TAPE_ABI_HEADER_BYTES` and `TAPE_ABI_RECORD_BYTES`. -/

/-- The packed object's header size, the adapter's first two 64-bit words. -/
def tapeHeaderBytes : Nat := 16

/-- The packed object's record size, one little-endian 64-bit word. -/
def tapeRecordBytes : Nat := 8

/-- The returned status: the low byte of the header word. -/
@[inline] def statusOf (out : ByteArray) : Nat := (readWord out 0 &&& 0xFF).toNat

/-- The refusal reason: the second byte of the header word. -/
@[inline] def reasonOf (out : ByteArray) : Nat := ((readWord out 0 >>> 8) &&& 0xFF).toNat

/-- The offending byte: the third byte of the header word. -/
@[inline] def foundOf (out : ByteArray) : UInt8 :=
  ((readWord out 0 >>> 16) &&& 0xFF).toUInt8

/-- The literal discriminator: the fourth byte of the header word. -/
@[inline] def litOf (out : ByteArray) : Nat :=
  ((readWord out 0 >>> 24) &&& 0xFF).toNat

/-- The refusal's offset: the second header word. -/
@[inline] def offsetOf (out : ByteArray) : UInt64 := readWord out 8

/-- `decodeNativeOut` as its four header reads and its two branches.  The
success branch reads no reference; the refusal branch replays it. -/
theorem decodeNativeOut_unfold (l : Limits) (input out : ByteArray) :
    decodeNativeOut l input out =
      match statusOf out with
      | 0 => .ok { input := input, buffer := out, count := (out.size - 16) / 8 }
      | _ =>
          match parseBytes l input with
          | .error e => .error e
          | .ok _ =>
              .error (producerRefusal (statusOf out) (reasonOf out)
                (offsetOf out) (foundOf out) (litOf out)) := by
  unfold decodeNativeOut statusOf reasonOf foundOf litOf offsetOf
  rfl

/-- **The native entry.**  One call to the native producer, and the packed tape
or the reference parser's refusal of the same bytes, decoded by
`decodeNativeOut`. -/
def parseBytesNativeTape (l : Limits) (input : ByteArray) : Except ParseError NativeTape :=
  decodeNativeOut l input
    (nativeTapeRun input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64)

/-! ### The delivery entry

The same object and the same refusal channel, over a producer that checks
neither a string body nor a number lexeme.  The consumer's read is then the
only check in the call: the materialiser's string decode validates the body as
it copies its code points, and its number read validates the lexeme as it
copies it.  Both checks are made by the same materialiser for both arms of the
delivery pair. -/

/-- The delivery producer: same ABI and record layout. -/
@[extern "leanllvm_json_tape_native_delivery"]
opaque nativeTapeRunDelivery (input : ByteArray)
    (maxInput maxDepth maxTokens : UInt64) : ByteArray

/-- **The delivery entry.**  The producer's tape, or the reference parser's refusal of the
same bytes.  Its records are the same; neither a body's decoded bytes nor a lexeme's verdict is
produced.

**It does not check string bodies or number lexemes.**  Those checks belong to the consumer on
this path: the materialiser refuses a malformed lexeme through `numberOfRecord` and a malformed
body through `stringOfRecord`, and the caller replays the reference for the certified error.  The
certified `parseBytesNativeTape` keeps its own checks, so acceptance of this entry on its own is
wider than the reference on malformed strings and numbers - by design, and stated at the
declaration rather than discovered later.  The producer still runs the document-wide UTF-8 scan
and the source-body noncharacter policy. -/
def parseBytesNativeTapeDelivery (l : Limits) (input : ByteArray) :
    Except ParseError NativeTape :=
  decodeNativeOut l input
    (nativeTapeRunDelivery input l.maxInput.toUInt64 l.maxDepth.toUInt64
      l.maxTokens.toUInt64)

end LeanLLVM.JSON
