/-
The public observation of the native tape entry, over the differential corpus.

    $LAKE --packages=<manifest> env lean -c $WORK/PublicGolden.c kernel/json/diff/PublicGolden.lean
    # linked with leanc and the emitted C cone, then
    public-golden MANIFEST...

Each manifest is tab separated

    name<TAB>bytes<TAB>sha256<TAB>class<TAB>expect<TAB>reason

and `name` is the document's path relative to the manifest's directory.

## Rows (tab separated, every row a `TYPE<TAB>key=value...` line)

    PUB    <doc> kind=ok count=<n>
    PREC   <doc> i=<i> kind=<u> start=<u> stop=<u>
           (documents of at most RECORD_ROW_LIMIT bytes)
    PDIGEST <doc> count=<n> fnv=<hex>
           (documents above RECORD_ROW_LIMIT bytes: FNV-1a 64 over each record
           triple's three little-endian 32-bit fields, in order)
    PUB    <doc> kind=error class=<invalid|inputTooLong|depthExceeded|outOfCapacity>
           [reject=<name>] [offset=<n>] [found=<u>] [lit=<null|true|false>]

The observation is `parseBytesNativeTape Limits.default`: on success the record
count and every ordered `(kind,start,stop)`; on refusal the `ParseError`
constructor, the `Reject` constructor it carries, the offset and any payload.
RECORD_ROW_LIMIT is 4096 bytes for the same reason `tape_words.c` has it: an
exact ordered comparison for a one-MiB document stays in the processes, and the
row that leaves is a digest.

Exit: 0 when every document was observed; 2 when a manifest or document could
not be read.
-/
import LeanLLVM.JSON.ParseNative

namespace LeanLLVM.JSON

open ByteString

/-- The documents up to this many bytes print one `PREC` row per record; larger
ones print one `PDIGEST` row. -/
def RECORD_ROW_LIMIT : Nat := 4096

/-! ### The digest -/

/-- FNV-1a 64 over one byte. -/
@[inline] def fnvByte (h : UInt64) (b : UInt64) : UInt64 :=
  (h ^^^ (b &&& 0xFF)) * (0x100000001b3 : UInt64)

/-- FNV-1a 64 over one record field, as four little-endian bytes.  This is the
construction `tape_words.c` uses for the same triple. -/
@[inline] def fnvU32 (h : UInt64) (v : UInt64) : UInt64 :=
  let h := fnvByte h v
  let h := fnvByte h (v >>> 8)
  let h := fnvByte h (v >>> 16)
  fnvByte h (v >>> 24)

/-- The digest of the tape's records, in order. -/
def tapeDigest (t : NativeTape) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [:t.count] do
    let w := t.word i
    h := fnvU32 h (recKind w).toUInt64
    h := fnvU32 h (recStart w).toUInt64
    h := fnvU32 h (recStop w).toUInt64
  return h

/-- One `UInt64` as sixteen lowercase hex digits. -/
def hex64 (v : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 v.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-! ### The refusal, named -/

/-- The `Reject` constructor's name. -/
def rejectName : Reject → String
  | .unexpectedEnd _ => "unexpectedEnd"
  | .unexpectedByte _ _ => "unexpectedByte"
  | .badLiteral _ _ => "badLiteral"
  | .badNumber _ => "badNumber"
  | .unterminatedString _ => "unterminatedString"
  | .badEscape _ => "badEscape"
  | .badUTF8 _ => "badUTF8"
  | .unpairedSurrogate _ => "unpairedSurrogate"
  | .noncharacter _ => "noncharacter"
  | .controlCharacter _ => "controlCharacter"
  | .expectedColon _ => "expectedColon"
  | .expectedComma _ => "expectedComma"
  | .expectedCloseBracket _ => "expectedCloseBracket"
  | .expectedCloseBrace _ => "expectedCloseBrace"
  | .trailingData _ => "trailingData"
  | .byteOrderMark => "byteOrderMark"

/-- The offset a `Reject` carries, when it carries one. -/
def rejectOffset? : Reject → Option Nat
  | .unexpectedEnd p => some p
  | .unexpectedByte p _ => some p
  | .badLiteral p _ => some p
  | .badNumber p => some p
  | .unterminatedString p => some p
  | .badEscape p => some p
  | .badUTF8 p => some p
  | .unpairedSurrogate p => some p
  | .noncharacter p => some p
  | .controlCharacter p => some p
  | .expectedColon p => some p
  | .expectedComma p => some p
  | .expectedCloseBracket p => some p
  | .expectedCloseBrace p => some p
  | .trailingData p => some p
  | .byteOrderMark => none

/-- The offending byte, when the constructor carries one. -/
def rejectFound? : Reject → Option UInt8
  | .unexpectedByte _ b => some b
  | _ => none

/-- The keyword `badLiteral` carries, rendered. -/
def rejectLit? : Reject → Option String
  | .badLiteral _ b =>
      if b = ByteString.literal [0x74, 0x72, 0x75, 0x65] then some "true"
      else if b = ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65] then some "false"
      else some "null"
  | _ => none

/-! ### The rows -/

/-- Observe one document and print its rows. -/
def report (doc : String) (bytes : ByteArray) : IO Unit := do
  match parseBytesNativeTape Limits.default bytes with
  | .ok t =>
      IO.println s!"PUB\t{doc}\tkind=ok\tcount={t.count}"
      if bytes.size <= RECORD_ROW_LIMIT then
        for i in [:t.count] do
          let w := t.word i
          IO.println s!"PREC\t{doc}\ti={i}\tkind={recKind w}\tstart={recStart w}\tstop={recStop w}"
      else
        IO.println s!"PDIGEST\t{doc}\tcount={t.count}\tfnv={hex64 (tapeDigest t)}"
  | .error e =>
      match e with
      | .invalid r =>
          let mut s := s!"PUB\t{doc}\tkind=error\tclass=invalid\treject={rejectName r}"
          match rejectOffset? r with
          | some o => s := s ++ s!"\toffset={o}"
          | none => pure ()
          match rejectFound? r with
          | some b => s := s ++ s!"\tfound={b.toNat}"
          | none => pure ()
          match rejectLit? r with
          | some l => s := s ++ s!"\tlit={l}"
          | none => pure ()
          IO.println s
      | .inputTooLong =>
          IO.println s!"PUB\t{doc}\tkind=error\tclass=inputTooLong"
      | .depthExceeded =>
          IO.println s!"PUB\t{doc}\tkind=error\tclass=depthExceeded"
      | .outOfCapacity =>
          IO.println s!"PUB\t{doc}\tkind=error\tclass=outOfCapacity"

/-- Observe every document of one manifest. -/
def runManifest (manifest : String) : IO UInt32 := do
  let text ← try
      IO.FS.readFile manifest
    catch e =>
      IO.eprintln s!"public-golden: cannot read manifest '{manifest}': {e}"
      return 2
  let dir : String :=
    match (manifest : System.FilePath).parent with
    | some p => p.toString
    | none => "."
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [name, _bytes, _sha, _cls, _expect, _reason] =>
        if name = "name" then continue
        let path := if dir = "." then name else dir ++ "/" ++ name
        let bytes ← try
            IO.FS.readBinFile path
          catch e =>
            IO.eprintln s!"public-golden: cannot read '{path}': {e}"
            return 2
        report name bytes
    | _ => continue
  return 0

def usage : String :=
  "usage: public-golden MANIFEST...\n"

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln usage
    return 2
  let mut rc : UInt32 := 0
  for m in args do
    let r ← runManifest m
    if r != 0 then rc := r
  return rc

end LeanLLVM.JSON

open LeanLLVM.JSON in
def main (args : List String) : IO UInt32 := LeanLLVM.JSON.main args
