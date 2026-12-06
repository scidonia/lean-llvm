/-
An external client of the public native tape entry.

The package requires `LeanLLVM` by path and imports only
`LeanLLVM.JSON.ParseNative`.  It parses one document through
`parseBytesNativeTape`, checks the native observation against the reference
`parseBytes` on the same bytes and limits, and prints the observation: the
record count, the buffer extent `16 + 8 * count`, the materialised token count
and each record's kind field, or the refusal both entries agree on.

Exit 0 when the two entries agree, 1 when they diverge (a `status=diverged`
line names the shape), 2 on a usage error.
-/
import LeanLLVM.JSON.ParseNative

open LeanLLVM.JSON

/-- Each record's kind field, the low nibble of the packed word: the same
`Token.tag` `recordToken` decodes. -/
def kindsOf (t : NativeTape) : String :=
  let tags := (List.range t.count).map (fun i => toString (t.word i &&& 0xF).toNat)
  String.join (tags.intersperse ",")

/-- `ParseError`'s constructor name. -/
def errorKind : ParseError → String
  | .invalid _ => "invalid"
  | .inputTooLong => "inputTooLong"
  | .depthExceeded => "depthExceeded"
  | .outOfCapacity => "outOfCapacity"

/-- `Reject`'s constructor name. -/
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

/-- The offset a `Reject` carries, if it carries one. -/
def rejectPos : Reject → Option Nat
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

/-- The refusal line: the reason and its offset for a syntax refusal, and only
the outcome for a limit refusal. -/
def refusalText (e : ParseError) : String :=
  match e with
  | .invalid r =>
      let pos := match rejectPos r with
        | some p => toString p
        | none => "none"
      s!" reason={rejectName r} offset={pos}"
  | _ => ""

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let doc ← IO.FS.readBinFile path
    match parseBytesNativeTape Limits.default doc with
    | .ok t =>
      match parseBytes Limits.default doc with
      | .ok ref =>
        if t.tokens = ref.tokens then
          IO.println s!"status=ok count={t.count} extent={16 + 8 * t.count} tokens={t.tokens.length}"
          IO.println s!"kinds={kindsOf t}"
          return 0
        else
          IO.println s!"status=diverged native=ok reference=ok nativeTokens={t.tokens.length} referenceTokens={ref.tokens.length}"
          return 1
      | .error e =>
        IO.println s!"status=diverged native=ok reference=error kind={errorKind e}"
        return 1
    | .error e =>
      match parseBytes Limits.default doc with
      | .error ref =>
        if e = ref then
          IO.println s!"status=error kind={errorKind e}{refusalText e}"
          return 0
        else
          IO.println s!"status=diverged native={errorKind e} reference={errorKind ref}"
          return 1
      | .ok _ =>
        IO.println s!"status=diverged native={errorKind e} reference=ok"
        return 1
  | _ =>
    IO.eprintln "usage: native_client <json-path>"
    return 2
