/-
The released JSON entry's caller, for the ABI pin.

It does one thing: read one JSON document from a file and print one line
describing what `parseBytes Limits.default` returned.  The line covers all
three outcome shapes — `ok` with a token count and a hash over the token spine,
`invalid` with the refuse reason, and the three limit outcomes — so the pinned
executable's behaviour is observable and its output digest can be compared
across builds.

The token hash is over each token's kind tag and span, not over decoded
payloads: a tape is source-backed (`Tape.input` is the bytes), so the spans are
what a consumer reads.  Nothing here is proved; the theorem is
`LeanLLVM.JSON.parseBytes_default_sound`, and this program is the artifact the
pin binds to the module that states it.
-/
import LeanLLVM.JSON.Public

namespace AbiPin

open LeanLLVM.JSON

/-- A tag per token kind, so a hash over `(tag, start, stop)` distinguishes the
seven kinds the tape carries. -/
def tokenTag : Token → UInt64
  | .punct .openBracket _ => 1
  | .punct .closeBracket _ => 2
  | .punct .openBrace _ => 3
  | .punct .closeBrace _ => 4
  | .punct .comma _ => 5
  | .punct .colon _ => 6
  | .null _ => 7
  | .bool false _ => 8
  | .bool true _ => 9
  | .number _ => 10
  | .string _ => 11

/-- One FNV-1a step. -/
def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

/-- FNV-1a over the token spine: each token contributes its kind tag and the two
ends of its span. -/
def tapeHash (tokens : List Token) : UInt64 :=
  tokens.foldl
    (fun h t =>
      let s := t.span
      mix (mix (mix h (tokenTag t)) s.start.toUInt64) s.stop.toUInt64)
    14695981039346656037

/-- The one line this program prints.  `input_bytes` is the document size, so a
read that lost bytes is visible. -/
def describe (bs : Bytes) : String :=
  match parseBytes Limits.default bs with
  | .ok tape =>
      s!"input_bytes={bs.size} result=ok tokens={tape.tokens.length} " ++
        s!"tape_hash={tapeHash tape.tokens}"
  | .error (.invalid reason) =>
      s!"input_bytes={bs.size} result=invalid reason={repr reason}"
  | .error .inputTooLong =>
      s!"input_bytes={bs.size} result=limit reason=inputTooLong"
  | .error .depthExceeded =>
      s!"input_bytes={bs.size} result=limit reason=depthExceeded"
  | .error .outOfCapacity =>
      s!"input_bytes={bs.size} result=limit reason=outOfCapacity"

end AbiPin

open AbiPin

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
      let bs ← IO.FS.readBinFile path
      IO.println (describe bs)
      return 0
  | _ =>
      IO.eprintln "usage: leanllvm-public-pin <document>"
      return 2
