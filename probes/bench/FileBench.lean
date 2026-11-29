/-
The file-driven instrument for a same-machine comparison against another
parser.

Unlike `PublicBench` and `PublicProfile`, the documents are not generated here:
the driver loads each one from a path and sends the path, so every arm in the
comparison parses the same file bytes.  Two arms are timed:

  tape    `parseBytes Limits.default doc`, the shipped entry, with the token
          spine forced by `tokens.length`;
  decode  the same call followed by `decodeTape`, with the decoded `Value`
          forced by a structural fold.

The driver speaks a line protocol on stdin and reads one reply line per
command, so a single process keeps every document in memory across rounds:

    load <idx> <path>      -> OK <idx> <bytes> <fnv64>
    rep <idx> tape <n>     -> NS <n times> <force>
    rep <idx> decode <n>   -> NS <n times> <force>
    render <idx>           -> VAL <rendered value>
    quit                   -> OK bye

`rep` warms the arm once, then times `n` calls after one clock read and before
the next, using the same `collect` shape as `PublicProfile` so a pure parse body
cannot be floated out of the loop.  Every reply is flushed, so the driver can
interleave its own arms' timings with these.
-/
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.Tape
import LeanLLVM.JSON.Render

namespace LeanLLVM.JSON.FileBench

open LeanLLVM.JSON

/-! ### Forcing a decoded value

`decodeTape` returns `some v` whose fields are the parser's own spans read back.
A fold over the whole value is what makes "the value was built" observably true:
it visits every string's code points, every number's lexeme and every member's
key, so a lazily deferred decode cannot pass as a fast row.  The accumulator is
a `Nat`; nothing is allocated. -/

mutual

/-- Visit every part of a decoded value and return a checksum. -/
def forceValue : Value → Nat
  | .null => 1
  | .bool _ => 1
  | .string cs => cs.foldl (fun a c => a + c) 2
  | .number lex => lex.size + 1
  | .array es => forceValues es + 1
  | .object ms => forceMembers ms + 1

def forceValues : List Value → Nat
  | [] => 0
  | v :: vs => forceValue v + forceValues vs

def forceMembers : List (List Nat × Value) → Nat
  | [] => 0
  | (k, v) :: ms => k.foldl (fun a c => a + c) 0 + forceValue v + forceMembers ms

end

/-! ### The two timed bodies -/

/-- The shipped entry: the tape, with its token spine forced. -/
def tapeOnly (doc : Bytes) : Nat :=
  match parseBytes Limits.default doc with
  | .ok t => t.tokens.length
  | .error _ => 0

/-- The shipped entry plus the reference decoder: the value is built and
visited. -/
def tapeDecode (doc : Bytes) : Nat :=
  match parseBytes Limits.default doc with
  | .ok t =>
      match decodeTape t with
      | some v => forceValue v
      | none => 0
  | .error _ => 0

@[inline] def oneTape (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := tapeOnly doc
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

@[inline] def oneDecode (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := tapeDecode doc
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

/-- One warmup, then `reps` timed calls; the action is a non-inlined argument so
the loop cannot hoist a pure parse out of the repetition.  The force value is
summed and returned, so a discarded result cannot appear as a fast row. -/
@[noinline] def collect (reps : Nat) (act : Bytes → IO (Nat × Nat)) (doc : Bytes) :
    IO (Array Nat × Nat) := do
  let (_, warm) ← act doc
  let mut times : Array Nat := #[]
  let mut acc := warm
  for _ in List.range reps do
    let (dt, v) ← act doc
    times := times.push dt
    acc := acc + v
  pure (times, acc)

/-! ### Digests and rendering -/

private def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * 1099511628211

private def fnvBytes (h : UInt64) (bs : Bytes) : UInt64 :=
  bs.data.foldl (fun h b => fnvByte h b) h

private def seed : UInt64 := 14695981039346656037

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

/-- The decoded value's rendering, read back by the driver outside every timed
region.  A refusal or a decode failure renders as a marker that is not a value,
so the driver reports it rather than comparing it. -/
def renderOf (doc : Bytes) : String :=
  match parseBytes Limits.default doc with
  | .ok t =>
      match decodeTape t with
      | some v => renderValue v
      | none => "<decode-failed>"
  | .error _ => "<parse-failed>"

/-! ### The protocol -/

private def reply (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def firstLine (line : String) : String :=
  (line.splitOn "\n").headD line

private def words (line : String) : List String :=
  let clean := firstLine line
  (clean.splitOn " ").filter (fun w => w != "")

private def timesLine (idx : Nat) (arm : String) (times : Array Nat) (acc : Nat) : String :=
  "NS " ++ toString idx ++ " " ++ arm ++ " " ++
    String.intercalate " " (times.toList.map toString) ++ " " ++ toString acc

private def handle (docs : Array Bytes) (line : String) : IO (Bool × Array Bytes) := do
  match words line with
  | "load" :: idx :: path :: [] =>
      let i := idx.toNat!
      try
        let bytes ← IO.FS.readBinFile path
        let mut ds := docs
        while ds.size ≤ i do
          ds := ds.push ByteArray.empty
        ds := ds.set! i bytes
        reply s!"OK {i} {bytes.size} {hex (fnvBytes seed bytes)}"
        pure (true, ds)
      catch e =>
        reply s!"ERR load {e}"
        pure (true, docs)
  | "rep" :: idx :: arm :: n :: [] =>
      let i := idx.toNat!
      let reps := n.toNat!
      if h : i < docs.size then
        let doc := docs[i]'h
        let act : Bytes → IO (Nat × Nat) :=
          match arm with
          | "decode" => oneDecode
          | _ => oneTape
        let (times, acc) ← collect reps act doc
        reply (timesLine i arm times acc)
        pure (true, docs)
      else
        reply s!"ERR rep no-doc {i}"
        pure (true, docs)
  | "render" :: idx :: [] =>
      let i := idx.toNat!
      if h : i < docs.size then
        let doc := docs[i]'h
        reply s!"VAL {renderOf doc}"
      else
        reply s!"ERR render no-doc {i}"
      pure (true, docs)
  | "quit" :: [] =>
      reply "OK bye"
      pure (false, docs)
  | _ =>
      reply s!"ERR unknown {firstLine line}"
      pure (true, docs)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut docs : Array Bytes := #[]
  let mut going := true
  while going do
    let line ← stdin.getLine
    if line.isEmpty then
      going := false
    else
      let (more, ds) ← handle docs line
      docs := ds
      going := more

end LeanLLVM.JSON.FileBench

def main : IO Unit := LeanLLVM.JSON.FileBench.main
