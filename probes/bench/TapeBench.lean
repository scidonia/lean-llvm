/-
The value-free parser's paired instrument.

Two arms over the same generated documents:

* `tree` — the reference definition's wrapper, `parseValue` and the discarded
  `Value` tree (a local copy of the pre-change `parseBytes` body);
* `entry` — `parseBytes`, the definition the contract names: the tree parser on a
  revision without the value-free implementation, and the `implemented_by`
  replacement `parseBytesTape` on a revision with it.

Both arms print the same `doc_fnv`/`out_fnv` pair; a row whose digests disagree
measured different work and is not comparable.  The timer's region is the call
plus a force of the token spine, so a discarded parse shows up as a different
count rather than a fast time.  Corpus construction and reads are outside every
interval; each arm gets one warmup, and `--arm` runs one arm alone so a tree
parse's heap does not set the collection schedule of a tape parse.  The same
source builds against both revisions, which is what makes the two binaries'
rows a paired measurement.

    leanllvm-json-tape-bench [--reps N] [--scenario NAME] [--artifact SHA]

Documents are the four 1 MiB shapes the programme measured plus the small
inputs, exactly `Limits.default.maxInput` bytes for the large ones.
-/
import LeanLLVM.JSON.Parse

namespace LeanLLVM.JSON.Bench

open LeanLLVM.JSON

/-! ### Corpus -/

private def bytesOfChunks (chunks : List (List UInt8)) : Bytes :=
  ByteString.literal chunks.flatten

private def bytesOfString (s : String) : Bytes := s.toUTF8

private def arrayDoc (elem : List UInt8) (size : Nat) : Bytes :=
  let per := elem.length + 1
  let k := (size - 1) / per
  let pad := size - (k * per + 1)
  let body := (List.replicate (k - 1) (elem ++ [0x2C])).flatten ++ elem ++
    List.replicate pad 0x20
  bytesOfChunks [[0x5B], body, [0x5D]]

private def denseElem : List UInt8 :=
  "{\"id\":123,\"ok\":true,\"n\":null}".toUTF8.toList

private def escapedElem : List UInt8 :=
  "\"a\\u00E9\\n\\t\\\"\\\\b\"".toUTF8.toList

private def numericElem : List UInt8 :=
  "-12345678901234567890.5e-12".toUTF8.toList

private def nestedElem : List UInt8 :=
  List.replicate 64 0x5B ++ [0x30] ++ List.replicate 64 0x5D

def corpus : List (String × Bytes) :=
  [ ("small-number", bytesOfString "0"),
    ("small-array", bytesOfString "[1,2,3]"),
    ("small-object", bytesOfString "{\"a\":true}"),
    ("small-string", ByteString.literal [0x22, 0x68, 0xC3, 0xA9, 0x6C, 0x6C, 0x6F, 0x22]),
    ("small-1k-dense", arrayDoc denseElem 1024),
    ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

/-- The pre-change public entry: the same shell as `parseBytes` over the
reference `parseValue`, so its cost is the tree the tape route discards. -/
def treeParse (l : Limits) (bs : Bytes) : ParseResult :=
  if bs.length > l.maxInput then .error .inputTooLong
  else if bs.take 3 = ByteString.literal [0xEF, 0xBB, 0xBF] then
    .error (.invalid .byteOrderMark)
  else
    match parseValue bs (skipFrom bs 0) l.maxDepth with
    | .done p =>
        if skipFrom bs p.next < bs.length then
          .error (.invalid (.trailingData (skipFrom bs p.next)))
        else if p.tokens.length ≤ l.maxTokens then .ok ⟨bs, p.tokens⟩
        else .error .outOfCapacity
    | .fail e => .error e

/-! ### Digests -/

private def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * 1099511628211

private def fnvNat (h : UInt64) (n : Nat) : UInt64 :=
  fnvByte (fnvByte (fnvByte (fnvByte h (UInt8.ofNat (n % 256)))
    (UInt8.ofNat ((n / 256) % 256)))
    (UInt8.ofNat ((n / 65536) % 256)))
    (UInt8.ofNat ((n / 16777216) % 256))

private def fnvBytes (h : UInt64) (bs : Bytes) : UInt64 :=
  bs.data.foldl (fun h b => fnvByte h b) h

private def seed : UInt64 := 14695981039346656037

private def tokenDigest (h : UInt64) (t : Token) : UInt64 :=
  let s := t.span
  let h := fnvNat (fnvNat h s.start) s.stop
  match t with
  | .punct k _ => fnvByte h k.byte
  | .null _ => fnvByte h 0x6E
  | .bool b _ => fnvByte h (if b then 0x74 else 0x66)
  | .number _ => fnvByte h 0x23
  | .string _ => fnvByte h 0x22

private def resultDigest (doc : Bytes) (r : ParseResult) : UInt64 :=
  let h0 := fnvBytes seed doc
  match r with
  | .ok t => t.tokens.foldl tokenDigest (fnvByte h0 0x01)
  | .error e => fnvBytes (fnvByte h0 0x00) (repr e).pretty.toUTF8

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

/-! ### Timing -/

/-- One timed region: the call and the token spine's length. -/
private def timed (f : Bytes → ParseResult) (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := f doc
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def percentile (sorted : Array Nat) (p : Nat) : Nat :=
  if sorted.isEmpty then 0
  else sorted[(p * (sorted.size - 1)) / 100]!

private def emit (arm : String) (doc : Bytes) (reps : Nat) (times : Array Nat)
    (acc : Nat) (r : ParseResult) (artifact : String) : IO Unit := do
  let sorted := times.qsort (· < ·)
  let med := percentile sorted 50
  let p25 := percentile sorted 25
  let p75 := percentile sorted 75
  let lo := if sorted.isEmpty then 0 else sorted[0]!
  let hi := if sorted.isEmpty then 0 else sorted[sorted.size - 1]!
  let n := match r with
    | .ok t => t.tokens.length
    | .error _ => 0
  IO.println s!"arm={arm} bytes={doc.length} reps={reps} artifact_sha256={artifact} limits=default median_ns={med} p25_ns={p25} p75_ns={p75} min_ns={lo} max_ns={hi} spread_ns={hi - lo} ns_per_byte={med.toFloat / doc.length.toFloat} tokens={n} acc={acc} doc_fnv={hex (fnvBytes seed doc)} out_fnv={hex (resultDigest doc r)} times_ns={times.toList}"

/-- One-argument wrappers, so every arm enters the timer the same way: a local
definition applied to the document, not a partially applied imported constant. -/
def treeArm (bs : Bytes) : ParseResult := treeParse Limits.default bs
def entryArm (bs : Bytes) : ParseResult := parseBytes Limits.default bs

private def runRow (artifact : String) (reps : Nat) (armOnly : Option String)
    (name : String) (doc : Bytes) : IO Unit := do
  let want (a : String) : Bool := match armOnly with | none => true | some b => a == b
  let arms : List (String × (Bytes → ParseResult)) :=
    [("tree", treeArm), ("entry", entryArm)]
  for (a, f) in arms do if want a then let _ := f doc; pure ()
  for (a, f) in arms do
    if want a then
      let mut ts : Array Nat := #[]
      let mut acc : Nat := 0
      for _ in List.range reps do
        let (t, n) ← timed f doc
        ts := ts.push t; acc := acc + n
      emit a doc reps ts acc (f doc) artifact

structure Config where
  reps : Nat := 9
  artifact : String := "unrecorded"
  only : Option String := none
  arm : Option String := none

private def parseArgs (c : Config) : List String → Config
  | [] => c
  | "--reps" :: n :: rest => parseArgs { c with reps := n.toNat! } rest
  | "--artifact" :: a :: rest => parseArgs { c with artifact := a } rest
  | "--scenario" :: s :: rest => parseArgs { c with only := some s } rest
  | "--arm" :: a :: rest => parseArgs { c with arm := some a } rest
  | _ :: rest => parseArgs c rest
termination_by l => l.length

def main (args : List String) : IO Unit := do
  let c := parseArgs {} args
  IO.println s!"documents={corpus.length} entry=parseBytes"
  for (name, doc) in corpus do
    match c.only with
    | some s => if s == name then runRow c.artifact c.reps c.arm name doc
    | none => runRow c.artifact c.reps c.arm name doc

end LeanLLVM.JSON.Bench

def main (args : List String) : IO Unit := LeanLLVM.JSON.Bench.main args
