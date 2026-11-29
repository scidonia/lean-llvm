/-
The public entry with the mask operation selected, measured and counted.

One row is a document and one call, `parseBytes_op maskSkipSelectedOp

    Limits.default doc`.  Beside the per-repetition times the row carries:

* `out_fnv` and `scalar_fnv` — the native result's digest and the scalar
  `parseBytes` result's digest over the same bytes.  A row whose parse is
  correct has `out_match=1`; a mismatch is the artefact's, and `main` exits
  nonzero rather than printing a fast row for it.
* `native_calls_warmup`, `kernel_blocks_warmup`, `scalar_entries_warmup` — the
  linked adapter's own counters over one warmup parse, which is the evidence
  that an eligible input's skip executed the stage-1 mask unit and a short
  input's did not.
* the same three counters over the timed repetitions, so the timed region is
  known to have run the code the warmup counted.
* `counters_compiled` — `1` for this executable, which links the counted
  adapter object; the timing executable links the release one and reports `0`.
  The field makes the counter configuration an assertion rather than an
  inference from a zero.

The ineligible rows are the small documents and any document below
`nativeSkipMinInput` bytes: they take the scalar skip and report zero blocks.
The eligible rows are the 1 MiB documents with long whitespace runs (and the
4 KiB boundary row); their `kernel_blocks_warmup` is positive.
-/
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.SkipOp
import LeanLLVM.JSON.SkipNative

namespace LeanLLVM.JSON.NativeBench

open LeanLLVM.JSON

/-! ### Corpus -/

private def bytesOfChunks (chunks : List (List UInt8)) : Bytes :=
  ByteString.literal chunks.flatten

private def bytesOfString (s : String) : Bytes := s.toUTF8

/-- An array document of exactly `size` bytes whose elements are `elem`, with the
slack before the closing bracket filled by spaces. -/
private def arrayDoc (elem : List UInt8) (size : Nat) : Bytes :=
  let per := elem.length + 1
  let k := (size - 1) / per
  let pad := size - (k * per + 1)
  let body := (List.replicate (k - 1) (elem ++ [0x2C])).flatten ++ elem ++
    List.replicate pad 0x20
  bytesOfChunks [[0x5B], body, [0x5D]]

/-- `[` followed by `size - 3` spaces, then `1]`: a valid document whose first
skip crosses every pad byte, so the mask kernel classifies `(size - 3) / 64`
blocks. -/
private def spacesDoc (size : Nat) : Bytes :=
  bytesOfChunks [[0x5B], List.replicate (size - 3) 0x20, [0x31, 0x5D]]

private def denseElem : List UInt8 :=
  "{\"id\":123,\"ok\":true,\"n\":null}".toUTF8.toList

private def escapedElem : List UInt8 :=
  "\"a\\u00E9\\n\\t\\\"\\\\b\"".toUTF8.toList

private def numericElem : List UInt8 :=
  "-12345678901234567890.5e-12".toUTF8.toList

private def nestedElem : List UInt8 :=
  List.replicate 64 0x5B ++ [0x30] ++ List.replicate 64 0x5D

/-- The measured documents: the four 1 MiB shapes, the small-input corpus, and
the whitespace rows that make the skip's block path reachable.  `spaces-1m` is
one byte below the input limit only because the limit is the input's own; both
`spaces-1m` and `spaces-4k` are inside `Limits.default`. -/
def corpus : List (String × Bytes) :=
  [ ("small-number", bytesOfString "0"),
    ("small-array", bytesOfString "[1,2,3]"),
    ("small-object", bytesOfString "{\"a\":true}"),
    ("spaces-1k", spacesDoc 1024),
    ("spaces-4k", spacesDoc 4096),
    ("small-1k-dense", arrayDoc denseElem 1024),
    ("spaces-1m", spacesDoc Limits.default.maxInput),
    ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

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

/-! ### Timing and counters -/

private def parseNative (l : Limits) (bs : Bytes) : ParseResult :=
  parseBytes_op maskSkipSelectedOp l bs

private def tokenCount : ParseResult → Nat
  | .ok t => t.tokens.length
  | .error _ => 0

private def oneRep (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseNative Limits.default doc
  let n := tokenCount r
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def percentile (sorted : Array Nat) (p : Nat) : Nat :=
  if sorted.isEmpty then 0
  else sorted[(p * (sorted.size - 1)) / 100]!

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

private structure Counters where
  entries : Nat
  blocks : Nat
  scalar : Nat
deriving Repr

private def readCounters : IO Counters := do
  pure { entries := (← maskSkipCalls), blocks := (← maskKernelBlocks),
         scalar := (← maskScalarEntries) }

/-- Run one document's row.  Returns the number of output mismatches, so
`main` can fail the process rather than report a row whose parse differs from
the scalar entry's. -/
private def runRow (artifact : String) (reps : Nat) (name : String) (doc : Bytes) :
    IO Nat := do
  let present ← maskCountersCompiled
  let c0 ← readCounters
  -- Warmup: one parse, counted, so the timed repetitions are not the first
  -- evaluation and the counters name the row's own skip.
  let warm := tokenCount (parseNative Limits.default doc)
  let _ := warm
  let c1 ← readCounters
  let mut times : Array Nat := #[]
  let mut acc : Nat := 0
  for _ in List.range reps do
    let (dt, n) ← oneRep doc
    times := times.push dt
    acc := acc + n
  let c2 ← readCounters
  let rNative := parseNative Limits.default doc
  let rScalar := parseBytes Limits.default doc
  let outFnv := hex (resultDigest doc rNative)
  let scalarFnv := hex (resultDigest doc rScalar)
  let matchFlag := if outFnv == scalarFnv then 1 else 0
  let tokensPerParse := tokenCount rNative
  let sorted := times.qsort (· < ·)
  let med := percentile sorted 50
  let p25 := percentile sorted 25
  let p75 := percentile sorted 75
  let lo := if sorted.isEmpty then 0 else sorted[0]!
  let hi := if sorted.isEmpty then 0 else sorted[sorted.size - 1]!
  let perByte := med.toFloat / doc.length.toFloat
  let docFnv := hex (fnvBytes seed doc)
  IO.println s!"scenario={name} bytes={doc.length} tokens_per_parse={tokensPerParse} reps={reps} artifact_sha256={artifact} limits=default counters_compiled={present} median_ns={med} p25_ns={p25} p75_ns={p75} min_ns={lo} max_ns={hi} spread_ns={hi - lo} ns_per_byte={perByte} doc_fnv={docFnv} out_fnv={outFnv} scalar_fnv={scalarFnv} out_match={matchFlag} native_calls_warmup={c1.entries - c0.entries} kernel_blocks_warmup={c1.blocks - c0.blocks} scalar_entries_warmup={c1.scalar - c0.scalar} native_calls_reps={c2.entries - c1.entries} kernel_blocks_reps={c2.blocks - c1.blocks} scalar_entries_reps={c2.scalar - c1.scalar} times_ns={times.toList}"
  pure (if matchFlag == 1 then 0 else 1)

end LeanLLVM.JSON.NativeBench

open LeanLLVM.JSON

structure Config where
  reps : Nat := 9
  artifact : String := "unrecorded"
  only : Option String := none

private def parseArgs (c : Config) : List String → Config
  | [] => c
  | "--reps" :: n :: rest => parseArgs { c with reps := n.toNat! } rest
  | "--artifact" :: a :: rest => parseArgs { c with artifact := a } rest
  | "--scenario" :: s :: rest => parseArgs { c with only := some s } rest
  | _ :: rest => parseArgs c rest
termination_by l => l.length

def main (args : List String) : IO Unit := do
  let c := parseArgs {} args
  IO.println s!"entry=parseBytesNative limits=default maxInput={Limits.default.maxInput} maxDepth={Limits.default.maxDepth} maxTokens={Limits.default.maxTokens} artifact_sha256={c.artifact} reps={c.reps} nativeSkipMinInput={nativeSkipMinInput}"
  let mut total := 0
  let mut mismatches := 0
  for entry in LeanLLVM.JSON.NativeBench.corpus do
    let (name, doc) := entry
    let selected := match c.only with
      | some s => s == name
      | none => true
    if selected then
      mismatches := mismatches + (← LeanLLVM.JSON.NativeBench.runRow c.artifact c.reps name doc)
      total := total + 1
  IO.println s!"rows={total} output_mismatches={mismatches}"
  if mismatches != 0 then
    IO.Process.exit 1
