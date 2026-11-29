/-
The native entry against the scalar entry, paired on the same documents.

One row is one document, timed in a round that calls three entries in a rotated
order, so no entry is always first or always last:

  scalar     `parseBytes Limits.default doc`            the released entry,
             compiled through `parseBytesRev` (value-free, reverse accumulator);
  op-scalar  `parseBytes_op SkipOp.scalar Limits.default doc`
             the `SkipOp` descent at the scalar skip: the reference descent,
             which still builds the `Value` tree it discards, so it is the
             control for the operation interface and for the kernel within that
             descent, not a copy of the released implementation;
  native     `parseBytesNative Limits.default doc`
             `parseBytes_op maskSkipSelectedOp`, the same reference descent at
             the mask operation.

The rotation inside one round makes the samples paired: the `k`-th sample of
each is taken in the same round, at the same document and the same process
state, with the position rotated by `k mod 3`.  The three entries return the
same tokens on every document — `parseBytesNative_eq` proves it, and the row's
`out_fnv` values are the empirical check — so a time difference is the
implementation's, not the output's.

**Read `native` against `op-scalar`, not against `scalar`, for the kernel's own
effect.**  The two `parseBytes_op` arms differ only in the whitespace operation,
so `native − op-scalar` is the skip substitution and nothing else.  `scalar` is
the released implementation, which is a different descent: it builds no `Value`
tree and accumulates tokens in reverse, so `native − scalar` carries both the
descent difference and the kernel, and it is not a native-skip effect.  The
instrument prints all three medians and both differences so the two terms can be
read apart; the paired row's `delta_ns`/`delta_pct` is `native − scalar` and is
labelled as such, and `kernel_delta_ns`/`kernel_delta_pct` is
`native − op-scalar`.

A like-for-like test of the native skip on the *released* descent needs that
descent at the `SkipOp` interface, which this tree does not have; the release
selection is proved at the reference descent (`SkipOp.lean`).  Until it does,
the kernel term below is measured on the reference descent, and the released
entry's possible gain is bounded by its own whitespace share, not by these rows.

The harness is the corrected one: an `IO` action per repetition bracketed by
`IO.monoNanosNow`, the force value bound before the second clock read, every
timed action passed to a `@[noinline]` collector as a function argument so no
pure parse can be floated out of the loop, and the digest parses run only after
all timed regions, so no earlier tape is live across a timed parse.  The row
reads the adapter's counters around the warmup and around the timed round.  The
executable links the release adapter, which carries no counters: the row's
`counters_compiled=0` and its zero counter fields are the build configuration,
not evidence that the skip did not run.  The counted configuration, and the
per-scenario block counts that certify the skip path, are
`leanllvm-json-public-native-bench`'s rows under the same gate.

`docs/json-public-profile.md` measures the scalar entry's phases and the
whitespace scan's upper bound.  This instrument's job is narrower: whether the
native selection changes the entry's time at all, and by how much against that
bound.
-/
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.PublicNative

namespace LeanLLVM.JSON.NativePaired

open LeanLLVM.JSON

/-! ### Corpus, byte-identical to `PublicNativeBench`'s -/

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

/-! ### Digests, the profile instrument's own -/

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

/-- The profile instrument's `tokenDigestOf`, kept identical so a row's
`out_fnv` is comparable with `docs/json-public-profile.md`'s. -/
def tokenDigestOf (doc : Bytes) (ts : List Token) : UInt64 :=
  ts.foldl tokenDigest (fnvByte (fnvBytes seed doc) 0x01)

def refDigest (doc : Bytes) (r : ParseResult) : UInt64 :=
  match r with
  | .ok t => tokenDigestOf doc t.tokens
  | .error e => fnvBytes (fnvByte (fnvBytes seed doc) 0x00) (repr e).pretty.toUTF8

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

/-! ### The three timed actions -/

private def tokenCount : ParseResult → Nat
  | .ok t => t.tokens.length
  | .error _ => 0

private def oneScalar (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default doc
  let n := tokenCount r
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneOpScalar (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes_op SkipOp.scalar Limits.default doc
  let n := tokenCount r
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneNative (doc : Bytes) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytesNative Limits.default doc
  let n := tokenCount r
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

/-! ### Statistics and counters -/

private structure Stat where
  n : Nat
  median : Nat
  p25 : Nat
  p75 : Nat
  lo : Nat
  hi : Nat

private def percentile (sorted : Array Nat) (p : Nat) : Nat :=
  if sorted.isEmpty then 0
  else sorted[(p * (sorted.size - 1)) / 100]!

private def statOf (times : Array Nat) : Stat :=
  let sorted := times.qsort (· < ·)
  if sorted.isEmpty then
    { n := 0, median := 0, p25 := 0, p75 := 0, lo := 0, hi := 0 }
  else
    { n := times.size
      median := percentile sorted 50
      p25 := percentile sorted 25
      p75 := percentile sorted 75
      lo := sorted[0]!
      hi := sorted[sorted.size - 1]! }

private structure Counters where
  entries : Nat
  blocks : Nat
  scalar : Nat

private def readCounters : IO Counters := do
  pure { entries := (← maskSkipCalls), blocks := (← maskKernelBlocks),
         scalar := (← maskScalarEntries) }

/-- One warmup call of each entry.  Separate from the timed round so the counts
the warmup accumulates are readable in the row. -/
@[noinline] private def warmupPaired
    (scalar opScalar native : Bytes → IO (Nat × Nat)) (doc : Bytes) : IO Nat := do
  let (_, w0) ← scalar doc
  let (_, w1) ← opScalar doc
  let (_, w2) ← native doc
  pure (w0 + w1 + w2)

/-- Time one round of the three entries per repetition, rotating which goes
first, second and third, so no entry is always first or always last.  The
actions are function arguments of a non-inlined collector, so a pure parse body
cannot be hoisted out of the repetition, and each result's token count is summed
into `acc` so a discarded result cannot appear as a fast sample. -/
@[noinline] private def collectPaired (reps : Nat)
    (scalar opScalar native : Bytes → IO (Nat × Nat)) (doc : Bytes) :
    IO (Stat × Stat × Stat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut to : Array Nat := #[]
  let mut tn : Array Nat := #[]
  let mut acc : Nat := 0
  for k in List.range reps do
    let r := k % 3
    if r == 0 then
      let (d, v) ← scalar doc; ts := ts.push d; acc := acc + v
      let (d, v) ← opScalar doc; to := to.push d; acc := acc + v
      let (d, v) ← native doc; tn := tn.push d; acc := acc + v
    else if r == 1 then
      let (d, v) ← opScalar doc; to := to.push d; acc := acc + v
      let (d, v) ← native doc; tn := tn.push d; acc := acc + v
      let (d, v) ← scalar doc; ts := ts.push d; acc := acc + v
    else
      let (d, v) ← native doc; tn := tn.push d; acc := acc + v
      let (d, v) ← scalar doc; ts := ts.push d; acc := acc + v
      let (d, v) ← opScalar doc; to := to.push d; acc := acc + v
  pure (statOf ts, statOf to, statOf tn, acc)

private def statFields (pre : String) (st : Stat) : String :=
  s!"{pre}n={st.n} {pre}median_ns={st.median} {pre}p25_ns={st.p25} {pre}p75_ns={st.p75} {pre}min_ns={st.lo} {pre}max_ns={st.hi} {pre}spread_ns={st.hi - st.lo}"

private def counterFields (pre : String) (c : Counters) : String :=
  s!"{pre}_native_calls={c.entries} {pre}_kernel_blocks={c.blocks} {pre}_scalar_entries={c.scalar}"

/-- One document's row.  Returns `true` when the native and scalar results'
digests agree; `main` exits nonzero otherwise rather than reporting a fast row
for a changed output. -/
private def runRow (artifact : String) (reps : Nat) (name : String)
    (doc : Bytes) : IO Bool := do
  let present ← maskCountersCompiled
  let c0 ← readCounters
  let warmAcc ← warmupPaired oneScalar oneOpScalar oneNative doc
  let c1 ← readCounters
  let (scalarStat, opScalarStat, nativeStat, acc) ←
    collectPaired reps oneScalar oneOpScalar oneNative doc
  let c2 ← readCounters
  -- Only now, after every timed region, are results bound: no tape is live
  -- across a timed parse.
  let rScalar := parseBytes Limits.default doc
  let rOpScalar := parseBytes_op SkipOp.scalar Limits.default doc
  let rNative := parseBytesNative Limits.default doc
  let scalarFnv := hex (refDigest doc rScalar)
  let opScalarFnv := hex (refDigest doc rOpScalar)
  let nativeFnv := hex (refDigest doc rNative)
  let nScalar := tokenCount rScalar
  let nNative := tokenCount rNative
  let matchFlag := nativeFnv == scalarFnv && nNative == nScalar
  let nn := nativeStat.median
  let ss := scalarStat.median
  let os := opScalarStat.median
  let deltaNs : Int := (nn : Int) - (ss : Int)
  let deltaPct :=
    if ss == 0 then 0.0 else (nn.toFloat - ss.toFloat) * 100.0 / ss.toFloat
  let kernelDeltaNs : Int := (nn : Int) - (os : Int)
  let kernelDeltaPct :=
    if os == 0 then 0.0 else (nn.toFloat - os.toFloat) * 100.0 / os.toFloat
  let docFnv := hex (fnvBytes seed doc)
  IO.println s!"scenario={name} bytes={doc.length} tokens={nScalar} artifact_sha256={artifact} reps={reps} doc_fnv={docFnv} counters_compiled={present} out_fnv={nativeFnv} scalar_fnv={scalarFnv} op_scalar_fnv={opScalarFnv} out_match={if matchFlag then 1 else 0} tokens_match={if nNative == nScalar then 1 else 0} acc_mod={(acc + warmAcc) % 1000} delta_ns={deltaNs} delta_pct={deltaPct} kernel_delta_ns={kernelDeltaNs} kernel_delta_pct={kernelDeltaPct} {statFields "scalar_" scalarStat} {statFields "op_scalar_" opScalarStat} {statFields "native_" nativeStat} {counterFields "warmup" { entries := c1.entries - c0.entries, blocks := c1.blocks - c0.blocks, scalar := c1.scalar - c0.scalar }} {counterFields "reps" { entries := c2.entries - c1.entries, blocks := c2.blocks - c1.blocks, scalar := c2.scalar - c1.scalar }}"
  pure matchFlag

end LeanLLVM.JSON.NativePaired

open LeanLLVM.JSON
open LeanLLVM.JSON.NativePaired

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
  IO.println s!"entry=parseBytesNative_pair=parseBytes limits=default maxInput={Limits.default.maxInput} maxDepth={Limits.default.maxDepth} maxTokens={Limits.default.maxTokens} artifact_sha256={c.artifact} reps={c.reps} nativeSkipMinInput={nativeSkipMinInput}"
  let mut total := 0
  let mut mismatches := 0
  for entry in corpus do
    let (name, doc) := entry
    let selected := match c.only with
      | some s => s == name
      | none => true
    if selected then
      let ok ← LeanLLVM.JSON.NativePaired.runRow c.artifact c.reps name doc
      if ok then pure () else mismatches := mismatches + 1
      total := total + 1
  IO.println s!"rows={total} output_mismatches={mismatches}"
  if mismatches != 0 then
    IO.Process.exit 1
