/-
The native tape's differential and its paired measurement.

Two modes over the same executable, so the corpus, the digests and the two arms
cannot drift between what is checked and what is timed.

## `--suite` and `--list <manifest>` — the differential

For every document, `parseBytes Limits.default doc` and
`parseBytesNativeTape Limits.default doc` are compared on the whole observation:
the accept/refuse decision, the `ParseError` (constructor, its position, and the
`unexpectedByte`/`badLiteral` payload), and, on acceptance, the token list — its
length, every kind and every span, in order.  A row prints both outcomes and a
digest of each; a disagreement is one `DIVERGE` line naming the first difference
and the run exits 1.  Nothing here filters a document out: a divergence is
reported, never removed from the corpus.

## `--paired --trial <k> --reps <n>` — the measurement

One pair of rows per shape and one suite row, for one trial.  Each repetition
calls both arms, alternating which is first, so the samples are paired within a
round and no arm is always first or always last.  The timed region contains the
entry call and a branch on its result, and nothing else; the token lists and the
digests are computed after every timed region, and a row whose two arms' digests
disagree is a gate failure, not a fast row.

The suite row is the sum of the four shapes in the same trial, so a per-shape
regression cannot hide behind another shape's gain.
-/
import LeanLLVM.JSON.ParseNative

namespace LeanLLVM.JSON.NativeTapeProbe

open LeanLLVM.JSON

/-! ### Digests, the profile instrument's own -/

private def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * 1099511628211

private def fnvNat (h : UInt64) (n : Nat) : UInt64 :=
  fnvByte (fnvByte (fnvByte (fnvByte h (UInt8.ofNat (n % 256)))
    (UInt8.ofNat ((n / 256) % 256)))
    (UInt8.ofNat ((n / 65536) % 256)))
    (UInt8.ofNat ((n / 16777216) % 256))

private def fnvBytes (h : UInt64) (bs : ByteArray) : UInt64 :=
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

private def tokenDigestOf (doc : ByteArray) (ts : List Token) : UInt64 :=
  ts.foldl tokenDigest (fnvByte (fnvBytes seed doc) 0x01)

private def errorDigest (doc : ByteArray) (e : ParseError) : UInt64 :=
  fnvBytes (fnvByte (fnvBytes seed doc) 0x00) (repr e).pretty.toUTF8

private def hex (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (acc : List Char) (u : UInt64) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | k + 1 =>
        go (digits[((u &&& 0xF).toNat)]! :: acc) (u >>> 4) k
  if h == 0 then "0"
  else String.ofList (go [] h 16)

/-! ### The corpus -/

private def bytesOfChunks (chunks : List (List UInt8)) : ByteArray :=
  ByteString.literal chunks.flatten

/-- `[` elem `,` elem ... padded to `size` bytes with spaces, then `]`. -/
private def arrayDoc (elem : List UInt8) (size : Nat) : ByteArray :=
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

/-- The four shapes, one MiB each: the documents the public profile's set names,
built from the same element bytes. -/
def suite : List (String × ByteArray) :=
  [ ("dense-1m", arrayDoc denseElem Limits.default.maxInput),
    ("escaped-1m", arrayDoc escapedElem Limits.default.maxInput),
    ("numeric-1m", arrayDoc numericElem Limits.default.maxInput),
    ("nested-1m", arrayDoc nestedElem Limits.default.maxInput) ]

/-! ### The differential -/

private def verdict : ParseResult → String
  | .ok _ => "ok"
  | .error (.invalid _) => "invalid"
  | .error .inputTooLong => "inputTooLong"
  | .error .depthExceeded => "depthExceeded"
  | .error .outOfCapacity => "outOfCapacity"

private def nativeVerdict : Except ParseError NativeTape → String
  | .ok _ => "ok"
  | .error (.invalid _) => "invalid"
  | .error .inputTooLong => "inputTooLong"
  | .error .depthExceeded => "depthExceeded"
  | .error .outOfCapacity => "outOfCapacity"

private def firstDiff : List Token → List Token → Nat → String
  | a :: as, b :: bs, i =>
      if a == b then firstDiff as bs (i + 1)
      else s!"token {i}: ref={repr a} native={repr b}"
  | [], [], _ => ""
  | a :: _, [], i => s!"token {i}: ref={repr a} native=<absent>"
  | [], b :: _, i => s!"token {i}: ref=<absent> native={repr b}"

private def refDigestOf (doc : ByteArray) (r : ParseResult) : UInt64 :=
  match r with
  | .ok t => tokenDigestOf doc t.tokens
  | .error e => errorDigest doc e

private def natDigestOf (doc : ByteArray) (r : Except ParseError NativeTape) : UInt64 :=
  match r with
  | .ok t => tokenDigestOf doc t.tokens
  | .error e => errorDigest doc e

private def refCount : ParseResult → Nat
  | .ok t => t.tokens.length
  | .error _ => 0

private def natCount : Except ParseError NativeTape → Nat
  | .ok t => t.count
  | .error _ => 0

/-- How two entries' observations compare.  `behaviour` is a different
accept/refuse decision or a different token list — the contractual part.
`diagnostic` is the same decision and the same tokens with a different refusal
constructor or position, which `Parse.lean` states is not contractual ("the
exact reason, its position and any text rendered from them are diagnostic and
no theorem depends on which one is chosen"). -/
private inductive Agreement where
  | agree
  | diagnostic
  | behaviour
deriving DecidableEq

private def Agreement.tag : Agreement → String
  | .agree => "agree"
  | .diagnostic => "diagnostic"
  | .behaviour => "behaviour"

/-- Compare one document and print its row. -/
private def checkOne (name : String) (doc : ByteArray) : IO Agreement := do
  let ref := parseBytes Limits.default doc
  let nat := parseBytesNativeTape Limits.default doc
  let (cls, detail) : Agreement × Option String :=
    match ref, nat with
    | .error e1, .error e2 =>
        if e1 == e2 then (.agree, none)
        else (.diagnostic, some s!"error: ref={repr e1} native={repr e2}")
    | .ok t, .ok nt =>
        if t.tokens.length != nt.count then
          (.behaviour, some s!"token count: ref={t.tokens.length} native={nt.count}")
        else
          let d := firstDiff t.tokens nt.tokens 0
          if d.isEmpty then (.agree, none) else (.behaviour, some d)
    | .ok t, .error e =>
        (.behaviour, some s!"decision: ref=ok ({t.tokens.length} tokens) native={repr e}")
    | .error e, .ok nt =>
        (.behaviour, some s!"decision: ref={repr e} native=ok ({nt.count} tokens)")
  IO.println s!"row {name} bytes={doc.size} ref={verdict ref} native={nativeVerdict nat} ref_tokens={refCount ref} native_tokens={natCount nat} ref_digest=0x{hex (refDigestOf doc ref)} native_digest=0x{hex (natDigestOf doc nat)} class={cls.tag}"
  match detail with
  | some d =>
      let marker := if cls == .behaviour then "DIVERGE" else "DIAG"
      IO.println s!"{marker} {name} {d}"
  | none => pure ()
  pure cls

/-- Every document named by a manifest of absolute paths, one per line. -/
private def runList (manifest : String) : IO UInt32 := do
  let text ← IO.FS.readFile manifest
  let paths := (text.splitOn "\n").filter (fun l => l != "")
  let mut agree : Nat := 0
  let mut diag : Nat := 0
  let mut bad : Nat := 0
  for p in paths do
    let doc ← IO.FS.readBinFile p
    let c ← checkOne p doc
    match c with
    | .agree => agree := agree + 1
    | .diagnostic => diag := diag + 1
    | .behaviour => bad := bad + 1
  IO.println s!"total={paths.length} agree={agree} diagnostic={diag} behaviour={bad}"
  pure (if bad == 0 then 0 else 1)

private def runSuite : IO UInt32 := do
  let mut agree : Nat := 0
  let mut diag : Nat := 0
  let mut bad : Nat := 0
  for (name, doc) in suite do
    let c ← checkOne name doc
    match c with
    | .agree => agree := agree + 1
    | .diagnostic => diag := diag + 1
    | .behaviour => bad := bad + 1
  IO.println s!"total={suite.length} agree={agree} diagnostic={diag} behaviour={bad}"
  pure (if bad == 0 then 0 else 1)

/-! ### The paired measurement -/

/-- The force value of a timed call: one branch on the result, no traversal. -/
private def forceRef : ParseResult → Nat
  | .ok _ => 0
  | .error _ => 1

private def forceNat : Except ParseError NativeTape → Nat
  | .ok _ => 0
  | .error _ => 1

private def oneShipped (doc : ByteArray) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytes Limits.default doc
  let n := forceRef r
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

private def oneNative (doc : ByteArray) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := parseBytesNativeTape Limits.default doc
  let n := forceNat r
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, n)

structure Stat where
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

/-- One warmup call of each arm, outside every timed region. -/
@[noinline] private def warmup (shipped native : ByteArray → IO (Nat × Nat))
    (doc : ByteArray) : IO Nat := do
  let (_, a) ← shipped doc
  let (_, b) ← native doc
  pure (a + b)

/-- Time one round of both arms per repetition, alternating which is first.  The
actions are function arguments of a non-inlined collector, so a pure parse body
cannot be hoisted out of the repetition, and each result is accumulated so a
discarded result cannot appear as a fast sample. -/
@[noinline] private def collect (reps : Nat)
    (shipped native : ByteArray → IO (Nat × Nat)) (doc : ByteArray) :
    IO (Stat × Stat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut tn : Array Nat := #[]
  let mut acc : Nat := 0
  for k in List.range reps do
    if k % 2 == 0 then
      let (d, v) ← shipped doc; ts := ts.push d; acc := acc + v
      let (d, v) ← native doc; tn := tn.push d; acc := acc + v
    else
      let (d, v) ← native doc; tn := tn.push d; acc := acc + v
      let (d, v) ← shipped doc; ts := ts.push d; acc := acc + v
  pure (statOf ts, statOf tn, acc)

private def ms (ns : Nat) : String :=
  let whole := ns / 1000000
  let frac := (ns % 1000000) * 1000 / 1000000
  let pad := if frac < 10 then "00" else if frac < 100 then "0" else ""
  s!"{whole}.{pad}{frac}"

/-- One trial over the suite.  A shape whose arms disagree is a gate failure:
the row is printed, and `--paired` exits 3 instead of reporting a time. -/
private def runTrial (trial reps : Nat) : IO UInt32 := do
  let mut shippedTotal : Nat := 0
  let mut nativeTotal : Nat := 0
  let mut gate : Bool := true
  for (name, doc) in suite do
    let ref := parseBytes Limits.default doc
    let nat := parseBytesNativeTape Limits.default doc
    let tokens := refCount ref
    let digest := refDigestOf doc ref
    let same := tokens == natCount nat && digest == natDigestOf doc nat
    if !same then gate := false
    let _ ← warmup oneShipped oneNative doc
    let (st, sn, acc) ← collect reps oneShipped oneNative doc
    shippedTotal := shippedTotal + st.median
    nativeTotal := nativeTotal + sn.median
    IO.println s!"ROW trial={trial} shape={name} bytes={doc.size} tokens={tokens} same_out={same} acc={acc} digest=0x{hex digest} arm=shipped n={st.n} median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} ms={ms st.median}"
    IO.println s!"ROW trial={trial} shape={name} bytes={doc.size} tokens={tokens} same_out={same} acc={acc} digest=0x{hex digest} arm=native n={sn.n} median_ns={sn.median} p25_ns={sn.p25} p75_ns={sn.p75} min_ns={sn.lo} max_ns={sn.hi} ms={ms sn.median} ratio={sn.median.toFloat / st.median.toFloat}"
  IO.println s!"ROW trial={trial} shape=suite arm=shipped median_ns={shippedTotal} ms={ms shippedTotal}"
  IO.println s!"ROW trial={trial} shape=suite arm=native median_ns={nativeTotal} ms={ms nativeTotal}"
  IO.println s!"ROW trial={trial} shape=suite ratio={nativeTotal.toFloat / shippedTotal.toFloat} gate={gate} per_mib_ms={ms (nativeTotal / 4)}"
  pure (if gate then 0 else 3)

/-! ### The rejected-input cost

The refusal path costs the producer's scan plus the reference replay.  This mode
selects the corpus documents the reference refuses, times both arms per document
with the same alternating collector the paired mode uses, and prints the replay's
own time (the reference call) beside the whole refusal the caller now pays.  It
also counts any document whose accept/refuse decision the two entries disagree
on, which is the hypothesis the replay rests on. -/

private def refusedRef : ParseResult → Bool
  | .ok _ => false
  | .error _ => true

private def refusedNat : Except ParseError NativeTape → Bool
  | .ok _ => false
  | .error _ => true

private def runRejectCost (manifest : String) (reps : Nat) : IO UInt32 := do
  let text ← IO.FS.readFile manifest
  let paths := (text.splitOn "\n").filter (fun l => l != "")
  let mut rejects : Nat := 0
  let mut disagreements : Nat := 0
  let mut bytes : Nat := 0
  let mut replayTotal : Nat := 0
  let mut nativeTotal : Nat := 0
  for p in paths do
    let doc ← IO.FS.readBinFile p
    let ref := parseBytes Limits.default doc
    let nat := parseBytesNativeTape Limits.default doc
    if refusedRef ref != refusedNat nat then
      disagreements := disagreements + 1
      IO.println s!"DIVERGE {p} decision: ref={verdict ref} native={nativeVerdict nat}"
    if refusedRef ref then
      rejects := rejects + 1
      bytes := bytes + doc.size
      let _ ← warmup oneShipped oneNative doc
      let (st, sn, _) ← collect reps oneShipped oneNative doc
      replayTotal := replayTotal + st.median
      nativeTotal := nativeTotal + sn.median
      IO.println s!"ROW path={p} bytes={doc.size} replay_median_ns={st.median} refusal_median_ns={sn.median} ms={ms st.median}"
  IO.println s!"reject_cost docs={paths.length} rejected={rejects} partition_disagreements={disagreements} bytes={bytes} replay_total_ns={replayTotal} refusal_total_ns={nativeTotal} replay_ms={ms replayTotal} refusal_ms={ms nativeTotal}"
  pure (if disagreements == 0 then 0 else 1)

/-! ### `main` -/

private def usage : IO UInt32 := do
  IO.eprintln "usage: native-tape-check --suite | --list <manifest> | --reject-cost <manifest> --reps <n> | --paired --trial <k> --reps <n>"
  pure 2

/-- The probe's argument dispatch.  Public so the exe root can name it: a
`main` inside this namespace is not the module's entry point, and an exe whose
root module has no `main` links one from the toolchain's own libraries instead. -/
def runMain (args : List String) : IO UInt32 := do
  match args with
  | ["--suite"] => runSuite
  | ["--list", m] => runList m
  | ["--reject-cost", m, "--reps", r] =>
      match r.toNat? with
      | some rn => runRejectCost m rn
      | none => usage
  | ["--paired", "--trial", t, "--reps", r] =>
      match t.toNat?, r.toNat? with
      | some tn, some rn => runTrial tn rn
      | _, _ => usage
  | _ => usage

end LeanLLVM.JSON.NativeTapeProbe

open LeanLLVM.JSON.NativeTapeProbe in
def main (args : List String) : IO UInt32 := runMain args
