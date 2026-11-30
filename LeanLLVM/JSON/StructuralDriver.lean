/-
The shared driver for the competitive structural benchmark.

One arm is a pair of untimed cores plus a freshness observable:

* `summaryCore doc` validates the document and returns its structural summary;
* `parseOnlyCore doc` validates it and returns the size of the validated
  representation, without folding it;
* `freshAddr doc` returns the address of the representation a call allocates,
  which the no-reuse check compares across two identical calls.

The driver times a `@[noinline]` wrapper around each core, passing the wrapper as
a function argument to a non-inlined collector so the call cannot be hoisted out
of the repetition.  Every timed sample's result is consumed: the collector sums
the counts and keeps the last summary, and the row prints both.  Expected counts
and digests come from `StructuralSummary.expectedSummary` (the reference parser)
and, when given, from the independent oracle file, and are computed before any
clock is read.

Rows are split into parse-plus-fold, parse-only, small-document batches and
refusal rows.  The held-out set is the primary population; the four one-MiB
shapes and the small documents are reported separately and never averaged into
it.
-/
import LeanLLVM.JSON.StructuralSummary
import LeanLLVM.JSON.StructuralCorpus

namespace LeanLLVM.JSON.StructuralDriver

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralCorpus

/-! ### The address observable -/

/-- The data address of a `ByteArray`, from `probes/bench/structural_ptr.c`.
Two consecutive calls that each allocate a fresh representation return
different addresses; a reused one does not. -/
@[extern "leanllvm_bench_bytearray_addr"]
opaque byteArrayAddr (b : @& ByteArray) : USize

/-! ### An arm -/

/-- One benchmark arm.  The cores are `IO` so a call is an effect the compiler
cannot remove; they do no clock reads themselves.  `freshAddr` returns the two
addresses of two consecutive calls' representations, with both results still
alive, so a returned address cannot be a freed allocation reused by the next
call.  `expectFresh` is true for an arm whose contract is a fresh owned object;
an arm that deliberately reuses one buffer or returns no object declares the
addresses it does return and sets it false. -/
structure Arm where
  name : String
  reuse : String
  summaryCore : ByteArray → IO (Except String Summary)
  parseOnlyCore : ByteArray → IO (Except String Nat)
  freshAddr : ByteArray → IO (USize × USize)
  expectFresh : Bool := true

/-! ### Statistics -/

structure Stat where
  n : Nat
  median : Nat
  p25 : Nat
  p75 : Nat
  lo : Nat
  hi : Nat
deriving Repr

def percentile (sorted : Array Nat) (p : Nat) : Nat :=
  if sorted.isEmpty then 0
  else sorted[(p * (sorted.size - 1)) / 100]!

def statOf (times : Array Nat) : Stat :=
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

/-! ### Timed collectors -/

/-- One timed summary call: the clock brackets the core, and the result is
returned so the collector consumes it. -/
@[noinline] def timedSummary (core : ByteArray → IO (Except String Summary))
    (doc : ByteArray) : IO (Nat × Except String Summary) := do
  let t0 ← IO.monoNanosNow
  let r ← core doc
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

/-- One timed parse-only call. -/
@[noinline] def timedParseOnly (core : ByteArray → IO (Except String Nat))
    (doc : ByteArray) : IO (Nat × Except String Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← core doc
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

/-- `reps` samples of one summary call.  The `consumed` return value is the sum
of every sample's count; the last summary is returned for the row. -/
@[noinline] def collectSummary
    (act : ByteArray → IO (Nat × Except String Summary)) (reps : Nat)
    (doc : ByteArray) : IO (Array Nat × Option Summary × Nat) := do
  let mut ts : Array Nat := #[]
  let mut last : Option Summary := none
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let (d, r) ← act doc
    ts := ts.push d
    match r with
    | .ok s => last := some s; consumed := consumed + s.count
    | .error _ => consumed := consumed + 1
  pure (ts, last, consumed)

/-- `reps` samples of one parse-only call.  `consumed` is the sum of the force
values. -/
@[noinline] def collectParseOnly
    (act : ByteArray → IO (Nat × Except String Nat)) (reps : Nat)
    (doc : ByteArray) : IO (Array Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let (d, r) ← act doc
    ts := ts.push d
    match r with
    | .ok v => consumed := consumed + v
    | .error _ => consumed := consumed + 1
  pure (ts, consumed)

/-- `reps` batched samples of `batch` summary calls each.  The returned times are
per-sample totals; the caller divides by `batch` for per-call latency. -/
@[noinline] def collectBatchedSummary
    (core : ByteArray → IO (Except String Summary)) (reps batch : Nat)
    (doc : ByteArray) : IO (Array Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let t0 ← IO.monoNanosNow
    let mut j : Nat := 0
    let mut acc : Nat := 0
    while j < batch do
      match ← core doc with
      | .ok s => acc := acc + s.count + s.digest.toNat % 1024
      | .error _ => acc := acc + 1
      j := j + 1
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
    consumed := consumed + acc
  pure (ts, consumed)

/-- The same batching for parse-only rows. -/
@[noinline] def collectBatchedParseOnly
    (core : ByteArray → IO (Except String Nat)) (reps batch : Nat)
    (doc : ByteArray) : IO (Array Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let t0 ← IO.monoNanosNow
    let mut j : Nat := 0
    let mut acc : Nat := 0
    while j < batch do
      match ← core doc with
      | .ok v => acc := acc + v
      | .error _ => acc := acc + 1
      j := j + 1
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
    consumed := consumed + acc
  pure (ts, consumed)

/-! ### The independent-oracle file -/

/-- One expected row: the document's name, byte count, tag count and digest. -/
structure ExpectRow where
  name : String
  bytes : Nat
  count : Nat
  digest : UInt64

def hexDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if 0x30 ≤ n ∧ n ≤ 0x39 then some (n - 0x30)
  else if 0x61 ≤ n ∧ n ≤ 0x66 then some (n - 0x61 + 10)
  else if 0x41 ≤ n ∧ n ≤ 0x46 then some (n - 0x41 + 10)
  else none

def hexUInt64? (s : String) : Option UInt64 :=
  let body := if s.startsWith "0x" then (s.drop 2).toString else s
  body.toList.foldl
    (fun acc c =>
      match acc, hexDigit? c with
      | some a, some d => some (a * 16 + UInt64.ofNat d)
      | _, _ => none)
    (some 0)

def parseExpectLine (line : String) : Option ExpectRow :=
  match line.splitOn "\t" with
  | name :: bytes :: count :: digest :: _ =>
      match bytes.toNat?, count.toNat?, hexUInt64? digest with
      | some b, some c, some d => some { name, bytes := b, count := c, digest := d }
      | _, _, _ => none
  | _ => none

def readExpect (path : String) : IO (List ExpectRow) := do
  let text ← IO.FS.readFile path
  pure ((text.splitOn "\n").filter (fun l => !l.isEmpty && !l.startsWith "#")
    |>.filterMap parseExpectLine)

def findExpect (rows : List ExpectRow) (name : String) : Option ExpectRow :=
  rows.find? (fun r => r.name == name)

/-! ### Checks -/

/-- The pinned fold vectors, checked against the oracle and every arm.  This is
the definition-level check: a tree-walk oracle pinned the digests, so a wrong
tag or a wrong FNV step fails here before any document is timed. -/
def checkGoldens (arms : List Arm) : IO (Nat × Nat) := do
  let mut ok := 0
  let mut bad := 0
  -- The address observable must distinguish two distinct live arrays; without
  -- this the no-reuse check would pass vacuously.
  let a := ByteString.literal [0x5B]
  let b := ByteString.literal [0x5D]
  let pa := byteArrayAddr a
  let pb := byteArrayAddr b
  IO.println s!"ADDRCHECK first={pa} second={pb} distinct={pa != pb}"
  if pa != pb then ok := ok + 1 else bad := bad + 1
  for g in goldens do
    match expectedSummary Limits.default g.bytes with
    | .ok s =>
        if s.count == g.count && s.digest == g.digest then
          ok := ok + 1
        else
          bad := bad + 1
          IO.println s!"GOLDEN name={g.name} oracle={s.render} pinned=count={g.count} digest={hexDigest g.digest} result=MISMATCH"
    | .error e =>
        bad := bad + 1
        IO.println s!"GOLDEN name={g.name} oracle=refused {repr e} result=MISMATCH"
    for arm in arms do
      match ← arm.summaryCore g.bytes with
      | .ok s =>
          if s.count == g.count && s.digest == g.digest then
            ok := ok + 1
          else
            bad := bad + 1
            IO.println s!"GOLDEN name={g.name} arm={arm.name} {s.render} pinned=count={g.count} digest={hexDigest g.digest} result=MISMATCH"
      | .error e =>
          bad := bad + 1
          IO.println s!"GOLDEN name={g.name} arm={arm.name} refused {e} result=MISMATCH"
  IO.println s!"GOLDENS rows={ok + bad} ok={ok} bad={bad}"
  pure (ok, bad)

/-- One arm's no-reuse check: two consecutive identical inputs both parse, their
summaries agree with the oracle, and the two representations occupy different
addresses.  Both are reported; a reused result fails the address comparison for
an arm whose contract is a fresh object, and an arm that declares reuse reports
the addresses without failing on them. -/
def selfCheckOne (arm : Arm) (name : String) (want : Summary) (doc : ByteArray) :
    IO (Nat × Nat) := do
  let r1 ← arm.summaryCore doc
  let r2 ← arm.summaryCore doc
  match r1, r2 with
  | .ok a, .ok b =>
      let equal := a == b && a == want
      let (p1, p2) ← arm.freshAddr doc
      let fresh := p1 != p2
      let freshOk := if arm.expectFresh then fresh else true
      IO.println s!"SELFCHECK doc={name} arm={arm.name} first={a.render} second={b.render} equal={equal} addr1={p1} addr2={p2} distinct={fresh}"
      pure (if equal && freshOk then (1, 0) else (0, 1))
  | .error e, _ =>
      IO.println s!"SELFCHECK doc={name} arm={arm.name} first=refused {e} result=FAIL"
      pure (0, 1)
  | _, .error e =>
      IO.println s!"SELFCHECK doc={name} arm={arm.name} second=refused {e} result=FAIL"
      pure (0, 1)

/-- The oracle, the independent `--expect` row, and every arm's summary for one
accepted document. -/
def checkAccepted (arms : List Arm) (expects : List ExpectRow)
    (name set : String) (doc : ByteArray) : IO (Nat × Nat) := do
  match expectedSummary Limits.default doc with
  | .error e =>
      IO.println s!"CHECK doc={name} set={set} oracle=refused {repr e} result=MISMATCH"
      pure (0, 1)
  | .ok want =>
      let mut ok : Nat := 0
      let mut bad : Nat := 0
      let expectPart :=
        match findExpect expects name with
        | some e =>
            if e.bytes == doc.size && e.count == want.count && e.digest == want.digest then
              "independent=agree"
            else
              s!"independent=MISMATCH(bytes={e.bytes} count={e.count} digest={hexDigest e.digest})"
        | none => "independent=absent"
      if expectPart != "independent=absent" && expectPart != "independent=agree" then
        bad := bad + 1
      IO.println s!"ORACLE doc={name} set={set} bytes={doc.size} {want.render} {expectPart}"
      for arm in arms do
        match ← arm.summaryCore doc with
        | .ok got =>
            if got == want then
              ok := ok + 1
              IO.println s!"CHECK doc={name} arm={arm.name} {got.render} result=agree"
            else
              bad := bad + 1
              IO.println s!"CHECK doc={name} arm={arm.name} {got.render} expected={want.render} result=MISMATCH"
        | .error e =>
            bad := bad + 1
            IO.println s!"CHECK doc={name} arm={arm.name} refused {e} result=MISMATCH"
      pure (ok, bad)

/-- One refusal row's decision agreement, outside the clock. -/
def checkReject (name : String) (doc : ByteArray) : IO (Nat × Nat) := do
  let ref := parseBytes Limits.default doc
  let nat := parseBytesNativeTape Limits.default doc
  let refText := match ref with
    | .ok _ => "ok"
    | .error e => (repr e).pretty
  let natText := match nat with
    | .ok t => s!"ok tokens={t.count}"
    | .error e => (repr e).pretty
  if refText == "ok" || natText.startsWith "ok" then
    IO.println s!"REJECTCHECK name={name} reference={refText} armA={natText} result=MISMATCH"
    pure (0, 1)
  else
    IO.println s!"REJECTCHECK name={name} reference={refText} armA={natText} result=both-refuse"
    pure (1, 0)

/-! ### Rows -/

def renderStat (lead : String) (st : Stat) (perCall : Bool) (batch : Nat) : String :=
  let per := if perCall then st.median / batch else st.median
  s!"{lead}n={st.n} median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi} per_call_ns={per}"

/-- Time both modes of every arm on one accepted document. -/
def benchOne (arms : List Arm) (run : String) (set name : String)
    (doc : ByteArray) (reps : Nat) : IO UInt32 := do
  match expectedSummary Limits.default doc with
  | .error e =>
      IO.println s!"ROW run={run} doc={name} set={set} expected=refused reason={(repr e).pretty} status=skipped"
      pure 1
  | .ok want =>
      let mut rc : UInt32 := 0
      for arm in arms do
        -- Warm-up: one call of each mode, outside every timed region.
        let _ ← arm.summaryCore doc
        let _ ← arm.parseOnlyCore doc
        let (ts, last, consumed) ← collectSummary (timedSummary arm.summaryCore) reps doc
        let st := statOf ts
        let agree := match last with
          | some s => s == want
          | none => false
        let observed := match last with
          | some s => s.render
          | none => "none"
        if !agree then rc := 1
        IO.println s!"ROW run={run} arm={arm.name} mode=parse-plus-fold doc={name} set={set} bytes={doc.size} expected={want.render} observed={observed} agree={agree} consumed={consumed} reuse={arm.reuse} {renderStat "" st false 1}"
        let (tp, consumedP) ← collectParseOnly (timedParseOnly arm.parseOnlyCore) reps doc
        let sp := statOf tp
        IO.println s!"ROW run={run} arm={arm.name} mode=parse-only doc={name} set={set} bytes={doc.size} expected={want.render} consumed={consumedP} reuse={arm.reuse} {renderStat "" sp false 1}"
      pure rc

/-- Batch a short document's calls until each sample is well above clock noise.
`per_call_ns` is the median sample divided by the batch. -/
def benchSmallOne (arms : List Arm) (run : String) (set name : String)
    (doc : ByteArray) (reps batch : Nat) : IO UInt32 := do
  match expectedSummary Limits.default doc with
  | .error e =>
      IO.println s!"ROW run={run} doc={name} set={set} expected=refused reason={(repr e).pretty} status=skipped"
      pure 1
  | .ok want =>
      let mut rc : UInt32 := 0
      for arm in arms do
        let _ ← arm.summaryCore doc
        let (ts, consumed) ← collectBatchedSummary arm.summaryCore reps batch doc
        let st := statOf ts
        IO.println s!"ROW run={run} arm={arm.name} mode=parse-plus-fold doc={name} set={set} bytes={doc.size} expected={want.render} consumed={consumed} batch={batch} reuse={arm.reuse} {renderStat "" st true batch}"
        let (tp, consumedP) ← collectBatchedParseOnly arm.parseOnlyCore reps batch doc
        let sp := statOf tp
        IO.println s!"ROW run={run} arm={arm.name} mode=parse-only doc={name} set={set} bytes={doc.size} expected={want.render} consumed={consumedP} batch={batch} reuse={arm.reuse} {renderStat "" sp true batch}"
      pure rc

/-- Time one refusal.  The clock covers the refusal only; the verdict is
reported beside the time and is not a parse win. -/
def benchReject (arms : List Arm) (run : String) (reps : Nat) :
    IO UInt32 := do
  let mut rc : UInt32 := 0
  for (name, doc) in rejects do
    let (ok, bad) ← checkReject name doc
    if bad != 0 then rc := 1
    for arm in arms do
      let _ ← arm.parseOnlyCore doc
      let (tp, consumed) ← collectParseOnly (timedParseOnly arm.parseOnlyCore) reps doc
      let sp := statOf tp
      IO.println s!"ROW run={run} arm={arm.name} mode=reject doc={name} bytes={doc.size} consumed={consumed} {renderStat "" sp false 1}"
  pure rc

/-! ### Command line -/

structure Opts where
  mode : String := "check"
  corpus : Option String := none
  manifest : Option String := none
  expect : Option String := none
  dir : Option String := none
  set : Option String := none
  run : String := "indicative-smoke"
  reps : Nat := 21
  batch : Nat := 1000

def usage : IO UInt32 := do
  IO.eprintln "usage: structural-bench --mode check|bench|shapes|small|reject|all|self-check|emit-shapes"
  IO.eprintln "         [--corpus DIR] [--manifest TSV] [--expect TSV] [--dir DIR]"
  IO.eprintln "         [--set NAME] [--run LABEL] [--reps N] [--batch N]"
  pure 2

def parseArgs : List String → Opts
  | [] => {}
  | "--mode" :: v :: rest => { parseArgs rest with mode := v }
  | "--corpus" :: v :: rest => { parseArgs rest with corpus := some v }
  | "--manifest" :: v :: rest => { parseArgs rest with manifest := some v }
  | "--expect" :: v :: rest => { parseArgs rest with expect := some v }
  | "--dir" :: v :: rest => { parseArgs rest with dir := some v }
  | "--set" :: v :: rest => { parseArgs rest with set := some v }
  | "--run" :: v :: rest => { parseArgs rest with run := v }
  | "--reps" :: v :: rest => { parseArgs rest with reps := v.toNat?.getD 21 }
  | "--batch" :: v :: rest => { parseArgs rest with batch := v.toNat?.getD 1000 }
  | _ :: rest => parseArgs rest

def requirePath (o : Opts) : IO (String × String) := do
  match o.corpus, o.manifest with
  | some c, some m => pure (c, m)
  | _, _ => throw (IO.userError "--corpus and --manifest are required")

def loadAll (o : Opts) : IO (Array (ManifestRow × ByteArray)) := do
  let (corpus, manifest) ← requirePath o
  let text ← IO.FS.readFile manifest
  let rows := parseManifest text
  loadRows corpus rows o.set

def docName (r : ManifestRow) : String := r.file

/-- Check every loaded document, its self-check, and the independent oracle. -/
def runCheck (arms : List Arm) (o : Opts) : IO UInt32 := do
  let docs ← loadAll o
  let expects ← match o.expect with
    | some p => readExpect p
    | none => pure []
  let mut ok := 0
  let mut bad := 0
  for (r, doc) in docs do
    let (a, b) ← checkAccepted arms expects (docName r) r.set doc
    ok := ok + a; bad := bad + b
    match expectedSummary Limits.default doc with
    | .ok want =>
        for arm in arms do
          let (sa, sb) ← selfCheckOne arm (docName r) want doc
          ok := ok + sa; bad := bad + sb
    | .error _ => pure ()
  IO.println s!"CHECKSUM mode=check docs={docs.size} agree={ok} mismatch={bad}"
  pure (if bad == 0 then 0 else 1)

def runGoldens (arms : List Arm) (o : Opts) : IO UInt32 := do
  let (ok, bad) ← checkGoldens arms
  let docs ← if o.corpus.isSome && o.manifest.isSome then loadAll o
    else pure (#[] : Array (ManifestRow × ByteArray))
  let mut a := ok
  let mut b := bad
  for (r, doc) in docs do
    match expectedSummary Limits.default doc with
    | .ok want =>
        for arm in arms do
          let (sa, sb) ← selfCheckOne arm (docName r) want doc
          a := a + sa; b := b + sb
    | .error _ => pure ()
  IO.println s!"CHECKSUM mode=self-check agree={a} mismatch={b}"
  pure (if b == 0 then 0 else 1)

def runBench (arms : List Arm) (o : Opts) : IO UInt32 := do
  let docs ← loadAll o
  let mut rc : UInt32 := 0
  for (r, doc) in docs do
    let c ← benchOne arms o.run r.set (docName r) doc o.reps
    rc := max rc c
  pure rc

def runSmall (arms : List Arm) (o : Opts) : IO UInt32 := do
  let o := { o with set := some "small" }
  let docs ← loadAll { o with set := some "small" }
  let mut rc : UInt32 := 0
  for (r, doc) in docs do
    let c ← benchSmallOne arms o.run r.set (docName r) doc o.reps o.batch
    rc := max rc c
  pure rc

def runShapes (arms : List Arm) (o : Opts) : IO UInt32 := do
  let expects ← match o.expect with
    | some p => readExpect p
    | none => pure []
  let mut ok := 0
  let mut bad := 0
  let mut rc : UInt32 := 0
  for (name, doc) in shapes do
    let (a, b) ← checkAccepted arms expects ("shape/" ++ name) "shape" doc
    ok := ok + a; bad := bad + b
    match expectedSummary Limits.default doc with
    | .ok want =>
        for arm in arms do
          let (sa, sb) ← selfCheckOne arm ("shape/" ++ name) want doc
          ok := ok + sa; bad := bad + sb
    | .error _ => pure ()
    let c ← benchOne arms o.run "shape" ("shape/" ++ name) doc o.reps
    rc := max rc c
  IO.println s!"CHECKSUM mode=shapes agree={ok} mismatch={bad}"
  pure (if bad == 0 then rc else 1)

def runRejects (arms : List Arm) (o : Opts) : IO UInt32 := do
  benchReject arms o.run o.reps

def runAll (arms : List Arm) (o : Opts) : IO UInt32 := do
  let c1 ← runCheck arms o
  let c2 ← runShapes arms o
  let c3 ← runSmall arms o
  let c4 ← runRejects arms o
  let (_gok, gbad) ← checkGoldens arms
  let rc := max (max c1 c2) (max c3 c4)
  pure (if gbad == 0 then rc else 1)

def runEmit (o : Opts) : IO UInt32 := do
  let dir ← match o.dir with
    | some d => pure d
    | none => throw (IO.userError "--dir is required for emit-shapes")
  emitShapes dir
  for (name, doc) in shapes do
    IO.println s!"SHAPE name=shape/{name} bytes={doc.size} path={dir}/{name}.json"
  pure 0

/-- The entry point every exe root delegates to. -/
def runMain (arms : List Arm) (args : List String) : IO UInt32 := do
  let o := parseArgs args
  match o.mode with
  | "check" => runCheck arms o
  | "bench" => runBench arms o
  | "small" => runSmall arms o
  | "shapes" => runShapes arms o
  | "reject" => runRejects arms o
  | "all" => runAll arms o
  | "self-check" => runGoldens arms o
  | "emit-shapes" => runEmit o
  | _ => usage

end LeanLLVM.JSON.StructuralDriver
