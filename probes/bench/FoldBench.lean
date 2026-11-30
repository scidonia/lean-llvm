/-
The fold-only instrument: the shipped `summaryOfTape`, the two unboxed variants
in `StructuralFoldVariants`, and the same fold in C, all over the packed
records the native entry produced before any clock is read.

The parse is outside the timed region: one `parseBytesNativeTape` per document
in the preflight, and every sample folds the same `NativeTape`.  A row is the
fold's own cost, not the entry's.

The preflight checks every arm's count and digest against the reference
parser's summary (`expectedSummary`) before a round is timed; a mismatch ends
the run rather than scoring a fold that means something else.  Rows alternate
arm order by round, the way the paired instruments do, and each round is one
process (driven by `probes/bench/fold/run.sh`), so a round's host state is
recorded around it.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.StructuralSummary
import LeanLLVM.JSON.StructuralCorpus
import LeanLLVM.JSON.StructuralFoldVariants

namespace LeanLLVM.JSON.FoldBench

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralCorpus
open LeanLLVM.JSON.StructuralFoldVariants

/-! ### The C reference fold -/

/-- `StructuralSummary.stepRecord` in C over a packed tape: writes the tag count
at `out[0..8)` and returns the digest.  The source is
`probes/bench/fold/fold_ref.c`. -/
@[extern "leanllvm_fold_ref"]
opaque foldRef (buf : @& ByteArray) (count : UInt64) (out : @& ByteArray) : UInt64

/-- The C fold's output words, allocated once outside every timed region. -/
initialize foldOut : IO.Ref ByteArray ←
  IO.mkRef (ByteArray.mk ((List.replicate 16 (0 : UInt8)).toArray))

def foldRefCore (t : NativeTape) : IO Summary := do
  let out ← foldOut.get
  let d := foldRef t.buffer t.count.toUInt64 out
  let c := readWord out 0
  pure { count := c.toNat, digest := d }

/-! ### The arms -/

structure FoldArm where
  name : String
  core : NativeTape → IO Summary

def foldArms : List FoldArm :=
  [ { name := "F0-shipped", core := fun t => pure (summaryOfTape t) },
    { name := "F1-word-usize", core := fun t => pure (summaryOfTapeWord t) },
    { name := "F2-kind-byte", core := fun t => pure (summaryOfTapeKind t) },
    { name := "FC-c-reference", core := foldRefCore } ]

/-! ### Documents -/

structure Doc where
  name : String
  set : String
  bytes : ByteArray

/-! ### Statistics -/

structure Stat where
  n : Nat
  median : Nat
  p25 : Nat
  p75 : Nat
  lo : Nat
  hi : Nat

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

def renderStat (st : Stat) : String :=
  s!"n={st.n} median_ns={st.median} p25_ns={st.p25} p75_ns={st.p75} min_ns={st.lo} max_ns={st.hi}"

/-! ### Timed collectors -/

@[noinline] def timedFold (core : NativeTape → IO Summary) (t : NativeTape) :
    IO (Nat × Summary) := do
  let t0 ← IO.monoNanosNow
  let r ← core t
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

/-- `reps` samples of one fold.  The consumed value sums every sample's count
and a digest slice, so a sample's result is used and the call cannot be dropped
as dead code. -/
@[noinline] def collectTimed (act : NativeTape → IO (Nat × Summary)) (reps : Nat)
    (t : NativeTape) : IO (Array Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut consumed : Nat := 0
  for _ in List.range reps do
    let (d, s) ← act t
    ts := ts.push d
    consumed := consumed + s.count + s.digest.toNat % 1024
  pure (ts, consumed)

/-! ### Command line -/

structure Opts where
  mode : String := "check"
  shapes : List String := []
  files : List (String × String) := []
  reps : Nat := 21
  rounds : Nat := 1
  roundIndex : Nat := 0
  order : String := "ab"
  run : String := "fold-spike"
  dir : Option String := none

def parseArgs : List String → Opts
  | [] => {}
  | "--mode" :: v :: rest => { parseArgs rest with mode := v }
  | "--shape" :: v :: rest =>
      let o := parseArgs rest
      { o with shapes := o.shapes ++ [v] }
  | "--file" :: v :: rest =>
      let o := parseArgs rest
      match v.splitOn "=" with
      | [name, path] => { o with files := o.files ++ [(name, path)] }
      | _ => o
  | "--reps" :: v :: rest => { parseArgs rest with reps := v.toNat?.getD 21 }
  | "--rounds" :: v :: rest => { parseArgs rest with rounds := v.toNat?.getD 1 }
  | "--round-index" :: v :: rest => { parseArgs rest with roundIndex := v.toNat?.getD 0 }
  | "--order" :: v :: rest => { parseArgs rest with order := v }
  | "--run" :: v :: rest => { parseArgs rest with run := v }
  | "--dir" :: v :: rest => { parseArgs rest with dir := some v }
  | _ :: rest => parseArgs rest

def usage : IO UInt32 := do
  IO.eprintln "usage: fold-bench --mode check|bench|emit-shapes"
  IO.eprintln "         [--shape NAME]... [--file NAME=PATH]... [--dir DIR]"
  IO.eprintln "         [--reps N] [--rounds N] [--round-index K] [--order ab|ba] [--run LABEL]"
  pure 2

def loadDocs (o : Opts) : IO (List Doc) := do
  let mut docs : List Doc := []
  for name in o.shapes do
    match shapes.find? (fun (n, _) => n == name) with
    | some (_, b) => docs := docs ++ [{ name, set := "shape", bytes := b }]
    | none => throw (IO.userError s!"unknown shape {name}")
  for (name, path) in o.files do
    let b ← IO.FS.readBinFile path
    docs := docs ++ [{ name, set := "heldout", bytes := b }]
  pure docs

def tapeOf (d : Doc) : IO (Option NativeTape) := do
  match parseBytesNativeTape Limits.default d.bytes with
  | .ok t => pure (some t)
  | .error e =>
      IO.eprintln s!"SETUP: doc={d.name} native entry refused {(repr e).pretty}"
      pure none

/-! ### Preflight -/

/-- Every arm's summary against the reference parser's, before any clock. -/
def checkOne (d : Doc) (t : NativeTape) : IO (Nat × Nat) := do
  match expectedSummary Limits.default d.bytes with
  | .error e =>
      IO.println s!"CHECK doc={d.name} oracle=refused reason={(repr e).pretty} result=MISMATCH"
      pure (0, 1)
  | .ok want =>
      let mut ok : Nat := 0
      let mut bad : Nat := 0
      IO.println s!"DOC name={d.name} set={d.set} bytes={d.bytes.size} records={t.count} tape_bytes={t.buffer.size} expected={want.render}"
      for a in foldArms do
        let got ← a.core t
        if got == want then
          ok := ok + 1
          IO.println s!"CHECK doc={d.name} arm={a.name} {got.render} result=agree"
        else
          bad := bad + 1
          IO.println s!"CHECK doc={d.name} arm={a.name} {got.render} expected={want.render} result=MISMATCH"
      pure (ok, bad)

/-! ### One timed round -/

def benchRound (o : Opts) (docs : List (Doc × NativeTape)) : IO UInt32 := do
  let ordered := if o.order == "ba" then foldArms.reverse else foldArms
  let mut rc : UInt32 := 0
  for (d, t) in docs do
    -- Warm-up outside the timed samples: one call of every arm.
    for a in foldArms do
      let _ ← a.core t
    for a in ordered do
      let (ts, consumed) ← collectTimed (timedFold a.core) o.reps t
      let st := statOf ts
      IO.println s!"ROW run={o.run} round={o.roundIndex} order={o.order} doc={d.name} set={d.set} arm={a.name} mode=fold-only bytes={d.bytes.size} records={t.count} {renderStat st} consumed={consumed}"
  pure rc

def runCheck (o : Opts) : IO UInt32 := do
  let docs ← loadDocs o
  let mut ok : Nat := 0
  let mut bad : Nat := 0
  for d in docs do
    match ← tapeOf d with
    | none => bad := bad + 1
    | some t =>
        let (a, b) ← checkOne d t
        ok := ok + a; bad := bad + b
  IO.println s!"CHECKSUM mode=check docs={docs.length} agree={ok} mismatch={bad}"
  pure (if bad == 0 then 0 else 1)

def runBench (o : Opts) : IO UInt32 := do
  let docs ← loadDocs o
  let mut pairs : List (Doc × NativeTape) := []
  for d in docs do
    match ← tapeOf d with
    | none => pure ()
    | some t => pairs := pairs ++ [(d, t)]
  benchRound o pairs

def runEmit (o : Opts) : IO UInt32 := do
  match o.dir with
  | none => throw (IO.userError "--dir is required for emit-shapes")
  | some dir =>
      emitShapes dir
      for (name, doc) in shapes do
        IO.println s!"SHAPE name={name} bytes={doc.size} path={dir}/{name}.json"
      pure 0

def main (args : List String) : IO UInt32 := do
  let o := parseArgs args
  match o.mode with
  | "check" => runCheck o
  | "bench" => runBench o
  | "emit-shapes" => runEmit o
  | _ => usage

end LeanLLVM.JSON.FoldBench

def main (args : List String) : IO UInt32 := LeanLLVM.JSON.FoldBench.main args
