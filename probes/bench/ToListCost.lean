/-
The adapter's measured price: `toList` built from a ready record buffer.

`toList` is `TapeLayout`'s linear materialisation (one cons per record).  This
probe builds a synthetic tape — `n` tokens alternating `null` and `,`, so the
input is `null,null,...` — with `pushSpan`, then times `toList` alone over nine
repetitions and reports ns/token.  It is the skeleton's own number for the
"token rebuild" row `docs/json-public-profile.md` measures on the real corpus.

The buffers arrive through an `IO` action each repetition: a pure `toList` with
loop-invariant arguments is otherwise floated out of the loop (the defect
`docs/json-public-profile.md` records for `PublicBench.runRow`), and the timing
would measure nothing.
-/
import LeanLLVM.JSON.TapeLayout

open LeanLLVM.JSON

/-- `n` tokens alternating `null` and `,`, laid out densely. -/
def build (n : Nat) : ByteArray × ByteArray :=
  Id.run do
    let mut input : ByteArray := ByteArray.empty
    let mut buf : ByteArray := ByteArray.empty
    let mut pos : Nat := 0
    for i in List.range n do
      if i % 2 == 0 then
        input := ((input.push 0x6E).push 0x75).push 0x6C |>.push 0x6C
        buf := pushSpan buf ⟨pos, pos + 4⟩
        pos := pos + 4
      else
        input := input.push 0x2C
        buf := pushSpan buf ⟨pos, pos + 1⟩
        pos := pos + 1
    return (input, buf)

private def digestTokens (ts : List Token) : Nat :=
  ts.foldl (fun h t => (h * 31 + t.span.start + t.span.stop) % 1000000007) 0

/-- One repetition.  The buffers come from `get`, so the pure `toList` cannot be
hoisted past the clock reads. -/
@[noinline] def timeOnce (get : IO (ByteArray × ByteArray)) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let (input, buf) ← get
  let ts := toList input buf
  let len := ts.length
  let t1 ← IO.monoNanosNow
  if len != buf.size / 8 then IO.println "MISMATCH"
  IO.println s!"digest={digestTokens ts}"
  return (t1 - t0)

@[noinline] def runReps (act : IO Nat) : Nat → IO (Array Nat)
  | 0 => pure #[]
  | k + 1 => do
      let t ← act
      let rest ← runReps act k
      return rest.push t

def main : IO Unit := do
  let n := 400000
  let (input, buf) := build n
  let count := buf.size / 8
  IO.println s!"input_bytes={input.size} record_bytes={buf.size} tokens={count}"
  -- Warm up, and check the view's shape once.
  let warm := toList input buf
  IO.println s!"view_length={warm.length} digest={digestTokens warm}"
  let _ := warm
  let times ← runReps (timeOnce (pure (input, buf))) 9
  let sorted := times.qsort (· ≤ ·)
  let median := sorted[sorted.size / 2]!
  let best := sorted[0]!
  IO.println s!"median_ns={median} min_ns={best} tokens={count} \
    median_ns_per_token={median / count} min_ns_per_token={best / count}"
