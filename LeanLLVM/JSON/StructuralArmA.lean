/-
Arm A, wired for the competitive structural benchmark.

`parseBytesNativeTape` is the native entry (`Limits.default`); the summary is a
direct fold over the packed records.  Nothing is retained between calls: the
entry allocates a fresh tape, the producer allocates its own staging, and no
result is memoised.  `freshAddr` exposes the tape buffers of two consecutive
calls so the no-reuse check can compare their addresses while both are alive.

`armABuffer` is `@[noinline]` and the two calls in `freshAddr` are IO binds, not
two pure `let`s: two pure `parseBytesNativeTape` expressions in one block are a
common subexpression, and the compiler is entitled to share the result.  Binding
the action twice executes it twice, which is the property this check requires.

Parse-only ends when the packed tape is ready: the entry call plus a branch on
the result and a read of the tape's size; it does not fold a record.
-/
import LeanLLVM.JSON.StructuralDriver
import LeanLLVM.JSON.ParseNative

namespace LeanLLVM.JSON.StructuralArmA

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralDriver

/-- One parse, as an IO action, returning the packed tape's buffer.  Two calls
are two executions. -/
@[noinline] def armABuffer (doc : ByteArray) : IO ByteArray := do
  match parseBytesNativeTape Limits.default doc with
  | .ok t => pure t.buffer
  | .error _ => pure ByteArray.empty

def armA : Arm where
  name := "A-native-tape"
  reuse := "none"
  summaryCore := fun doc => do
    match parseBytesNativeTape Limits.default doc with
    | .ok t => pure (.ok (summaryOfTape t))
    | .error e => pure (.error (repr e).pretty)
  parseOnlyCore := fun doc => do
    match parseBytesNativeTape Limits.default doc with
    | .ok t => pure (.ok t.buffer.size)
    | .error e => pure (.error (repr e).pretty)
  freshAddr := fun doc => do
    let b1 ← armABuffer doc
    let b2 ← armABuffer doc
    pure (byteArrayAddr b1, byteArrayAddr b2)

end LeanLLVM.JSON.StructuralArmA
