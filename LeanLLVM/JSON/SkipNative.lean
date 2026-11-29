/-
The mask kernel's skip as the build's selected implementation.

`SkipOp` is the contract's replaceable whitespace skip.  `maskSkip` is the
proved mask kernel's skip over the same carrier, with
`maskSkip_eq : ∀ bs i, maskSkip bs i = skipFrom bs i`.  This module supplies:

* `maskSkipNative`, whose pure body is `maskSkip` and whose compiled body is
  the C kernel's `leanllvm_json_mask_skip` (the `@[extern]` attribute).  The
  kernel classifies full 64-byte blocks through the stage-1 mask unit and scans
  the short tail;
* `maskSkipSelected`, the release's selection: a document shorter than
  `nativeSkipMinInput`, or a cursor with fewer than one full block readable,
  takes the scalar `skipFrom` and never crosses the FFI boundary;
* `maskSkipSelectedOp`, the resulting `SkipOp`, whose law is
  `maskSkipSelected_eq` — both branches of the selection are `skipFrom`, so the
  law needs no document and no alignment premise;
* the native-call counter's readers, so a linked build reports how many skips
  and how many 64-byte blocks the kernel executed.

The pure bodies are the kernel's model, so the Lean statement is the model's and
the C object is the release's artifact-correspondence claim (trust row L3),
measured by `probes/bench/public-native-check.sh`.
-/
import LeanLLVM.JSON.SkipOp
import LeanLLVM.JSON.Refinement.JsonSkipMask

namespace LeanLLVM.JSON

open LeanLLVM.Refinement.JsonSkipMask

/-- The release's short-input threshold: a document below this many bytes takes
the scalar skip.  It is a compile-time constant, not a runtime dispatch: the
public baseline's small inputs are tens of microseconds and the FFI call's cost
is a fixed part of each skip, so the boundary is not crossed for documents that
fit comfortably in cache. -/
def nativeSkipMinInput : Nat := 4096

/-- The mask kernel's skip, at the operation's type.  Its pure body is
`maskSkip`; the compiled body is `leanllvm_json_mask_skip`, the C adapter in
`probes/bench/mask_skip.c` that runs the stage-1 mask unit over full blocks. -/
@[extern "leanllvm_json_mask_skip"]
def maskSkipNative (bs : Bytes) (i : Nat) : Nat := maskSkip bs i

/-- The kernel implements the proved skip: the pure body's law, with no
premise beyond the carrier and the cursor. -/
theorem maskSkipNative_eq (bs : Bytes) (i : Nat) :
    maskSkipNative bs i = skipFrom bs i :=
  maskSkip_eq bs i

/-- The release's selection.  Both arms are `skipFrom`, so the chosen
implementation is observationally the reference skip on every input; the
condition only decides which one runs. -/
def maskSkipSelected (bs : Bytes) (i : Nat) : Nat :=
  if nativeSkipMinInput ≤ bs.size ∧ i + 64 ≤ bs.size then
    maskSkipNative bs i
  else skipFrom bs i

/-- The selection satisfies the operation's law: the mask arm by
`maskSkip_eq`, the scalar arm by reflexivity. -/
theorem maskSkipSelected_eq (bs : Bytes) (i : Nat) :
    maskSkipSelected bs i = skipFrom bs i := by
  unfold maskSkipSelected
  split
  · exact maskSkipNative_eq bs i
  · rfl

/-- The selected operation: the parser's one replaceable skip, instantiated at
the mask kernel for eligible inputs and at the scalar skip otherwise. -/
def maskSkipSelectedOp : SkipOp :=
  ⟨maskSkipSelected, maskSkipSelected_eq⟩

/-- The unguarded operation, kept for the law check and for callers that want
the kernel at every cursor a full block fits at. -/
def maskSkipNativeOp : SkipOp :=
  ⟨maskSkipNative, maskSkipNative_eq⟩

/-! ### The native-call counter

The adapter counts entries, executed 64-byte blocks and scalar-only entries in
mutable state of the linked unit.  The counters are compiled into the adapter
only for the certification build (`LEANLLVM_MASK_SKIP_COUNTERS`, set by
`probes/bench/public-native-build.sh` for the object the certification
executable links); the release adapter carries none, so concurrent parses share
no C state.  Both builds define the readers below.  The readers are `IO`
actions: a pure argument-less extern is a constant the compiler may fold once,
which would report the first read for every later one. -/

/-- Read one counter word of the linked adapter: `0` entries, `1` executed
64-byte blocks, `2` entries that returned without a kernel block.  Zero when the
linked adapter is the release object, which carries no counters. -/
@[extern "leanllvm_json_mask_stats"]
opaque maskKernelStat (which : UInt64) : IO Nat

/-- `1` when the linked adapter was compiled with the counters, `0` when it is
the release object.  This is the field a gate asserts, because a zero from
`maskKernelStat` alone cannot separate "not compiled in" from "the skip never
ran". -/
@[extern "leanllvm_json_mask_counters"]
opaque maskCountersCompiled : IO Nat

/-- `leanllvm_json_mask_skip` entries. -/
def maskSkipCalls : IO Nat := maskKernelStat 0

/-- 64-byte blocks the stage-1 mask unit classified. -/
def maskKernelBlocks : IO Nat := maskKernelStat 1

/-- Entries that took the scalar path without executing a block. -/
def maskScalarEntries : IO Nat := maskKernelStat 2

end LeanLLVM.JSON
