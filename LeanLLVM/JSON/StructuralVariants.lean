/-
The output-ownership variants over the native tape producer.

Every arm here calls the same producer (`kernel/json/tape_native.c`) and folds
the same packed records with `StructuralSummary.stepRecord`'s semantics, so a
digest difference is a difference about ownership or consumption, never about
the parser.

    V1  producer-retained  `leanllvm_json_tape_v1`: one buffer kept across
                           calls, grown to the high-water mark.  A call returns
                           `status | count << 8`; `v1_view` hands back the shared
                           buffer, valid only until the next call, and the fold
                           must run before it.
    V2  caller-owned       `leanllvm_json_tape_v2`: `v2_alloc` gives the caller a
                           buffer sized for the tape; the caller keeps it and
                           the entry fills it, returning `status | count << 8`.
    V3  session arena      `leanllvm_json_tape_v3`: a C-owned arena, and a C
                           fold over it.  No Lean-side structure is built.

The entries' results are threaded through the values they return (the count,
the view, the fold) because a Lean extern declaration is pure: a call whose
value is unused can be deleted, and one applied to constants can be evaluated
once for the process.  Each follow-up call here takes the preceding value and
the document, so the writes are ordered before the reads and no call is hoisted
out of the sequence.

The `alloc*` declarations are the attribution arms: an empty call, the shipped
adapter's allocation alone, the allocation plus header, and the allocation plus
a copy of a real tape's bytes.  They are timed beside the arms so the call can
be decomposed into measured pieces instead of an inferred remainder.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.StructuralSummary
import LeanLLVM.JSON.StructuralDriver

namespace LeanLLVM.JSON.StructuralVariants

open LeanLLVM.JSON
open LeanLLVM.JSON.StructuralSummary
open LeanLLVM.JSON.StructuralDriver

/-! ### The entries -/

@[extern "leanllvm_json_tape_v1"]
opaque v1Run (input : ByteArray) (maxInput maxDepth maxTokens : UInt64) : UInt64

@[extern "leanllvm_json_tape_v1_view"]
opaque v1View (doc : @& ByteArray) (packed : UInt64) : ByteArray

@[extern "leanllvm_json_tape_v2_alloc"]
opaque v2Alloc (input : ByteArray) : ByteArray

@[extern "leanllvm_json_tape_v2"]
opaque v2Run (input : ByteArray) (buf : @& ByteArray)
    (maxInput maxDepth maxTokens : UInt64) : UInt64

@[extern "leanllvm_json_tape_v3"]
opaque nativeTapeV3 (input : ByteArray) (maxInput maxDepth maxTokens : UInt64) :
    UInt64

@[extern "leanllvm_json_tape_v3_count"]
opaque v3Count (doc : @& ByteArray) (status : UInt64) : UInt64

@[extern "leanllvm_json_tape_v3_fold"]
opaque v3Fold (doc : @& ByteArray) (count status : UInt64) : UInt64

@[extern "leanllvm_json_tape_v3_tags"]
opaque v3Tags (doc : @& ByteArray) (digest : UInt64) : UInt64

@[extern "leanllvm_json_tape_v3_addr"]
opaque v3Addr (doc : @& ByteArray) : USize

/-! ### The attribution arms -/

@[extern "leanllvm_json_alloc_nop"]
opaque allocNop (input : ByteArray) : ByteArray

@[extern "leanllvm_json_alloc_raw"]
opaque allocRaw (input : ByteArray) : ByteArray

@[extern "leanllvm_json_alloc_hdr"]
opaque allocHdr (input : ByteArray) : ByteArray

@[extern "leanllvm_json_alloc_copy"]
opaque allocCopy (input : ByteArray) (src : @& ByteArray) : ByteArray

/-! ### The packed return

A call returns `status | count << 8`.  `status` is the producer's status word
and `count` its record count, which fits above the status because a document of
`n` bytes has at most `n` records and `n` is below `2^30`.  A refusal's count is
zero. -/

@[inline] def packedStatus (r : UInt64) : Nat := (r &&& 0xFF).toNat
@[inline] def packedCount (r : UInt64) : Nat := (r >>> 8).toNat

/-! ### V1: a retained buffer -/

/-- The reference parser's refusal for a status the producer reported.  The
producer decides whether an input is refused; on a refusal the reference entry
is replayed for its error, exactly as `decodeNativeOut` does for arm A. -/
def refusalOfStatus (doc : ByteArray) (st : Nat) :
    IO (Except String Summary) := do
  match parseBytes Limits.default doc with
  | .error e => pure (.error (repr e).pretty)
  | .ok _ => pure (.error s!"status {st} with an accepting reference")

/-- The same refusal as a parse-only force value. -/
def refusalOfStatusNat (doc : ByteArray) (st : Nat) :
    IO (Except String Nat) := do
  match ← refusalOfStatus doc st with
  | .ok _ => pure (.error s!"status {st} with an accepting reference")
  | .error e => pure (.error e)

def v1SummaryCore (doc : ByteArray) : IO (Except String Summary) := do
  let r := v1Run doc Limits.default.maxInput.toUInt64
    Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
  if packedStatus r == 0 then
    let buf := v1View doc r
    pure (.ok (summaryOfTape { input := doc, buffer := buf,
                                count := packedCount r }))
  else
    refusalOfStatus doc (packedStatus r)

def v1ParseOnlyCore (doc : ByteArray) : IO (Except String Nat) := do
  let r := v1Run doc Limits.default.maxInput.toUInt64
    Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
  if packedStatus r == 0 then
    pure (.ok (16 + 8 * packedCount r))
  else
    refusalOfStatusNat doc (packedStatus r)

def armV1 : Arm where
  name := "V1-reuse"
  reuse := "one-retained-buffer"
  expectFresh := false
  summaryCore := v1SummaryCore
  parseOnlyCore := v1ParseOnlyCore
  freshAddr := fun doc => do
    let r1 := v1Run doc Limits.default.maxInput.toUInt64
      Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
    let b1 := v1View doc r1
    let r2 := v1Run doc Limits.default.maxInput.toUInt64
      Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
    let b2 := v1View doc r2
    pure (byteArrayAddr b1, byteArrayAddr b2)

/-! ### V2: a caller-owned buffer -/

/-- The caller's buffer and the size it was allocated with.  The buffer is
allocated at full size by `v2Alloc`, outside the timed region once the
high-water mark is reached; its size is never changed afterwards. -/
initialize v2Cell : IO.Ref (ByteArray × Nat) ← IO.mkRef (ByteArray.empty, 0)

/-- The caller's buffer, grown outside the timed region when a document needs
more room than the last one did. -/
def v2Buffer (need : Nat) (doc : ByteArray) : IO ByteArray := do
  let (buf, cap) ← v2Cell.get
  if cap ≥ need then
    pure buf
  else
    let nb := v2Alloc doc
    v2Cell.set (nb, need)
    pure nb

def v2SummaryCore (doc : ByteArray) : IO (Except String Summary) := do
  let need := 16 + 8 * doc.size
  let buf ← v2Buffer need doc
  let r := v2Run doc buf Limits.default.maxInput.toUInt64
    Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
  if packedStatus r == 0 then
    pure (.ok (summaryOfTape { input := doc, buffer := buf,
                                count := packedCount r }))
  else
    refusalOfStatus doc (packedStatus r)

def v2ParseOnlyCore (doc : ByteArray) : IO (Except String Nat) := do
  let need := 16 + 8 * doc.size
  let buf ← v2Buffer need doc
  let r := v2Run doc buf Limits.default.maxInput.toUInt64
    Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64
  if packedStatus r == 0 then
    pure (.ok (16 + 8 * packedCount r))
  else
    refusalOfStatusNat doc (packedStatus r)

def armV2 : Arm where
  name := "V2-caller-owned"
  reuse := "caller-buffer"
  expectFresh := false
  summaryCore := v2SummaryCore
  parseOnlyCore := v2ParseOnlyCore
  freshAddr := fun doc => do
    let buf ← v2Buffer (16 + 8 * doc.size) doc
    pure (byteArrayAddr buf, byteArrayAddr buf)

/-! ### V3: a session arena and a C fold -/

def v3Status (doc : ByteArray) : UInt64 :=
  nativeTapeV3 doc Limits.default.maxInput.toUInt64
    Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64

def v3SummaryCore (doc : ByteArray) : IO (Except String Summary) := do
  let st := v3Status doc
  if st == 0 then
    let count := v3Count doc st
    let digest := v3Fold doc count st
    let tags := v3Tags doc digest
    pure (.ok { count := tags.toNat, digest := digest })
  else
    match parseBytes Limits.default doc with
    | .error e => pure (.error (repr e).pretty)
    | .ok _ => pure (.error "outOfCapacity")

def v3ParseOnlyCore (doc : ByteArray) : IO (Except String Nat) := do
  let st := v3Status doc
  if st == 0 then
    pure (.ok (16 + 8 * (v3Count doc st).toNat))
  else
    match parseBytes Limits.default doc with
    | .error e => pure (.error (repr e).pretty)
    | .ok _ => pure (.error "outOfCapacity")

def armV3 : Arm where
  name := "V3-arena"
  reuse := "session-arena"
  expectFresh := false
  summaryCore := v3SummaryCore
  parseOnlyCore := v3ParseOnlyCore
  freshAddr := fun doc => do
    let a := v3Addr doc
    pure (a, a)

end LeanLLVM.JSON.StructuralVariants
