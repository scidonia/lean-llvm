/-
The staging slice of `@leanllvm_json_tape` against the producer's staging model.

`probes/install/ir/tape-flat-staging.ll` is the pinned capture
(`20261207T200542Z-Q6Q5CC`, `ir/tape_native.ll:4621`) restricted to the document
gate, the sixty-four-byte block loop, and the real post-loop through the walk
call: the function's entry block; the gate's length, byte-order-mark and arena
blocks; the `malloc` failure branch; the loop head and body; the two
`leanllvm_json_utf8` callers and the tail-completeness walk; the refusal arm; the
writer stores; the `any_hi` prefilter and its store; the sink and the
`leanllvm_json_walk` call.  The `switch` after the walk call and its arms are not
carried, and the epilogue is the gate's.  The parsed body is pinned against the
text below, so every statement here is about the bytes the fixture carries.

**What is proved, and what is not.**  Closed: the fixture pin and body census
(elaboration), `entryWord_at_block` (a rewrite identity on the literal formula, not a
derivation of it from the instructions), `masks_at_block` and the escape call
(`escape_at_block`, stated at the document-relative `kEscapeBlockAt`).  Proved in their
own modules, not here: the gate's refusal arms (`staging_gate_refusals`, `Refusals.lean`),
the block loop's rows (`stageLoop_step`, `stageLoop_entry`, `stageLoop_exit`,
`stageLoop_run`, `stageLoop_empty` in the `Loop*.lean` siblings) and the walk's supply
(`staging_walk_supply`, `WalkSupply.lean`).
`tapeStaging_refines` is a `def : Prop` target, not a theorem: nothing here
inhabits it.

* the document's UTF-8 verdict.  The fixture carries the emitted callers (blocks
  117 and 120 through 167), but no theorem here derives the verdict from them:
  the staging theorem takes `kUtf8Verdict bs = true` as a premise rather than
  deriving it, and the callers' branches are left to the post-loop rows, which
  are not stated here.
* the `any_hi` dispatch (blocks 180-202).  The fixture carries block 202's
  `store i32 %203` and the prefilter that computes it, but no theorem here
  derives the word; `WalkStaged` makes no claim about it, and the store is left
  to a dispatch row.
* the walk and the post-walk status packing (blocks 207-245).  The slice ends at
  the `leanllvm_json_walk` call (block 202); `WalkStaged` is the walk's
  pre-state, and nothing here says what the walk returns.
* the inline fast lane, `@leanllvm_json_tape_flat`.

`stage`, `kStage`, `kStage_eq`, the unit records and their `Satisfies`
instances are consumed; the model is not restated.

**Modelling premises.**  `stageCalls` resolves `malloc` to a chosen base without
moving the allocator, `free` to a no-op, `memset`/`memcpy` to exact byte
functions and `llvm.umax.i64` to the unsigned maximum.  Those are modelled
runtime premises, not claims about the real allocator, libc or intrinsics.  The
environment does not answer the post-loop's `leanllvm_json_utf8` or
`leanllvm_json_walk`; the post-loop rows are to supply those selections.

**Axiom expectations.**  Each ledger theorem is pinned at the end of the module;
the expected line is `[propext, Classical.choice, Quot.sound]`, and a narrower
observed footprint is reported as observed.  The seven row statements are `def … : Prop`
records, so no pin is taken on them here; their theorems and pins live in the
sibling modules, and the pins below cover every theorem the base proves.
-/
import LeanLLVM.JSON.Refinement.JsonTapeProducer
import LeanLLVM.JSON.Refinement.JsonUnitContracts
import LeanLLVM.JSON.Refinement.JsonB8Steps
import LeanLLVM.JSON.Refinement.JsonEntrySteps
import LeanLLVM.JSON.Refinement.JsonEscapeCallFrame
import LeanLLVM.JSON.Refinement.JsonPipelineIR
import LeanLLVM.JSON.Refinement.JsonStage2Helpers
import LeanLLVM.Refinement.CallsFootprint
import LeanLLVM.Refinement.BlockEval
import LeanLLVM.Refinement.LoopFuel
import LeanLLVM.JSON.Refinement.JsonS1BlocksPagePre
import LeanLLVM.JSON.Refinement.JsonS1BlocksRefine

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 0

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonS1MasksSteps
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonB8Steps
open LeanLLVM.Refinement.JsonEscapeIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonPipelineIR (firstFunction parsedDeclCount callTargets
  allocaTypes)

/-- An integer literal of width `w`, from its signed value: the fixture's one
literal spelling, at `JsonPipelineIR.lit`. -/
abbrev lit (w : Nat) (v : Int) : Operand := JsonPipelineIR.lit w v

/-! ### The arena and the frame -/

/-- Sixteen-byte alignment, the emitted `and i64 %x, -16`. -/
def align16 (a : Nat) : Nat := 16 * (a / 16)

/-- The entry-slot count `%45`, `64 * blocks + 8`. -/
def epWordsOf (bs : List UInt8) : Nat := 64 * blocksOf bs.length + 8

/-- The escape-slot count `%46`, `64 * blocks + 72`. -/
def xpWordsOf (bs : List UInt8) : Nat := 64 * blocksOf bs.length + 72

/-- The window's allocated bytes `%47`, `n + 64`. -/
def scratchBytesOf (bs : List UInt8) : Nat := bs.length + 64

/-- The staging arena at the emitted pointer arithmetic (`%58`-`%70`). -/
structure StageArena (bs : List UInt8) (base : Nat) where
  ep : Nat
  xp : Nat
  scratch : Nat
  window : Nat
  win : Nat
  hEp : ep = align16 (base + 15)
  hXp : xp = align16 (base + 15 + 4 * epWordsOf bs)
  hScratch : scratch = xp + 4 * xpWordsOf bs
  hWindow : window = scratch + scratchBytesOf bs
  hWin : win = window + 3

/-- The arena's `%45` slot count. -/
def StageArena.epWords {bs : List UInt8} {base : Nat} (_ar : StageArena bs base) : Nat :=
  epWordsOf bs

/-- The arena's `%46` slot count. -/
def StageArena.xpWords {bs : List UInt8} {base : Nat} (_ar : StageArena bs base) : Nat :=
  xpWordsOf bs

/-- The window's allocated byte count. -/
def StageArena.scratchBytes {bs : List UInt8} {base : Nat} (_ar : StageArena bs base) : Nat :=
  scratchBytesOf bs

/-- The arena's `malloc` argument, `%52`. -/
def arenaBytes (bs : List UInt8) : Nat :=
  4 * (64 * blocksOf bs.length + 8) + 4 * (64 * blocksOf bs.length + 72) +
    (bs.length + 64) + (bs.length + 131) + 32

/-- The staging slice's frame: the ABI's eight arguments, the arena, the entry
allocator, the `TapeWriter` slot and the escape count slot block 80 writes. -/
structure StageFrame (l : Limits) (bs : List UInt8) where
  data : Nat
  recv : Nat
  cap : Nat
  out : Nat
  base : Nat
  alloc : Nat
  arena : StageArena bs base

/-- The eight arguments the ABI passes. -/
def StageFrame.args {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : List Value :=
  [.ptr fr.data, .int 64 (BitVec.ofNat 64 bs.length), .int 64 (BitVec.ofNat 64 l.maxInput),
   .int 64 (BitVec.ofNat 64 l.maxDepth), .int 64 (BitVec.ofNat 64 l.maxTokens),
   .ptr fr.recv, .int 64 (BitVec.ofNat 64 fr.cap), .ptr fr.out]

/-- `%10`, the `TapeWriter`. -/
def StageFrame.tw {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat := fr.alloc + 8
/-- `%13`, the classifier carry slot. -/
def StageFrame.carry {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat := fr.alloc + 120
/-- `%14`, the mask slot. -/
def StageFrame.masks {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat := fr.alloc + 144
/-- `%15`, the escape carry pair. -/
def StageFrame.xcarry {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat := fr.alloc + 192
/-- `%16`, the entry word slot. -/
def StageFrame.entw {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat := fr.alloc + 208
/-- `%9`, the escape count. -/
def StageFrame.xcount {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : Nat := fr.alloc

/-- The frame's pre.  No bound on `bs.length`: the over-long document is a
refusal arm.  The header is zeroed before the gate runs. -/
def StagePre {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) (mem : Mem) : Prop :=
  readBytes mem fr.data bs.length = some bs ∧
  readBytes mem fr.out 48 = some (List.replicate 48 0) ∧
  readBytes mem fr.xcount 8 = some (wordBytes 8 0) ∧
  readBytes mem fr.xcarry 16 = some (List.replicate 16 0) ∧
  readBytes mem fr.carry 24 = some (List.replicate 24 0) ∧
  RegionsApart fr.data bs.length fr.out 48 ∧
  RegionsApart fr.data bs.length fr.base (arenaBytes bs) ∧
  RegionsApart fr.out 48 fr.base (arenaBytes bs) ∧
  RegionsApart fr.alloc 296 fr.data bs.length ∧
  RegionsApart fr.alloc 296 fr.out 48 ∧
  RegionsApart fr.alloc 296 fr.base (arenaBytes bs) ∧
  HasBytes mem fr.base (arenaBytes bs)

/-- `tape_outcome`'s six words: status, reason, found, lit, offset, count. -/
def headerBytes (status reason found lit offset count : Nat) : List UInt8 :=
  wordBytes 8 status ++ wordBytes 8 reason ++ wordBytes 8 found ++
    wordBytes 8 lit ++ wordBytes 8 offset ++ wordBytes 8 count

/-! ### The call environment -/

/-- The mask unit's pinned symbol. -/
def masksSymbol : String := "leanllvm_json_s1_masks"
/-- The B8 emitter's pinned symbol. -/
def entryB8Symbol : String := "leanllvm_json_entry_b8"
/-- The escape list's pinned symbol. -/
def escapeListSymbol : String := "leanllvm_json_escape_list"

/-- The slice's call environment: `malloc` answers `base` without moving the
allocator, `free` answers nothing, `umax` is the maximum, `memset`/`memcpy`
write the bytes their C library does, the lifetime markers write nothing, and
the three unit symbols are resolved at their own records and bodies.  The
branches are the `if`-chain spelling `pipelineCalls` uses, so a call site's
branch is a definitional rewrite rather than a stuck string match. -/
def stageCalls (arena win : Nat) : Calls := fun callee args mem next =>
  if callee = "malloc" then
    (match args with
     | [.int 64 _n] => some { ret := .ptr arena, mem := mem, next := next }
     | _ => none)
  else if callee = "free" then
    (match args with
     | [_] => some { ret := voidRet, mem := mem, next := next }
     | _ => none)
  else if callee = "llvm.umax.i64" then
    (match args with
     | [.int 64 a, .int 64 b] =>
         some { ret := .int 64 (if a.toNat ≤ b.toNat then b else a), mem := mem, next := next }
     | _ => none)
  else if callee = "llvm.lifetime.start.p0" then
    some { ret := voidRet, mem := mem, next := next }
  else if callee = "llvm.lifetime.end.p0" then
    some { ret := voidRet, mem := mem, next := next }
  else if callee = "llvm.memset.p0.i64" then
    (match args with
     | [.ptr a, .int 8 v, .int 64 n, .int 1 _] =>
         some { ret := voidRet,
                mem := writeBytes mem a (List.replicate n.toNat (UInt8.ofNat v.toNat)),
                next := next }
     | _ => none)
  else if callee = "llvm.memcpy.p0.p0.i64" then
    (match args with
     | [.ptr d, .ptr s, .int 64 n, .int 1 _] =>
         some { ret := voidRet,
                mem := match readBytes mem s n.toNat with
                       | some bytes => writeBytes mem d bytes
                       | none => mem,
                next := next }
     | _ => none)
  else if callee = masksSymbol then
    envForUnit masksSymbol Γ_masks s1Calls s1MasksFunction callee args mem next
  else if callee = entryB8Symbol then
    envForUnit entryB8Symbol Γ_entry_b8 entryCalls entryB8Function callee args mem next
  else if callee = escapeListSymbol then
    envForUnit escapeListSymbol (Γ_escape_positions win escapePositionsBudget)
      (escapeListCalls Γ_xl_batch) escapeListFunction callee args mem next
  else none

/-- The same environment with `malloc` answering null: `%54` takes `%55`. -/
def stageCallsNull (win : Nat) : Calls := fun callee args mem next =>
  if callee = "malloc" then some { ret := .ptr 0, mem := mem, next := next }
  else stageCalls 0 win callee args mem next

/-- The masks branch is `envForUnit` at the mask record: the first unit test the
chain reaches. -/
theorem stageCalls_masks (arena win : Nat) :
    stageCalls arena win masksSymbol =
      envForUnit masksSymbol Γ_masks s1Calls s1MasksFunction masksSymbol := by
  funext args mem next
  simp only [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]
  rfl

/-- The B8 branch is `envForUnit` at the B8 record. -/
theorem stageCalls_entry_b8 (arena win : Nat) :
    stageCalls arena win entryB8Symbol =
      envForUnit entryB8Symbol Γ_entry_b8 entryCalls entryB8Function entryB8Symbol := by
  funext args mem next
  simp only [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]
  rfl

/-- The escape branch is `envForUnit` at the escape record. -/
theorem stageCalls_escape (arena win : Nat) :
    stageCalls arena win escapeListSymbol =
      envForUnit escapeListSymbol (Γ_escape_positions win escapePositionsBudget)
        (escapeListCalls Γ_xl_batch) escapeListFunction escapeListSymbol := by
  funext args mem next
  simp only [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]
  rfl

/-! ### The loop's model-indexed state -/

/-- The per-block entry stream cut at block `i`. -/
def kEntryPrefix (bs : List UInt8) (i : Nat) : List Nat :=
  ((List.range i).map (fun t => positionsOf (stage1Word bs t) (64 * t))).flatten

/-- One block's entry positions. -/
def kEntryBlock (bs : List UInt8) (i : Nat) : List Nat :=
  positionsOf (kEntryWord bs i (stage1PrevS bs i)) (64 * i)

/-- The per-block escape stream cut at block `i` (the model's own `kEscapeGo` at
base 0). -/
def kEscapePrefix (bs : List UInt8) (i : Nat) : List Nat := kEscapeGo bs i 0

/-- The block's escape positions at the document's own offsets: the model's `kEscapeBlock` is
block-relative, while the unit's post is lifted by `blockAddr blk0`. -/
def kEscapeBlockAt (bs : List UInt8) (i : Nat) : List Nat :=
  (kEscapeBlock bs i).map (fun k => 64 * i + k)

/-- The quote accumulator after `i` blocks: block 80's `%84`/`%88`. -/
def kQuotePrefix (bs : List UInt8) (i : Nat) : BitVec 64 :=
  (List.range i).foldl (fun acc t => acc ||| quoteWord bs t) 0

/-- The last byte of block `i - 1` is a backslash: the carry slot's `esc_open`
word. -/
def lastBackslash (bs : List UInt8) (i : Nat) : Bool :=
  if i = 0 then false
  else IsBackslashB (JsonScanSpec.blockHi (padded bs) (i - 1) ⟨31, by decide⟩)

/-- The 24-byte classifier carry slot at block `i`, in the `(opened, ppar,
inside)` spelling `s1_masks_refines` reads. -/
def kCarrySlot (bs : List UInt8) (i : Nat) : List UInt8 :=
  carrySlot (lastBackslash bs i) (kCarry bs i).oddRun (kCarry bs i).inside

/-- The loop's exit relation: the two staged streams, their counts, and the
quote accumulator. -/
def StageStaged {l : Limits} (bs : List UInt8) (fr : StageFrame l bs)
    (mem : Mem) : Prop :=
  readLanes32 mem fr.arena.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
  readLanes32 mem fr.arena.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
  readBytes mem fr.xcount 8 = some (wordBytes 8 (kEscapePositions bs).length)

/-- The walk's staged inputs at the addresses the walk is called with.  The
`any_hi` word at `%10 + 64` is written by block 202, outside the slice, so no
memory clause about it is made. -/
def WalkStaged {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) : Prop :=
  readLanes32 mem fr.arena.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
  readLanes32 mem fr.arena.xp (kEscapePositions bs).length = some (kEscapePositions bs)

/-- The twelve arguments block 202 passes. -/
def walkArgs {l : Limits} {bs : List UInt8} (fr : StageFrame l bs) : List Value :=
  [.ptr fr.data, .ptr fr.arena.win, .int 64 (BitVec.ofNat 64 bs.length),
   .ptr fr.arena.ep, .int 64 (BitVec.ofNat 64 (kEntryPositions bs).length),
   .ptr fr.arena.xp, .int 64 (BitVec.ofNat 64 (kEscapePositions bs).length),
   .ptr fr.arena.scratch, .int 64 (BitVec.ofNat 64 (bs.length + 64)),
   .ptr (fr.alloc + 80), .ptr (fr.alloc + 216), .ptr (fr.alloc + 104)]

/-- The loop head's facts at any head: the window, both stream prefixes, the count
slot, the arena's escape capacity, the carry slot and pair, the quote and the
previous block's lane-sixty-three bit, and the loop's fixed pointers. -/
def StageLoopHead (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
    (mem : Mem) (env : Env) : Prop :=
  i ≤ blocksOf bs.length ∧
  readBytes mem ar.win (64 * blocksOf bs.length) = some (padded bs) ∧
  readLanes32 mem ar.ep k = some (kEntryPrefix bs i) ∧
  readLanes32 mem ar.xp nxp = some (kEscapePrefix bs i) ∧
  readBytes mem xcount 8 = some (wordBytes 8 nxp) ∧
  HasBytes mem ar.xp (4 * ar.xpWords) ∧
  readBytes mem carry 24 = some (kCarrySlot bs i) ∧
  carryPair mem xcarry (kCarry bs i) (lastBackslash bs i) (kCarry bs i).oddRun ∧
  quote = kQuotePrefix bs i ∧
  prevS = stage1PrevS bs i ∧
  lookupName env "%79" = some (.int 64 (BitVec.ofNat 64 (blocksOf bs.length))) ∧
  lookupName env "%70" = some (.ptr ar.win) ∧
  lookupName env "%60" = some (.ptr ar.ep) ∧
  lookupName env "%64" = some (.ptr ar.xp) ∧
  lookupName env "%9"  = some (.ptr xcount) ∧
  lookupName env "%13" = some (.ptr carry) ∧
  lookupName env "%14" = some (.ptr masks) ∧
  lookupName env "%15" = some (.ptr xcarry) ∧
  lookupName env "%74" = some (.ptr (masks + 8)) ∧
  lookupName env "%75" = some (.ptr (masks + 16)) ∧
  lookupName env "%76" = some (.ptr (masks + 24)) ∧
  lookupName env "%77" = some (.ptr (masks + 32)) ∧
  lookupName env "%78" = some (.ptr (masks + 40)) ∧
  lookupName env "%16" = some (.ptr entw) ∧
  lookupName env "%1"  = some (.int 64 (BitVec.ofNat 64 bs.length))

/-- The loop head's invariant at block 80, `env` at `pre = some "80"`: the head's
shared facts and the four registers block 80's phis select from the backedge. -/
def StageLoopInv (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
    (mem : Mem) (env : Env) : Prop :=
  StageLoopHead bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env ∧
  lookupName env "%115" = some (.int 64 (BitVec.ofNat 64 i)) ∧
  lookupName env "%111" = some (.int 64 (BitVec.ofNat 64 k)) ∧
  lookupName env "%104" = some (.int 64 (BitVec.ofNat 64 (if prevS then 1 else 0))) ∧
  lookupName env "%88"  = some (.int 64 quote)

/-- The loop's write separations: the window, `ep`, `xp`, the 48-byte mask record,
the two carry slots, the entry word slot and the escape count are pairwise disjoint at
the emitted extents. -/
def StageLoopSeparated (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) : Prop :=
  RegionsApart ar.win (64 * blocksOf bs.length) ar.ep (4 * ar.epWords) ∧
  RegionsApart ar.win (64 * blocksOf bs.length) ar.xp (4 * ar.xpWords) ∧
  RegionsApart ar.ep (4 * ar.epWords) ar.xp (4 * ar.xpWords) ∧
  RegionsApart entw 8 ar.ep (4 * ar.epWords) ∧
  RegionsApart entw 8 xcarry 16 ∧
  RegionsApart xcount 8 ar.xp (4 * ar.xpWords) ∧
  RegionsApart carry 24 xcarry 16 ∧
  RegionsApart masks 48 ar.win (64 * blocksOf bs.length) ∧
  RegionsApart masks 48 ar.ep (4 * ar.epWords) ∧
  RegionsApart masks 48 ar.xp (4 * ar.xpWords) ∧
  RegionsApart masks 48 entw 8 ∧
  RegionsApart masks 48 carry 24 ∧
  RegionsApart masks 48 xcarry 16 ∧
  RegionsApart masks 48 xcount 8 ∧
  RegionsApart ar.win (64 * blocksOf bs.length) carry 24 ∧
  RegionsApart ar.xp (4 * ar.xpWords) carry 24 ∧
  RegionsApart ar.ep (4 * ar.epWords) carry 24 ∧
  RegionsApart ar.ep (4 * ar.epWords) xcarry 16 ∧
  RegionsApart ar.win (64 * blocksOf bs.length) xcount 8 ∧
  RegionsApart ar.win (64 * blocksOf bs.length) xcarry 16 ∧
  RegionsApart ar.ep (4 * ar.epWords) xcount 8 ∧
  RegionsApart carry 24 xcount 8 ∧
  RegionsApart xcount 8 xcarry 16 ∧
  RegionsApart ar.xp (4 * ar.xpWords) xcarry 16 ∧
  RegionsApart entw 8 ar.win (64 * blocksOf bs.length) ∧
  RegionsApart entw 8 ar.xp (4 * ar.xpWords) ∧
  RegionsApart entw 8 carry 24 ∧
  RegionsApart entw 8 xcount 8

/-- The gate block's fuel: `entry` -> `26`/`27`/`32`/`36`/`41` -> `55`. -/
def stageGateBudget : Nat := 8

/-! ### The fixture

The module's own text, the parsed body, and the two pins.  The header records
the normalisation: metadata suffixes and `disjoint` dropped, the call-site group
`#21` kept with its one droppable member, `#22` on `malloc` dropped, call-argument
and definition-parameter attributes dropped where the reader accepts their
absence.  No opcode or operand of the pinned blocks is edited. -/

/-- The staging slice as committed. -/
def tapeStagingSrc : String :=
  include_str "../../../../probes/install/ir/tape-flat-staging.ll"

/-- The parsed fixture's body: thirty-six blocks — the gate, the block loop, the
post-loop's two UTF-8 callers, the tail check, the refusal arm, the writer
stores, the `any_hi` prefilter and the walk call. -/
def tapeStagingFunction : Function :=
{
  name := "leanllvm_json_tape",
  retTy := .int 64,
  params := [("%0", .ptr), ("%1", .int 64), ("%2", .int 64), ("%3", .int 64), ("%4", .int 64), ("%5", .ptr), ("%6", .int 64), ("%7", .ptr)],
  blocks :=
  [
   {
     name := "entry",
     instrs :=
       [
       .alloca "%9" (.int 64) 8,
       .alloca "%10" (.struct "TapeWriter" 72) 8,
       .alloca "%11" (.struct "loads_limits" 24) 8,
       .alloca "%12" (.struct "loads_error" 16) 8,
       .alloca "%13" (.struct "s1_carry" 24) 8,
       .alloca "%14" (.struct "s1_masks" 48) 8,
       .alloca "%15" (.array 2 (.int 64)) 16,
       .alloca "%16" (.int 64) 8,
       .alloca "%17" (.struct "loads_sink" 80) 8,
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 8), (.ptr, .reg "%9")],
       .store (.int 64) (lit 64 0) (.reg "%9"),
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 72), (.ptr, .reg "%10")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%11")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%12")],
       .gep "%18" (.int 8) (.reg "%7") (lit 64 8),
       .gep "%19" (.int 8) (.reg "%7") (lit 64 16),
       .gep "%20" (.int 8) (.reg "%7") (lit 64 24),
       .gep "%21" (.int 8) (.reg "%7") (lit 64 32),
       .gep "%22" (.int 8) (.reg "%7") (lit 64 40),
       .icmp "%23" .ugt 64 (.reg "%1") (.reg "%2"),
       .icmp "%24" .ugt 64 (.reg "%1") (lit 64 1073741823),
       .binop "%25" .or 1 (.reg "%24") (.reg "%23"),
       .callVoid "llvm.memset.p0.i64" [(.ptr, .reg "%7"), (.int 8, lit 8 0), (.int 64, lit 64 48), (.int 1, lit 1 0)],
       ],
     term := .condbr (.reg "%25") "26" "27" }
  ,
   {
     name := "26",
     instrs :=
       [
       .store (.int 64) (lit 64 2) (.reg "%7"),
       .store (.int 64) (.reg "%1") (.reg "%21"),
       ],
     term := .br "245" }
  ,
   {
     name := "27",
     instrs :=
       [
       .icmp "%28" .ugt 64 (.reg "%1") (lit 64 2),
       ],
     term := .condbr (.reg "%28") "29" "41" }
  ,
   {
     name := "29",
     instrs :=
       [
       .load "%30" (.int 8) (.reg "%0"),
       .icmp "%31" .eq 8 (.reg "%30") (lit 8 (-17)),
       ],
     term := .condbr (.reg "%31") "32" "41" }
  ,
   {
     name := "32",
     instrs :=
       [
       .gep "%33" (.int 8) (.reg "%0") (lit 64 1),
       .load "%34" (.int 8) (.reg "%33"),
       .icmp "%35" .eq 8 (.reg "%34") (lit 8 (-69)),
       ],
     term := .condbr (.reg "%35") "36" "41" }
  ,
   {
     name := "36",
     instrs :=
       [
       .gep "%37" (.int 8) (.reg "%0") (lit 64 2),
       .load "%38" (.int 8) (.reg "%37"),
       .icmp "%39" .eq 8 (.reg "%38") (lit 8 (-65)),
       ],
     term := .condbr (.reg "%39") "40" "41" }
  ,
   {
     name := "40",
     instrs :=
       [
       .store (.int 64) (lit 64 1) (.reg "%7"),
       .store (.int 64) (lit 64 16) (.reg "%18"),
       ],
     term := .br "245" }
  ,
   {
     name := "41",
     instrs :=
       [
       .binop "%42" .add 64 (.reg "%1") (lit 64 63),
       .binop "%43" .lshr 64 (.reg "%42") (lit 64 6),
       .binop "%44" .and 64 (.reg "%42") (lit 64 2147483584),
       .binop "%45" .or 64 (.reg "%44") (lit 64 8),
       .binop "%46" .add 64 (.reg "%44") (lit 64 72),
       .binop "%47" .add 64 (.reg "%1") (lit 64 64),
       .binop "%48" .add 64 (.reg "%45") (.reg "%46"),
       .binop "%49" .shl 64 (.reg "%48") (lit 64 2),
       .binop "%50" .add 64 (.reg "%1") (lit 64 163),
       .binop "%51" .add 64 (.reg "%50") (.reg "%47"),
       .binop "%52" .add 64 (.reg "%51") (.reg "%49"),
       .call "%53" (.ptr) "malloc" [(.int 64, .reg "%52")],
       .icmpPtr "%54" .eq (.reg "%53") (.imm .null),
       ],
     term := .condbr (.reg "%54") "55" "56" }
  ,
   {
     name := "55",
     instrs :=
       [
       .store (.int 64) (lit 64 5) (.reg "%7"),
       ],
     term := .br "245" }
  ,
   {
     name := "56",
     instrs :=
       [
       .ptrtoint "%57" (.reg "%53"),
       .binop "%58" .add 64 (.reg "%57") (lit 64 15),
       .binop "%59" .and 64 (.reg "%58") (lit 64 (-16)),
       .inttoptr "%60" (.reg "%59"),
       .binop "%61" .shl 64 (.reg "%45") (lit 64 2),
       .binop "%62" .add 64 (.reg "%58") (.reg "%61"),
       .binop "%63" .and 64 (.reg "%62") (lit 64 (-16)),
       .inttoptr "%64" (.reg "%63"),
       .binop "%65" .shl 64 (.reg "%46") (lit 64 2),
       .binop "%66" .add 64 (.reg "%63") (.reg "%65"),
       .inttoptr "%67" (.reg "%66"),
       .binop "%68" .add 64 (.reg "%66") (.reg "%47"),
       .inttoptr "%69" (.reg "%68"),
       .gep "%70" (.int 8) (.reg "%69") (lit 64 3),
       .callVoid "llvm.memset.p0.i64" [(.ptr, .reg "%69"), (.int 8, lit 8 0), (.int 64, lit 64 3), (.int 1, lit 1 0)],
       .gep "%71" (.int 8) (.reg "%70") (.reg "%1"),
       .callVoid "llvm.memset.p0.i64" [(.ptr, .reg "%71"), (.int 8, lit 8 0), (.int 64, lit 64 128), (.int 1, lit 1 0)],
       .callVoid "llvm.memcpy.p0.p0.i64" [(.ptr, .reg "%70"), (.ptr, .reg "%0"), (.int 64, .reg "%1"), (.int 1, lit 1 0)],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
       .callVoid "llvm.memset.p0.i64" [(.ptr, .reg "%15"), (.int 8, lit 8 0), (.int 64, lit 64 16), (.int 1, lit 1 0)],
       .callVoid "llvm.memset.p0.i64" [(.ptr, .reg "%13"), (.int 8, lit 8 0), (.int 64, lit 64 24), (.int 1, lit 1 0)],
       .icmp "%72" .eq 64 (.reg "%1") (lit 64 0),
       ],
     term := .condbr (.reg "%72") "117" "73" }
  ,
   {
     name := "73",
     instrs :=
       [
       .gep "%74" (.int 8) (.reg "%14") (lit 64 8),
       .gep "%75" (.int 8) (.reg "%14") (lit 64 16),
       .gep "%76" (.int 8) (.reg "%14") (lit 64 24),
       .gep "%77" (.int 8) (.reg "%14") (lit 64 32),
       .gep "%78" (.int 8) (.reg "%14") (lit 64 40),
       .call "%79" (.int 64) "llvm.umax.i64" [(.int 64, .reg "%43"), (.int 64, lit 64 1)],
       ],
     term := .br "80" }
  ,
   {
     name := "80",
     instrs :=
       [
       .phi "%81" (.int 64) [("73", lit 64 0), ("80", .reg "%115")],
       .phi "%82" (.int 64) [("73", lit 64 0), ("80", .reg "%111")],
       .phi "%83" (.int 64) [("73", lit 64 0), ("80", .reg "%104")],
       .phi "%84" (.int 64) [("73", lit 64 0), ("80", .reg "%88")],
       .binop "%85" .shl 64 (.reg "%81") (lit 64 6),
       .gep "%86" (.int 8) (.reg "%70") (.reg "%85"),
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 8), (.ptr, .reg "%16")],
       .callVoid "leanllvm_json_s1_masks" [(.ptr, .reg "%86"), (.ptr, .reg "%13"), (.ptr, .reg "%14")],
       .load "%87" (.int 64) (.reg "%14"),
       .binop "%88" .or 64 (.reg "%87") (.reg "%84"),
       .load "%89" (.int 64) (.reg "%74"),
       .load "%90" (.int 64) (.reg "%75"),
       .load "%91" (.int 64) (.reg "%76"),
       .binop "%92" .or 64 (.reg "%87") (.reg "%91"),
       .binop "%93" .or 64 (.reg "%92") (.reg "%89"),
       .binop "%94" .or 64 (.reg "%93") (.reg "%90"),
       .binop "%95" .xor 64 (.reg "%94") (lit 64 (-1)),
       .binop "%96" .xor 64 (.reg "%90") (lit 64 (-1)),
       .binop "%97" .and 64 (.reg "%89") (.reg "%96"),
       .binop "%98" .shl 64 (.reg "%95") (lit 64 1),
       .binop "%99" .or 64 (.reg "%98") (.reg "%83"),
       .binop "%100" .xor 64 (.reg "%99") (lit 64 (-1)),
       .binop "%101" .and 64 (.reg "%100") (.reg "%95"),
       .binop "%102" .or 64 (.reg "%97") (.reg "%101"),
       .binop "%103" .or 64 (.reg "%102") (.reg "%87"),
       .binop "%104" .lshr 64 (.reg "%95") (lit 64 63),
       .binop "%105" .sub 64 (.reg "%1") (.reg "%85"),
       .icmp "%106" .ult 64 (.reg "%105") (lit 64 64),
       .binop "%107" .shl 64 (lit 64 (-1)) (.reg "%105"),
       .binop "%108" .xor 64 (.reg "%107") (lit 64 (-1)),
       .select "%109" (.int 64) (.reg "%106") (.reg "%108") (lit 64 (-1)),
       .binop "%110" .and 64 (.reg "%103") (.reg "%109"),
       .store (.int 64) (.reg "%110") (.reg "%16"),
       .call "%111" (.int 64) "leanllvm_json_entry_b8" [(.ptr, .reg "%16"), (.int 64, .reg "%81"), (.int 64, lit 64 1), (.ptr, .reg "%60"), (.int 64, .reg "%82")],
       .load "%112" (.int 64) (.reg "%77"),
       .load "%113" (.int 64) (.reg "%78"),
       .load "%114" (.int 64) (.reg "%75"),
       .callVoid "leanllvm_json_escape_list" [(.int 64, .reg "%112"), (.int 64, .reg "%113"), (.int 64, .reg "%114"), (.int 64, .reg "%81"), (.ptr, .reg "%64"), (.ptr, .reg "%9"), (.ptr, .reg "%15")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 8), (.ptr, .reg "%16")],
       .binop "%115" .add 64 (.reg "%81") (lit 64 1),
       .icmp "%116" .eq 64 (.reg "%115") (.reg "%79"),
       ],
     term := .condbr (.reg "%116") "120" "80" }
  ,
   {
     name := "117",
     instrs :=
       [
       .call "%118" (.int 64) "leanllvm_json_utf8" [(.ptr, .reg "%70"), (.int 64, .reg "%1"), (.int 32, lit 32 0)],
       .icmp "%119" .eq 64 (.reg "%118") (lit 64 0),
       ],
     term := .condbr (.reg "%119") "168" "167" }
  ,
   {
     name := "120",
     instrs :=
       [
       .icmp "%121" .eq 64 (.reg "%88") (lit 64 0),
       .call "%122" (.int 64) "leanllvm_json_utf8" [(.ptr, .reg "%70"), (.int 64, .reg "%1"), (.int 32, lit 32 0)],
       .icmp "%123" .eq 64 (.reg "%122") (lit 64 0),
       ],
     term := .condbr (.reg "%123") "124" "167" }
  ,
   {
     name := "124",
     instrs :=
       [
       .binop "%125" .add 64 (.reg "%1") (lit 64 (-1)),
       .icmp "%126" .eq 64 (.reg "%125") (lit 64 0),
       ],
     term := .condbr (.reg "%126") "149" "145" }
  ,
   {
     name := "127",
     instrs :=
       [
       .binop "%128" .add 64 (.reg "%1") (lit 64 (-2)),
       .icmp "%129" .eq 64 (.reg "%128") (lit 64 0),
       ],
     term := .condbr (.reg "%129") "149" "130" }
  ,
   {
     name := "130",
     instrs :=
       [
       .gep "%131" (.int 8) (.reg "%70") (.reg "%128"),
       .load "%132" (.int 8) (.reg "%131"),
       .icmp "%133" .slt 8 (.reg "%132") (lit 8 (-64)),
       ],
     term := .condbr (.reg "%133") "134" "149" }
  ,
   {
     name := "134",
     instrs :=
       [
       .binop "%135" .add 64 (.reg "%1") (lit 64 (-3)),
       .icmp "%136" .eq 64 (.reg "%135") (lit 64 0),
       ],
     term := .condbr (.reg "%136") "149" "137" }
  ,
   {
     name := "137",
     instrs :=
       [
       .gep "%138" (.int 8) (.reg "%69") (.reg "%1"),
       .load "%139" (.int 8) (.reg "%138"),
       .icmp "%140" .slt 8 (.reg "%139") (lit 8 (-64)),
       ],
     term := .condbr (.reg "%140") "141" "149" }
  ,
   {
     name := "141",
     instrs :=
       [
       .binop "%142" .add 64 (.reg "%1") (lit 64 (-4)),
       .icmp "%143" .eq 64 (.reg "%142") (lit 64 0),
       .select "%144" (.int 64) (.reg "%143") (lit 64 0) (.reg "%142"),
       ],
     term := .br "149" }
  ,
   {
     name := "145",
     instrs :=
       [
       .gep "%146" (.int 8) (.reg "%70") (.reg "%125"),
       .load "%147" (.int 8) (.reg "%146"),
       .icmp "%148" .slt 8 (.reg "%147") (lit 8 (-64)),
       ],
     term := .condbr (.reg "%148") "127" "149" }
  ,
   {
     name := "149",
     instrs :=
       [
       .phi "%150" (.int 64) [("124", lit 64 0), ("127", lit 64 0), ("145", .reg "%125"), ("130", .reg "%128"), ("134", lit 64 0), ("137", .reg "%135"), ("141", .reg "%144")],
       .gep "%151" (.int 8) (.reg "%70") (.reg "%150"),
       .load "%152" (.int 8) (.reg "%151"),
       .icmp "%153" .sgt 8 (.reg "%152") (lit 8 (-1)),
       ],
     term := .condbr (.reg "%153") "163" "154" }
  ,
   {
     name := "154",
     instrs :=
       [
       .binop "%155" .add 8 (.reg "%152") (lit 8 62),
       .icmp "%156" .ult 8 (.reg "%155") (lit 8 30),
       ],
     term := .condbr (.reg "%156") "163" "157" }
  ,
   {
     name := "157",
     instrs :=
       [
       .binop "%158" .and 8 (.reg "%152") (lit 8 (-16)),
       .icmp "%159" .eq 8 (.reg "%158") (lit 8 (-32)),
       ],
     term := .condbr (.reg "%159") "163" "160" }
  ,
   {
     name := "160",
     instrs :=
       [
       .binop "%161" .add 8 (.reg "%152") (lit 8 16),
       .icmp "%162" .ult 8 (.reg "%161") (lit 8 5),
       ],
     term := .condbr (.reg "%162") "163" "167" }
  ,
   {
     name := "163",
     instrs :=
       [
       .phi "%164" (.int 64) [("149", lit 64 1), ("154", lit 64 2), ("157", lit 64 3), ("160", lit 64 4)],
       .binop "%165" .sub 64 (.reg "%1") (.reg "%150"),
       .icmp "%166" .eq 64 (.reg "%165") (.reg "%164"),
       ],
     term := .condbr (.reg "%166") "168" "167" }
  ,
   {
     name := "167",
     instrs :=
       [
       .callVoid "free" [(.ptr, .reg "%53")],
       .store (.int 64) (lit 64 1) (.reg "%7"),
       .store (.int 64) (lit 64 7) (.reg "%18"),
       .store (.int 64) (.reg "%1") (.reg "%21"),
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")],
       ],
     term := .br "245" }
  ,
   {
     name := "168",
     instrs :=
       [
       .phi "%169" (.int 1) [("163", .reg "%121"), ("117", lit 1 (-1))],
       .phi "%170" (.int 64) [("163", .reg "%111"), ("117", lit 64 0)],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")],
       .store (.int 64) (.reg "%2") (.reg "%11"),
       .gep "%171" (.int 8) (.reg "%11") (lit 64 8),
       .store (.int 64) (.reg "%3") (.reg "%171"),
       .gep "%172" (.int 8) (.reg "%11") (lit 64 16),
       .store (.int 64) (.reg "%4") (.reg "%172"),
       .store (.ptr) (.reg "%5") (.reg "%10"),
       .gep "%173" (.int 8) (.reg "%10") (lit 64 8),
       .store (.int 64) (.reg "%6") (.reg "%173"),
       .gep "%174" (.int 8) (.reg "%10") (lit 64 16),
       .store (.int 64) (lit 64 0) (.reg "%174"),
       .gep "%175" (.int 8) (.reg "%10") (lit 64 24),
       .store (.ptr) (.reg "%0") (.reg "%175"),
       .gep "%176" (.int 8) (.reg "%10") (lit 64 32),
       .store (.int 64) (.reg "%1") (.reg "%176"),
       .gep "%177" (.int 8) (.reg "%10") (lit 64 40),
       .gep "%178" (.int 8) (.reg "%10") (lit 64 48),
       .gep "%179" (.int 8) (.reg "%10") (lit 64 56),
       .callVoid "llvm.memset.p0.i64" [(.ptr, .reg "%177"), (.int 8, lit 8 0), (.int 64, lit 64 24), (.int 1, lit 1 0)],
       ],
     term := .condbr (.reg "%169") "202" "180" }
  ,
   {
     name := "180",
     instrs :=
       [
       .binop "%181" .and 64 (.reg "%1") (lit 64 1073741792),
       ],
     term := .br "182" }
  ,
   {
     name := "182",
     instrs :=
       [
       .phi "%183" (.int 64) [("180", lit 64 0), ("188", .reg "%184")],
       .binop "%184" .add 64 (.reg "%183") (lit 64 32),
       .icmp "%185" .ugt 64 (.reg "%184") (.reg "%1"),
       ],
     term := .condbr (.reg "%185") "186" "188" }
  ,
   {
     name := "186",
     instrs :=
       [
       .icmp "%187" .eq 64 (.reg "%181") (.reg "%1"),
       ],
     term := .condbr (.reg "%187") "202" "195" }
  ,
   {
     name := "188",
     instrs :=
       [
       .gep "%189" (.int 8) (.reg "%0") (.reg "%183"),
       .load "%190" (.vec 32 (.int 8)) (.reg "%189"),
       .binopVec "%191" .and 32 8 (.reg "%190") (.imm (.splat 32 8 (BitVec.ofInt 8 (-9)))),
       .icmpVec "%192" .eq 32 8 (.reg "%191") (.imm (.splat 32 8 (BitVec.ofInt 8 (-73)))),
       .bitcastMask "%193" 32 (.reg "%192"),
       .icmp "%194" .eq 32 (.reg "%193") (lit 32 0),
       ],
     term := .condbr (.reg "%194") "182" "202" }
  ,
   {
     name := "195",
     instrs :=
       [
       .phi "%196" (.int 64) [("199", .reg "%200"), ("186", .reg "%181")],
       .gep "%197" (.int 8) (.reg "%0") (.reg "%196"),
       .load "%198" (.int 8) (.reg "%197"),
       ],
     term := .switch (.int 8) (.reg "%198") "199" [(.int 8 (BitVec.ofInt 8 (-73)), "202"), (.int 8 (BitVec.ofInt 8 (-65)), "202")] }
  ,
   {
     name := "199",
     instrs :=
       [
       .binop "%200" .add 64 (.reg "%196") (lit 64 1),
       .icmp "%201" .eq 64 (.reg "%200") (.reg "%1"),
       ],
     term := .condbr (.reg "%201") "202" "195" }
  ,
   {
     name := "202",
     instrs :=
       [
       .phi "%203" (.int 32) [("168", lit 32 0), ("186", lit 32 0), ("199", lit 32 0), ("195", lit 32 1), ("195", lit 32 1), ("188", lit 32 1)],
       .gep "%204" (.int 8) (.reg "%10") (lit 64 64),
       .store (.int 32) (.reg "%203") (.reg "%204"),
       .callVoid "llvm.lifetime.start.p0" [(.int 64, lit 64 80), (.ptr, .reg "%17")],
       .callVoid "llvm.memcpy.p0.p0.i64" [(.ptr, .reg "%17"), (.ptr, .global "@__const.leanllvm_json_tape.sink"), (.int 64, lit 64 80), (.int 1, lit 1 0)],
       .store (.ptr) (.reg "%10") (.reg "%17"),
       .load "%205" (.int 64) (.reg "%9"),
       .call "%206" (.int 32) "leanllvm_json_walk" [(.ptr, .reg "%0"), (.ptr, .reg "%70"), (.int 64, .reg "%1"), (.ptr, .reg "%60"), (.int 64, .reg "%170"), (.ptr, .reg "%64"), (.int 64, .reg "%205"), (.ptr, .reg "%67"), (.int 64, .reg "%47"), (.ptr, .reg "%11"), (.ptr, .reg "%17"), (.ptr, .reg "%12")],
       ],
     term := .ret (.int 64) (some (lit 64 0)) }
  ,
   {
     name := "245",
     instrs :=
       [
       .phi "%246" (.int 64) [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)],
       ],
     term := .ret (.int 64) (some (.reg "%246")) }
  ] }

-- The literal above is the parsed fixture, and the fixture is the parsed literal.
#guard decide (JsonPipelineIR.firstFunction tapeStagingSrc = some tapeStagingFunction)
#guard decide (JsonPipelineIR.parsedDeclCount tapeStagingSrc = some 12)

/-- The body's call targets, in text order (read off the parsed AST). -/
def tapeStagingCallTargets : List String :=
  ["llvm.lifetime.start.p0", "llvm.lifetime.start.p0", "llvm.lifetime.start.p0",
   "llvm.lifetime.start.p0", "llvm.memset.p0.i64", "malloc",
   "llvm.memset.p0.i64", "llvm.memset.p0.i64", "llvm.memcpy.p0.p0.i64",
   "llvm.lifetime.start.p0", "llvm.lifetime.start.p0", "llvm.lifetime.start.p0",
   "llvm.memset.p0.i64", "llvm.memset.p0.i64", "llvm.umax.i64",
   "llvm.lifetime.start.p0", "leanllvm_json_s1_masks", "leanllvm_json_entry_b8",
   "leanllvm_json_escape_list", "llvm.lifetime.end.p0", "leanllvm_json_utf8",
   "leanllvm_json_utf8", "free", "llvm.lifetime.end.p0", "llvm.lifetime.end.p0",
   "llvm.lifetime.end.p0", "llvm.lifetime.end.p0", "llvm.lifetime.end.p0",
   "llvm.lifetime.end.p0", "llvm.memset.p0.i64", "llvm.lifetime.start.p0",
   "llvm.memcpy.p0.p0.i64", "leanllvm_json_walk"]

/-- The body's allocation types, in text order: the entry block's nine slots. -/
def tapeStagingAllocaTypes : List Ty :=
  [.int 64, .struct "TapeWriter" 72, .struct "loads_limits" 24,
   .struct "loads_error" 16, .struct "s1_carry" 24, .struct "s1_masks" 48,
   .array 2 (.int 64), .int 64, .struct "loads_sink" 80]

-- The census, enumerated from the pinned AST.
#guard decide (tapeStagingFunction.blocks.length = 36)
#guard decide (JsonPipelineIR.callTargets tapeStagingFunction = tapeStagingCallTargets)
#guard decide (JsonPipelineIR.allocaTypes tapeStagingFunction = tapeStagingAllocaTypes)
#guard retsValued tapeStagingFunction

/-! ### The ledger

The statements below are stated over the parsed fixture, in the slice's call
environment: `stageCalls` answers `malloc` with the arena base (`stageCallsNull`
answers null), `free` with the caller's memory, `memset`/`memcpy` with the exact
byte functions, `umax` with the unsigned maximum, and resolves the three unit
symbols at their own records and bodies.  The frame's slot offsets, the arena's
slot counts and `arenaBytes` are definitions, not hypotheses.

The rows take four shapes:

* the gate row returns `stageGate`'s refusal words — status 2 with the input
  offset, status 1 with reason 16, and the `malloc` failure's 5 — writing the
  48-byte outcome header and nothing else;
* the block rows are stated at the caller's own `(lo, hi, st)`: the six mask
  words (`masks_at_block`), the entry-word formula (`entryWord_at_block`, a
  rewrite identity on the formula, not a derivation from the instructions), and
  the escape call's document-relative positions, count and carry
  (`escape_at_block`, whose escape cursor is bounded by the staged capacity,
  `nxp ≤ 64 * blocksOf bs.length`);
* the loop rows carry a `LoopFuel.Path` from the loop head to the next head or
  to `120`, with the gate's steps inside the bound, and the walk row states the
  exit state's staged streams and its twelve argument cells;
* the accept frame is the run's write set: the outcome header, the mask record,
  the two streams, the window, and the four frame slots `carry`, `xcarry`,
  `entw` and `xcount`.

`masks_at_block`, `entryWord_at_block` and `escape_at_block` are closed; every
other row is a `def … : Prop` statement record, proved by its own module. -/

/-! ### Proof helpers

The scaffold's proof support: a void body returns no value, `natToBytes` at one
width is injective below the width's modulus, and a carry slot's three words
decide its three flags.  These are stated here because the unit records are
consumed at this caller's own shapes; each is a consequence of a definition
already imported, not a new axiom. -/

/-- **A body whose every block returns `void` returns no value.** -/
theorem runFuel_ret_none_of_void {calls : Calls} {f : Function}
    (hvoid : ∀ b ∈ f.blocks, b.term = .ret .void none) :
    ∀ (fuel : Nat) (s : State) (v : Option Value) (m : Mem),
      runFuel calls fuel f s = some (.ret v m) → v = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro s v m h
      simp [runFuel] at h
  | succ n ih =>
      intro s v m h
      cases hstep : LeanLLVM.step calls f s with
      | ub => simp [runFuel, hstep] at h
      | ret v' s' =>
          simp only [runFuel, hstep, Option.some.injEq, Outcome.ret.injEq] at h
          rw [← h.1]
          unfold LeanLLVM.step at hstep
          cases hb : f.findBlock s.pc with
          | none => simp [hb] at hstep
          | some b =>
              have hbmem : b ∈ f.blocks := findBlockList_mem hb
              rw [hb] at hstep
              dsimp only at hstep
              rw [hvoid b hbmem] at hstep
              cases hc : denoteCode calls b.instrs s with
              | none => simp [hc] at hstep
              | some s'' =>
                  have h' : none = v' ∧ s'' = s' := by
                    simpa [hc, execTerm] using hstep
                  exact h'.1.symm
      | jump s' =>
          simp only [runFuel, hstep] at h
          exact ih s' v m h

/-- **`natToBytes` at eight bytes is injective below `2 ^ 64`.** -/
theorem stagingNatToBytes8_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : natToBytes a 8 = natToBytes b 8) : a = b := by
  have h1 := congrArg bytesToNat h
  rw [natToBytes_toNat, natToBytes_toNat] at h1
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [h256, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

/-- A carry flag word decides its flag. -/
theorem stagingFlagBytes_inj {a b : Bool} (h : flagBytes a = flagBytes b) : a = b := by
  have h' : natToBytes (if a then 1 else 0) 8 = natToBytes (if b then 1 else 0) 8 := h
  have := stagingNatToBytes8_inj (by split <;> omega) (by split <;> omega) h'
  split at this <;> split at this <;> simp_all

/-- **A carry slot's two flag words decide the pair.** -/
theorem stagingCarrySlot_flags {a b c a' b' c' : Bool}
    (h : carrySlot a b c = carrySlot a' b' c') : a = a' ∧ b = b' := by
  have h' : flagBytes a ++ (flagBytes b ++ natToBytes (if c then 0xFFFFFFFFFFFFFFFF else 0) 8)
      = flagBytes a' ++
        (flagBytes b' ++ natToBytes (if c' then 0xFFFFFFFFFFFFFFFF else 0) 8) := h
  have hlen : (flagBytes a).length = (flagBytes a').length := by
    simp [flagBytes, natToBytes_length]
  obtain ⟨h1, hrest⟩ := List.append_inj h' hlen
  have hlen2 : (flagBytes b).length = (flagBytes b').length := by
    simp [flagBytes, natToBytes_length]
  obtain ⟨h2, -⟩ := List.append_inj hrest hlen2
  exact ⟨stagingFlagBytes_inj h1, stagingFlagBytes_inj h2⟩

/-- **A carry slot's third word decides its in-string flag.** -/
theorem stagingCarrySlot_inside {a b c a' b' c' : Bool}
    (h : carrySlot a b c = carrySlot a' b' c') : c = c' := by
  have h' : flagBytes a ++ (flagBytes b ++ natToBytes
        (if c then 0xFFFFFFFFFFFFFFFF else 0) 8) =
      flagBytes a' ++ (flagBytes b' ++ natToBytes
        (if c' then 0xFFFFFFFFFFFFFFFF else 0) 8) := h
  have hlen : (flagBytes a).length = (flagBytes a').length := by
    simp [flagBytes, natToBytes_length]
  obtain ⟨-, hrest⟩ := List.append_inj h' hlen
  have hlen2 : (flagBytes b).length = (flagBytes b').length := by
    simp [flagBytes, natToBytes_length]
  obtain ⟨-, h3⟩ := List.append_inj hrest hlen2
  have hv := stagingNatToBytes8_inj (a := if c then 0xFFFFFFFFFFFFFFFF else 0)
    (b := if c' then 0xFFFFFFFFFFFFFFFF else 0) (by split <;> omega)
    (by split <;> omega) h3
  by_cases hc : c <;> by_cases hc' : c' <;> simp_all

/-- **The two halves decide the block.** -/
theorem stagingBlock64_inj {lo hi lo' hi' : Block32} (h : block64 lo hi = block64 lo' hi') :
    lo = lo' ∧ hi = hi' := by
  unfold block64 at h
  have hlen : (List.ofFn lo).length = (List.ofFn lo').length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  constructor
  · funext j
    have hj := congrArg (fun l => l[j.1]?) h1
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left j.isLt,
      dite_eq_left j.isLt] at hj
    exact Option.some.inj hj
  · funext j
    have hj := congrArg (fun l => l[j.1]?) h2
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left j.isLt,
      dite_eq_left j.isLt] at hj
    exact Option.some.inj hj

/-- The loop's carry after a block is the unit's carry word. -/
theorem kCarry_succ_carry64 (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length) :
    kCarry bs (i + 1) =
      carry64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) := by
  rw [kCarry_succ bs hi]
  show classCarryAt (block64 (JsonScanSpec.blockLo (padded bs) i)
      (JsonScanSpec.blockHi (padded bs) i)) (kCarry bs i) 64 =
    carry64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i)
  rw [carry64_eq_classCarryAt]

/-- The run-open bit at a successor block. -/
theorem lastBackslash_succ (bs : List UInt8) (i : Nat) :
    lastBackslash bs (i + 1) =
      IsBackslashB (JsonScanSpec.blockHi (padded bs) i ⟨31, by decide⟩) := by
  simp [lastBackslash]

/-- **The window read at a block's offset is the block.** -/
theorem readBytes_block64 (bs : List UInt8) {i : Nat} (hi : i < blocksOf bs.length)
    {mem : Mem} {win : Nat}
    (hwin : readBytes mem win (64 * blocksOf bs.length) = some (padded bs)) :
    readBytes mem (win + 64 * i) 64 =
      some (block64 (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i)) := by
  rw [JsonS1BlocksPagePre.block64_blockLo_blockHi bs hi]
  exact JsonS1BlocksRefine.readBytes_docBlock mem bs win hwin hi

/-- **A void call's block step.**  Generic over the callee's argument list, so
the two lifetime markers, `memset`/`memcpy` and the escape list need no
per-arity step: `evalInstr` adopts the callee's memory and allocator state and
binds nothing. -/
theorem denoteCode_callVoid (calls : Calls) (env : Env) (s : State) (callee : String)
    (args : List (Ty × Operand)) {vs : List Value} {r : CallOutcome}
    (ha : evalOperands (stateAt env s) args = some vs)
    (hc : calls callee vs s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee args :: is) (stateAt env s) =
      denoteCode calls is (stateAt env { s with mem := r.mem, next := r.next }) := by
  have hstep : evalInstr calls (stateAt env s) (.callVoid callee args) =
      some (stateAt env { s with mem := r.mem, next := r.next }) := by
    simp only [stateAt] at ha hc ⊢
    simp only [evalInstr, ha, hc]
  exact denoteCode_cons_of calls (.callVoid callee args) is (stateAt env s)
    (stateAt env { s with mem := r.mem, next := r.next }) hstep (by rfl)

/-- **A value-returning call's block step.**  The result is bound to `d` in the
caller's environment, and the memory and allocator state are the callee's. -/
theorem denoteCode_call (calls : Calls) (env : Env) (s : State) (d callee : String)
    {ty : Ty} (args : List (Ty × Operand)) {vs : List Value} {r : CallOutcome}
    (ha : evalOperands (stateAt env s) args = some vs)
    (hc : calls callee vs s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.call d ty callee args :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
  have hstep : evalInstr calls (stateAt env s) (.call d ty callee args) =
      some (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) := by
    simp only [stateAt] at ha hc ⊢
    simp only [evalInstr, ha, hc]
  exact denoteCode_cons_of calls (.call d ty callee args) is (stateAt env s)
    (stateAt ((d, r.ret) :: env) { s with mem := r.mem, next := r.next }) hstep (by rfl)

/-- The gate's refusal arms: the input bound, the byte-order mark, and the
`malloc` failure. -/
def staging_gate_refusalsStatement : Prop :=
  ∀ (l : Limits) (bs : List UInt8) {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hmaxlt : l.maxInput < 2 ^ 64) (hbslt : bs.length < 2 ^ 64) ,
    -- inputTooLong: status 2, offset n
    ((bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
      ∃ M' : Mem,
        runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 2))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 2 0 0 0 bs.length 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)]) ∧
    -- the byte-order mark: status 1, reason 16, offset 0
    (¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
     bs.length ≥ 3 → bs[0]? = some 0xEF → bs[1]? = some 0xBB → bs[2]? = some 0xBF →
      ∃ M' : Mem,
        runFuel (stageCalls fr.base fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 1))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 1 16 0 0 0 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)]) ∧
    -- the malloc failure: status 5, every other word zero
    (¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) →
     ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧ bs[2]? = some 0xBF) →
      ∃ M' : Mem,
        runFuel (stageCallsNull fr.arena.win) stageGateBudget tapeStagingFunction
          (EntryState tapeStagingFunction fr.args mem fr.alloc) =
          some (.ret (some (.int 64 (BitVec.ofNat 64 5))) M') ∧
        readBytes M' fr.out 48 = some (headerBytes 5 0 0 0 0 0) ∧
        UnchangedOutside mem M' [(fr.out, 48)])

/-- The block's six masks, at the caller's own `(lo, hi, st)`. -/
theorem masks_at_block (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (i : Nat) (mem : Mem) (carry masks next : Nat)
    (hi : i < blocksOf bs.length)
    (hwin : readBytes mem ar.win (64 * blocksOf bs.length) = some (padded bs))
    (hcarry : readBytes mem carry 24 = some (kCarrySlot bs i))
    (hsep : RegionsApart (ar.win + 64 * i) 64 carry 24 ∧
            RegionsApart (ar.win + 64 * i) 64 masks 48 ∧
            RegionsApart carry 24 masks 48) :
    ∃ (mem' : Mem) (q d im w bs' ctl : BitVec 64),
      stageCalls base ar.win "leanllvm_json_s1_masks"
          [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem next = some
        { ret := voidRet, mem := mem', next := next } ∧
      q = specQuote64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) ∧
      d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) ∧
      im = specInString64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) ∧
      w = specSpace64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) ∧
      bs' = specBackslash64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) ∧
      ctl = specControl64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) ∧
      readBytes mem' masks 8 = some (wordBytes 8 q.toNat) ∧
      readBytes mem' (masks + 8) 8 = some (wordBytes 8 d.toNat) ∧
      readBytes mem' (masks + 16) 8 = some (wordBytes 8 im.toNat) ∧
      readBytes mem' (masks + 24) 8 = some (wordBytes 8 w.toNat) ∧
      readBytes mem' (masks + 32) 8 = some (wordBytes 8 bs'.toNat) ∧
      readBytes mem' (masks + 40) 8 = some (wordBytes 8 ctl.toNat) ∧
      readBytes mem' carry 24 = some (kCarrySlot bs (i + 1)) ∧
      UnchangedOutside mem mem' [(masks, 48), (carry, 24)]
  := by
  have hblock := readBytes_block64 bs hi hwin
  -- the incoming slot's run-open bit is the parity the unit's pre reads
  have hodd : (kCarry bs i).oddRun = (lastBackslash bs i && (kCarry bs i).oddRun) := by
    cases i with
    | zero => simp [kCarry, lastBackslash, classCarryAt]
    | succ j =>
        have hj : j < blocksOf bs.length := by omega
        rw [kCarry_succ_carry64 bs hj, lastBackslash_succ]
        exact carry64_oddRun_and_self _ _ _
  have hpre : Γ_masks.pre [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem next := by
    refine ⟨ar.win + 64 * i, carry, masks, JsonScanSpec.blockLo (padded bs) i,
      JsonScanSpec.blockHi (padded bs) i, kCarry bs i, lastBackslash bs i,
      (kCarry bs i).oddRun, rfl, hblock, ?_, hodd, ?_, ?_, ?_⟩
    · simpa only [kCarrySlot] using hcarry
    · exact hsep.1
    · exact hsep.2.1
    · exact hsep.2.2
  -- the unit's own run, at the record's budget
  obtain ⟨hcom, hpostAll⟩ := masks_satisfies
    [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem next hpre
  obtain ⟨v0, m0, hrun⟩ := hcom
  have hvoid : ∀ b ∈ s1MasksFunction.blocks, b.term = .ret .void none := by
    intro b hb
    simp only [s1MasksFunction, List.mem_singleton] at hb
    subst hb
    rfl
  have hv0 : v0 = none :=
    runFuel_ret_none_of_void (calls := s1Calls) (f := s1MasksFunction) hvoid
      (Γ_masks.budget [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem)
      (EntryState s1MasksFunction [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks]
        mem next) v0 m0 hrun
  have hrun' : runFuel s1Calls
      (Γ_masks.budget [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem)
      s1MasksFunction
      (EntryState s1MasksFunction [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks]
        mem next) = some (.ret none m0) := by
    rw [hrun, hv0]
  have hcall : stageCalls base ar.win "leanllvm_json_s1_masks"
      [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem next =
      some { ret := voidRet, mem := m0, next := next } := by
    rw [show "leanllvm_json_s1_masks" = masksSymbol from rfl, stageCalls_masks base ar.win]
    simp [envForUnit, hrun']
  have hpost : masksPost [.ptr (ar.win + 64 * i), .ptr carry, .ptr masks] mem m0 :=
    hpostAll (.ret none m0) (Or.inr ⟨_, hrun'⟩)
  simp only [masksPost] at hpost
  obtain ⟨p', c', o', lo', hi', st', op', pp', hargs, hblk', hcr', hod', hq', hd',
    him', hw', hbs', hctl', hcout, hun'⟩ := hpost
  -- the record's witnesses are this caller's own
  injection hargs with hp' hrest
  injection hrest with hc' hrest
  injection hrest with ho' _
  injection hp' with hp'
  injection hc' with hc'
  injection ho' with ho'
  subst hp'; subst hc'; subst ho'
  have hbEq : block64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i)
      = block64 lo' hi' := by
    rw [hblock] at hblk'
    exact Option.some.inj hblk'
  obtain ⟨hlo, hhi⟩ := stagingBlock64_inj hbEq
  subst hlo; subst hhi
  have hslot : carrySlot (lastBackslash bs i) (kCarry bs i).oddRun (kCarry bs i).inside
      = carrySlot op' pp' st'.inside := by
    have h1 : kCarrySlot bs i = carrySlot op' pp' st'.inside :=
      Option.some.inj (hcarry.symm.trans hcr')
    simpa only [kCarrySlot] using h1
  obtain ⟨hop, hpp⟩ := stagingCarrySlot_flags hslot
  have hins := stagingCarrySlot_inside hslot
  have hodd'' : st'.oddRun = (lastBackslash bs i && (kCarry bs i).oddRun) := by
    rw [hod', ← hop, ← hpp]
  have hstEq : st' = kCarry bs i := by
    have hf1 : st'.inside = (kCarry bs i).inside := hins.symm
    have hf2 : st'.oddRun = (kCarry bs i).oddRun := hodd''.trans hodd.symm
    generalize hk : kCarry bs i = k at hf1 hf2 ⊢
    cases st'
    cases k
    simp_all
  subst hstEq
  refine ⟨m0,
    specQuote64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i),
    specDelimiter64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i),
    specInString64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i),
    specSpace64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i),
    specBackslash64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i),
    specControl64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i),
    hcall, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [wordBytes] using hq'
  · simpa only [wordBytes] using hd'
  · simpa only [wordBytes] using him'
  · simpa only [wordBytes] using hw'
  · simpa only [wordBytes] using hbs'
  · simpa only [wordBytes] using hctl'
  · rw [kCarrySlot, lastBackslash_succ, kCarry_succ_carry64 bs hi]
    exact hcout
  · intro a hreg
    exact hun' a (hreg (carry, 24) (by simp)) (hreg (masks, 48) (by simp))

/-- **The literal formula is the model's word.**  Under the six mask hypotheses, the carry and the
length, the `BitVec` expression `%95`–`%110` writes is `kEntryWord bs i prevS`; and at the loop's
own carry it is `stage1Word bs i` (`kEntryWord_stage1`).

*What this is:* a rewrite identity between the expression's formula and the model's word.
*What this is not:* a derivation of the word from the IR instructions.  That the block's
instructions compute this value — the loads, the `or`/`xor`/`and`/`shl` chain, the store, the
call's outcome — is `C6`'s `block_eval`, and this row is one of its steps. -/
theorem entryWord_at_block (bs : List UInt8) (i : Nat) (prevS : Bool) (n : Nat)
    (q d im w : BitVec 64)
    (hq : q = specQuote64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hd : d = specDelimiter64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (him : im = specInString64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hw : w = specSpace64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
    (hprev : prevS = stage1PrevS bs i) (hn : n = bs.length) :
    (~~~(q ||| d ||| im ||| w) &&&
        ~~~((( ~~~(q ||| d ||| im ||| w)) <<< 1) ||| (if prevS then 1 else 0)) |||
        (d &&& ~~~im) ||| q) &&& limMask (n - 64 * i) = kEntryWord bs i prevS ∧
    kEntryWord bs i (stage1PrevS bs i) = stage1Word bs i
  := by
  constructor
  · subst hq; subst hd; subst him; subst hw; subst hprev; subst hn
    simp only [kEntryWord, entryMask64, structuralOnly64, scalarStarts64, specScalar64]
    ac_rfl
  · exact kEntryWord_stage1 bs i

/-- The non-triviality witness block: a quote, a backslash, a quote and a scalar
start, extended with a whitespace byte and a delimiter, so the six mask words of its
first block are pairwise distinct. -/
def witnessBlock : List UInt8 := [0x22, 0x5C, 0x22, 0x41, 0x20, 0x2C]

/- The witness block's six mask words, as the model computes them; the `#guard`s
below are the record, so a numeral that disagrees with the definitions fails the
build rather than being taken on trust. -/
#guard decide ((specQuote64 (JsonScanSpec.blockLo (padded witnessBlock) 0)
    (JsonScanSpec.blockHi (padded witnessBlock) 0) (kCarry witnessBlock 0)).toNat = 1)
#guard decide ((specDelimiter64 (JsonScanSpec.blockLo (padded witnessBlock) 0)
    (JsonScanSpec.blockHi (padded witnessBlock) 0) (kCarry witnessBlock 0)).toNat = 32)
#guard decide ((specInString64 (JsonScanSpec.blockLo (padded witnessBlock) 0)
    (JsonScanSpec.blockHi (padded witnessBlock) 0) (kCarry witnessBlock 0)).toNat = 18446744073709551615)
#guard decide ((specSpace64 (JsonScanSpec.blockLo (padded witnessBlock) 0)
    (JsonScanSpec.blockHi (padded witnessBlock) 0) (kCarry witnessBlock 0)).toNat = 16)
#guard decide ((specBackslash64 (JsonScanSpec.blockLo (padded witnessBlock) 0)
    (JsonScanSpec.blockHi (padded witnessBlock) 0) (kCarry witnessBlock 0)).toNat = 2)
#guard decide ((specControl64 (JsonScanSpec.blockLo (padded witnessBlock) 0)
    (JsonScanSpec.blockHi (padded witnessBlock) 0) (kCarry witnessBlock 0)).toNat = 18446744073709551552)
#guard decide ((kEntryWord witnessBlock 0 false).toNat = 1)

/-- `entryWord_at_block` is not a restatement of a tautology: at `i = 0`,
`prevS = false`, `n = 6`, the `%95`–`%110` formula at the witness block's four
mask words is the model's word, `kEntryWord witnessBlock 0 false` (the guards
above fix that word as `1`).  The two sides are different terms, so `rfl` does
not close it. -/
example :
    (~~~(BitVec.ofNat 64 1 ||| BitVec.ofNat 64 32 |||
        BitVec.ofNat 64 18446744073709551615 ||| BitVec.ofNat 64 16) &&&
      ~~~((( ~~~(BitVec.ofNat 64 1 ||| BitVec.ofNat 64 32 |||
            BitVec.ofNat 64 18446744073709551615 ||| BitVec.ofNat 64 16)) <<< 1) |||
        (0 : BitVec 64)) |||
      (BitVec.ofNat 64 32 &&& ~~~BitVec.ofNat 64 18446744073709551615) |||
      BitVec.ofNat 64 1) &&& limMask (6 - 64 * 0) =
      kEntryWord witnessBlock 0 false := by
  decide

/-- The six mask words of the same block are pairwise distinct, so the six-way
conjunction of `masks_at_block` is six facts, not one repeated. -/
example :
    ([specQuote64 (JsonScanSpec.blockLo (padded witnessBlock) 0) (JsonScanSpec.blockHi (padded witnessBlock) 0)
        (kCarry witnessBlock 0),
      specDelimiter64 (JsonScanSpec.blockLo (padded witnessBlock) 0) (JsonScanSpec.blockHi (padded witnessBlock) 0)
        (kCarry witnessBlock 0),
      specInString64 (JsonScanSpec.blockLo (padded witnessBlock) 0) (JsonScanSpec.blockHi (padded witnessBlock) 0)
        (kCarry witnessBlock 0),
      specSpace64 (JsonScanSpec.blockLo (padded witnessBlock) 0) (JsonScanSpec.blockHi (padded witnessBlock) 0)
        (kCarry witnessBlock 0),
      specBackslash64 (JsonScanSpec.blockLo (padded witnessBlock) 0) (JsonScanSpec.blockHi (padded witnessBlock) 0)
        (kCarry witnessBlock 0),
      specControl64 (JsonScanSpec.blockLo (padded witnessBlock) 0) (JsonScanSpec.blockHi (padded witnessBlock) 0)
        (kCarry witnessBlock 0)] : List (BitVec 64)).Nodup := by
  decide
-- Negative control (not committed): substituting the quote word for the in-string
-- word in the first `example` changes the `d &&& ~~~im` and scalar-start terms and
-- makes it fail; substituting `specQuote64` for `specInString64` in the second
-- makes the list repeat `1` and fail.

/-- **A positions stream read back as lanes.**  `readLanes32` groups the same range
four bytes at a time; when every value fits the lane's width the exact bytes decide
the exact list.  The grouping is `readLanes32_flatMap` at the lanes the values
encode to, so the induction over the bytes is the imported one. -/
private theorem readLanes32_positionsBytes {m : Mem} (a : Nat) :
    ∀ (ps : List Nat), (∀ p ∈ ps, p < 2 ^ 32) →
      readBytes m a (4 * ps.length) = some (positionsBytes 4 ps) →
      readLanes32 m a ps.length = some ps := by
  intro ps hbound hread
  have hlanes : (ps.map (fun p => BitVec.ofNat 32 p)).map (fun v => v.toNat) = ps := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id ps)
    intro p hp
    simp only [Function.comp_def, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (hbound p hp)
  have hbytes : (ps.map (fun p => BitVec.ofNat 32 p)).flatMap
      (fun v => natToBytes v.toNat 4) = positionsBytes 4 ps := by
    unfold positionsBytes
    rw [List.flatMap_def, List.map_map]
    congr 1
    refine List.map_congr_left ?_
    intro p hp
    simp only [Function.comp_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (hbound p hp)]
  have hr : readBytes m a (4 * (ps.map (fun p => BitVec.ofNat 32 p)).length) =
      some ((ps.map (fun p => BitVec.ofNat 32 p)).flatMap
        (fun v => natToBytes v.toNat 4)) := by
    rw [List.length_map, hbytes]
    exact hread
  have h := JsonEntrySteps.readLanes32_flatMap m a (ps.map (fun p => BitVec.ofNat 32 p)) hr
  rw [List.length_map] at h
  rw [h, hlanes]

/-- The terminator census: every `ret` in the body carries `void` and no value. -/
private def retsVoidBool (f : Function) : Bool :=
  f.blocks.all fun b =>
    match b.term with
    | .ret ty vp => decide (ty = Ty.void) && decide (vp = none)
    | _ => true

/-- A `ret`-only census in the form the run's inductions read. -/
private theorem retsVoid_of_bool {f : Function} (h : retsVoidBool f = true) :
    ∀ b ∈ f.blocks, ∀ ty vp, b.term = .ret ty vp → ty = .void ∧ vp = none := by
  intro b hb ty vp ht
  have hall := List.all_eq_true.mp h b hb
  rw [ht] at hall
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hall

/-- **A step that returns a value of a `void`-only census returns nothing.**  The
case split follows `step`'s own structure — the block lookup, the code's
denotation, then the terminator — so no reduction of the whole function runs. -/
private theorem step_ret_none {calls : Calls} {f : Function} {s : State}
    {v : Option Value} {s' : State}
    (hvoid : ∀ b ∈ f.blocks, ∀ ty vp, b.term = .ret ty vp → ty = .void ∧ vp = none)
    (h : LeanLLVM.step calls f s = .ret v s') : v = none := by
  unfold LeanLLVM.step at h
  cases hfind : f.findBlock s.pc with
  | none => simp only [hfind] at h; cases h
  | some b =>
      have hbmem : b ∈ f.blocks := findBlockList_mem hfind
      simp only [hfind] at h
      cases hcode : denoteCode calls b.instrs s with
      | none => simp only [hcode] at h; cases h
      | some s'' =>
          simp only [hcode] at h
          cases ht : b.term with
          | ret ty op =>
              rw [ht] at h
              obtain ⟨hty, hop⟩ := hvoid b hbmem ty op ht
              subst hty
              subst hop
              simp only [execTerm] at h
              cases h
              rfl
          | br d => rw [ht] at h; simp [execTerm] at h
          | condbr c t e =>
              rw [ht] at h
              simp only [execTerm] at h
              repeat' split at h
              all_goals (cases h)
          | switch ty v d cs =>
              rw [ht] at h
              simp only [execTerm] at h
              repeat' split at h
              all_goals (cases h)
          | unreachable => rw [ht] at h; simp [execTerm] at h

/-- **A body whose every `ret` carries `void` and no value returns nothing.**  The
fuel induction reads the step's returned value through `step_ret_none`, so the
terminator census is consulted once per taken step rather than once per fuel. -/
private theorem runFuel_ret_none_of_retsVoid {calls : Calls} {f : Function}
    (hvoid : ∀ b ∈ f.blocks, ∀ ty vp, b.term = .ret ty vp → ty = .void ∧ vp = none) :
    ∀ (fuel : Nat) (s : State) (v : Option Value) (m : Mem),
      runFuel calls fuel f s = some (.ret v m) → v = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro s v m h
      simp [runFuel] at h
  | succ n ih =>
      intro s v m h
      cases hstep : LeanLLVM.step calls f s with
      | ub => simp [runFuel, hstep] at h
      | ret v' s' =>
          simp only [runFuel, hstep, Option.some.injEq, Outcome.ret.injEq] at h
          rw [← h.1]
          exact step_ret_none hvoid hstep
      | jump s' =>
          simp only [runFuel, hstep] at h
          exact ih s' v m h

/-- **The escape unit's post at a block, with the positions' values.**  The record's
run is the pinned body at its own budget, and its post names the positions as
`blockPositions`.  The post's witnesses `(lo, hi, st)` are identified from the three
mask words the caller passes and the carry pair it holds, so every clause reads at
the caller's own `(lo, hi, st)`. -/
private theorem escapeUnit_at_block {arena win : Nat}
    {xp xn carry next xn0 : Nat}
    {blk0 bs ctl im : BitVec 64} {lo hi : Block32} {st : ClassState}
    {prevb prevs : Bool} {mem : Mem}
    (hblock : readBytes mem (win + blockAddr blk0) 64 = some (block64 lo hi))
    (hbs : bs = specBackslash64 lo hi st)
    (hctl : ctl = specControl64 lo hi st)
    (him : im = specInString64 lo hi st)
    (hpair : carryPair mem carry st prevb prevs)
    (hcount : readBytes mem xn 8 = some (wordBytes 8 xn0))
    (hxn0 : xn0 < 2 ^ 63)
    (hkeep : xn + 8 ≤ xp ∨ xp + 4 * blockMax xn0 ≤ xn)
    (hcarr : carry + 16 ≤ xn ∨ xn + 8 ≤ carry)
    (hcx : carry + 16 ≤ xp ∨ xp + 4 * blockMax xn0 ≤ carry)
    (hhas : HasBytes mem xp (4 * blockMax xn0))
    (hblkcap : blk0.toNat * 64 + 64 < 2 ^ 32) :
    ∃ ms : Mem,
      stageCalls arena win "leanllvm_json_escape_list"
        [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
          .ptr carry] mem next = some { ret := voidRet, mem := ms, next := next } ∧
      readBytes ms xn 8 =
        some (wordBytes 8 (xn0 + (escapePositionsFrom (block64 lo hi) st).length)) ∧
      readBytes ms (xp + 4 * xn0) (4 * (escapePositionsFrom (block64 lo hi) st).length) =
        some (positionsBytes 4 (blockPositions blk0 lo hi st)) ∧
      readBytes ms xp (4 * xn0) = readBytes mem xp (4 * xn0) ∧
      readBytes ms carry 16 =
        some (flagBytes (IsBackslashB (hi ⟨31, by decide⟩)) ++
          flagBytes (carry64 lo hi st).oddRun) ∧
      UnchangedOutside mem ms (escapeCallRegions xp xn carry
        (xn0 + (escapePositionsFrom (block64 lo hi) st).length)) := by
  -- the record's pre, at the call's own argument list
  have hpre : (Γ_escape_positions win escapePositionsBudget).pre
      [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
        .ptr carry] mem next :=
    ⟨xp, xn, carry, blk0, bs, ctl, im, lo, hi, st, prevb, prevs, xn0, rfl, hblock,
      hbs, hctl, him, hpair, hcount, hxn0, hkeep, hcarr, hcx, hhas, hblkcap⟩
  -- the unit's own run, at the record's budget
  obtain ⟨hcom, hpostAll⟩ := escape_positions_satisfies win
    [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
      .ptr carry] mem next hpre
  obtain ⟨v0, m0, hrun⟩ := hcom
  have hv0 : v0 = none :=
    runFuel_ret_none_of_retsVoid (calls := escapeListCalls Γ_xl_batch)
      (f := escapeListFunction)
      (retsVoid_of_bool (by decide))
      ((Γ_escape_positions win escapePositionsBudget).budget
        [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
          .ptr carry] mem)
      (EntryState escapeListFunction
        [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
          .ptr carry] mem next) v0 m0 hrun
  have hrun' : runFuel (escapeListCalls Γ_xl_batch)
      ((Γ_escape_positions win escapePositionsBudget).budget
        [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
          .ptr carry] mem)
      escapeListFunction (EntryState escapeListFunction
        [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
          .ptr carry] mem next) = some (.ret none m0) := by
    rw [hrun, hv0]
  have hpost := hpostAll (.ret none m0) (Or.inr ⟨_, hrun'⟩)
  obtain ⟨xp', xn', carry', blk0', bs', ctl', im', lo', hi', st', prevb', prevs', xn0',
    hargs, hblock', hbs', hctl', him', hpairIn, hcntIn, hxn0', hcntOut, hposOut,
    hpairOut, hhasOut, hframeOut⟩ := hpost
  simp only [List.cons.injEq, and_true, true_and, Value.ptr.injEq, Value.int.injEq] at hargs
  obtain ⟨hbsE, hctlE, himE, hblkE, hxpE, hxnE, hcarryE⟩ := hargs
  have hbsEq : bs = bs' := eq_of_heq hbsE
  have hctlEq : ctl = ctl' := eq_of_heq hctlE
  have himEq : im = im' := eq_of_heq himE
  have hblkEq : blk0 = blk0' := eq_of_heq hblkE
  have hxpEq : xp = xp' := hxpE
  have hxnEq : xn = xn' := hxnE
  have hcarryEq : carry = carry' := hcarryE
  -- the block's two halves are the caller's
  have hblock'' : readBytes mem (win + blockAddr blk0') 64 = some (block64 lo hi) := by
    rw [← hblkEq]
    exact hblock
  have hbEq : block64 lo hi = block64 lo' hi' :=
    Option.some.inj (hblock''.symm.trans hblock')
  obtain ⟨hlo, hhi⟩ := stagingBlock64_inj hbEq
  have hloE : lo' = lo := hlo.symm
  have hhiE : hi' = hi := hhi.symm
  -- the three mask words are the caller's, read at its own state
  have hbs'' : bs' = specBackslash64 lo hi st' := by
    rw [hbs']
    simp only [hloE, hhiE]
  have hbsS : specBackslash64 lo hi st' = specBackslash64 lo hi st :=
    hbs''.symm.trans (hbsEq.symm.trans hbs)
  have hctl'' : ctl' = specControl64 lo hi st' := by
    rw [hctl']
    simp only [hloE, hhiE]
  have hctlS : specControl64 lo hi st' = specControl64 lo hi st :=
    hctl''.symm.trans (hctlEq.symm.trans hctl)
  have him'' : im' = specInString64 lo hi st' := by
    rw [him']
    simp only [hloE, hhiE]
  have himS : specInString64 lo hi st' = specInString64 lo hi st :=
    him''.symm.trans (himEq.symm.trans him)
  -- the pair's flags and the parity a block's position list reads
  have hpairIn1 : readBytes mem carry 16 =
      some (flagBytes prevb' ++ flagBytes prevs') := by
    rw [hcarryEq]
    exact hpairIn.1
  have hflagBytes : flagBytes prevb' ++ flagBytes prevs' =
      flagBytes prevb ++ flagBytes prevs :=
    Option.some.inj (hpairIn1.symm.trans hpair.1)
  obtain ⟨hprevb, hprevs⟩ := flagPair_inj hflagBytes
  have hodd : st'.oddRun = st.oddRun := by
    rw [hpairIn.2, hpair.2, hprevb, hprevs]
  -- the position list is the caller's block's, at the same state values
  have hposEq : escapePositionsFrom (block64 lo hi) st' =
      escapePositionsFrom (block64 lo hi) st := by
    have h1 : escapePositionsFrom (block64 lo hi) st' =
        BitLanes.setLanes (specPositionWord (specBackslash64 lo hi st')
          (specControl64 lo hi st') (specInString64 lo hi st') st'.oddRun) :=
      (setLanes_specPositionWord (lo := lo) (hi := hi) (st := st')).symm
    rw [h1, hbsS, hctlS, himS, hodd]
    exact setLanes_specPositionWord
  have hcarryOdd : (carry64 lo hi st').oddRun = (carry64 lo hi st).oddRun := by
    simp only [carry64_oddRun_eq, hodd]
  -- the count's representative is the caller's
  have hcntIn' : readBytes mem xn 8 = some (wordBytes 8 xn0') := by
    rw [hxnEq]
    exact hcntIn
  have hword : wordBytes 8 xn0' = wordBytes 8 xn0 :=
    Option.some.inj (hcntIn'.symm.trans hcount)
  have hxn0Eq : xn0' = xn0 := wordBytes_eq_of_lt hxn0' (by omega) hword
  -- the post's clauses at the caller's own numbers
  have hcnt : readBytes m0 xn 8 =
      some (wordBytes 8 (xn0 + (escapePositionsFrom (block64 lo hi) st).length)) := by
    simpa only [← hxnEq, hxn0Eq, hloE, hhiE, hposEq] using hcntOut
  have hbp' : blockPositions blk0' lo' hi' st' = blockPositions blk0 lo hi st := by
    simp only [blockPositions, hloE, hhiE, hposEq, ← hblkEq]
  have hposRead : readBytes m0 (xp + 4 * xn0)
      (4 * (escapePositionsFrom (block64 lo hi) st).length) =
      some (positionsBytes 4 (blockPositions blk0 lo hi st)) := by
    have h := hposOut
    rw [hbp'] at h
    simp only [← hxpEq, hxn0Eq, hloE, hhiE, hposEq] at h
    exact h
  have hframeT : UnchangedOutside mem m0
      (touchedRegions xp xn carry xn0 (escapePositionsFrom (block64 lo hi) st).length) := by
    have h := hframeOut
    simp only [← hxpEq, ← hxnEq, ← hcarryEq, hxn0Eq, hloE, hhiE, hposEq] at h
    exact h
  have hprefix : readBytes m0 xp (4 * xn0) = readBytes mem xp (4 * xn0) :=
    readBytes_prefix_of_touched hframeT hkeep hcx
  have hframe : UnchangedOutside mem m0 (escapeCallRegions xp xn carry
      (xn0 + (escapePositionsFrom (block64 lo hi) st).length)) :=
    touchedRegions_to_callRegions hframeT
  have hcarryR : readBytes m0 carry 16 =
      some (flagBytes (IsBackslashB (hi ⟨31, by decide⟩)) ++
        flagBytes (carry64 lo hi st).oddRun) := by
    have h := hpairOut.1
    simp only [← hcarryEq, hloE, hhiE, hcarryOdd] at h
    exact h
  -- the selection answers the void placeholder at the caller's own cursor
  have hcallStage : stageCalls arena win "leanllvm_json_escape_list"
      [.int 64 bs, .int 64 ctl, .int 64 im, .int 64 blk0, .ptr xp, .ptr xn,
        .ptr carry] mem next = some { ret := voidRet, mem := m0, next := next } := by
    have h1 : stageCalls arena win "leanllvm_json_escape_list"
        = escapeListUnitCalls win "leanllvm_json_escape_list" := by
      change stageCalls arena win escapeListSymbol = escapeListUnitCalls win escapeListSymbol
      rw [stageCalls_escape arena win]
      rfl
    rw [h1]
    unfold escapeListUnitCalls envForUnit
    have hsym : ("leanllvm_json_escape_list" : String) = escapeListFunction.name := rfl
    rw [ite_eq_left hsym, hrun']
    rfl
  exact ⟨m0, hcallStage, hcnt, hposRead, hprefix, hcarryR, hframe⟩

/-- The block's escape emission: the exact block positions, the count and the
outgoing carry pair. -/
theorem escape_at_block (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (i nxp : Nat) (mem : Mem) (ent xcount xcarry next : Nat)
    (hi : i < blocksOf bs.length)
    (hwin : readBytes mem ar.win (64 * blocksOf bs.length) = some (padded bs))
    (hpair : carryPair mem xcarry (kCarry bs i) (lastBackslash bs i) (kCarry bs i).oddRun)
    (hcount : readBytes mem xcount 8 = some (wordBytes 8 nxp))
    (hnxp : nxp < 2 ^ 63)
    (hnxpMax : nxp ≤ 64 * blocksOf bs.length)
    (hcap : HasBytes mem ar.xp (4 * ar.xpWords))
    (hblk32 : 64 * i + 64 < 2 ^ 32)
    (hsep : RegionsApart ar.xp (4 * ar.xpWords) xcount 8 ∧
            RegionsApart ar.xp (4 * ar.xpWords) xcarry 16 ∧
            RegionsApart xcount 8 xcarry 16 ∧
            RegionsApart ent 8 ar.xp (4 * ar.xpWords) ∧
            RegionsApart ent 8 xcount 8 ∧
            RegionsApart ent 8 xcarry 16)
    (hn : bs.length ≤ 2 ^ 30 - 1) :
    ∃ (ps : List Nat) (mem' : Mem),
      ps = kEscapeBlockAt bs i ∧
      stageCalls base ar.win "leanllvm_json_escape_list"
          [.int 64 (specBackslash64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i)
                     (kCarry bs i)),
           .int 64 (specControl64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i)
                     (kCarry bs i)),
           .int 64 (specInString64 (JsonScanSpec.blockLo (padded bs) i) (JsonScanSpec.blockHi (padded bs) i)
                     (kCarry bs i)),
           .int 64 (BitVec.ofNat 64 i),
           .ptr ar.xp, .ptr xcount, .ptr xcarry] mem next = some
        { ret := voidRet, mem := mem', next := next } ∧
      readBytes mem' xcount 8 = some (wordBytes 8 (nxp + ps.length)) ∧
      readLanes32 mem' (ar.xp + 4 * nxp) ps.length = some ps ∧
      readBytes mem' ar.xp (4 * nxp) = readBytes mem ar.xp (4 * nxp) ∧
      readBytes mem' xcarry 16 = some
        (flagBytes (lastBackslash bs (i + 1)) ++ flagBytes (kCarry bs (i + 1)).oddRun) ∧
      UnchangedOutside mem mem' (escapeCallWriteRegions ent 1 ar.xp xcount xcarry
        (nxp + ps.length))
  := by
  have hblk0val : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hblockAddr : blockAddr (BitVec.ofNat 64 i) = 64 * i := by
    rw [blockAddr, hblk0val, Nat.mul_comm]
  have hblk : readBytes mem (ar.win + blockAddr (BitVec.ofNat 64 i)) 64 =
      some (block64 (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i)) := by
    rw [hblockAddr]
    exact readBytes_block64 bs hi hwin
  have hxw : ar.xpWords = 64 * blocksOf bs.length + 72 := by
    simp [StageArena.xpWords, xpWordsOf]
  have hbm : blockMax nxp ≤ ar.xpWords := by
    unfold blockMax batchReserve
    rw [hxw]
    omega
  have hkeep : xcount + 8 ≤ ar.xp ∨ ar.xp + 4 * blockMax nxp ≤ xcount := by
    rcases hsep.1 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl h
  have hcarr : xcarry + 16 ≤ xcount ∨ xcount + 8 ≤ xcarry := by
    rcases hsep.2.2.1 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hcx : xcarry + 16 ≤ ar.xp ∨ ar.xp + 4 * blockMax nxp ≤ xcarry := by
    rcases hsep.2.1 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl h
  have hhas : HasBytes mem ar.xp (4 * blockMax nxp) := by
    obtain ⟨vs, hvs⟩ := hcap
    have hK : 4 * blockMax nxp + (4 * ar.xpWords - 4 * blockMax nxp) =
        4 * ar.xpWords := by rw [hxw]; omega
    have hsplit := readBytes_split mem ar.xp (4 * blockMax nxp)
      (4 * ar.xpWords - 4 * blockMax nxp) (by rw [hK]; exact hvs)
    exact ⟨vs.take (4 * blockMax nxp), hsplit.1⟩
  have hblkcap : (BitVec.ofNat 64 i).toNat * 64 + 64 < 2 ^ 32 := by
    rw [hblk0val]; omega
  obtain ⟨ms, hcall, hcnt, hposRead, hprefix, hcarryR, hframe⟩ :=
    escapeUnit_at_block (arena := base) (win := ar.win) (xp := ar.xp) (xn := xcount)
      (carry := xcarry) (next := next) (xn0 := nxp) (blk0 := BitVec.ofNat 64 i)
      (bs := specBackslash64 (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
      (ctl := specControl64 (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
      (im := specInString64 (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i))
      (lo := JsonScanSpec.blockLo (padded bs) i)
      (hi := JsonScanSpec.blockHi (padded bs) i)
      (st := kCarry bs i) (prevb := lastBackslash bs i)
      (prevs := (kCarry bs i).oddRun) (mem := mem)
      hblk rfl rfl rfl hpair hcount hnxp hkeep hcarr hcx hhas hblkcap
  refine ⟨kEscapeBlockAt bs i, ms, rfl, hcall, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [kEscapeBlockAt, kEscapeBlock, kBlock, block64, List.length_map] using hcnt
  · have hbp : blockPositions (BitVec.ofNat 64 i) (JsonScanSpec.blockLo (padded bs) i)
        (JsonScanSpec.blockHi (padded bs) i) (kCarry bs i) = kEscapeBlockAt bs i := by
      simp only [blockPositions, kEscapeBlockAt, kEscapeBlock, kBlock, block64, hblockAddr]
    have hread : readBytes ms (ar.xp + 4 * nxp) (4 * (kEscapeBlockAt bs i).length) =
        some (positionsBytes 4 (kEscapeBlockAt bs i)) := by
      rw [← hbp]
      simpa only [blockPositions, List.length_map] using hposRead
    have hbound : ∀ p ∈ kEscapeBlockAt bs i, p < 2 ^ 32 := by
      intro p hp
      rw [kEscapeBlockAt, List.mem_map] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hk64 : k < 64 :=
        escapePositionsFrom_lt_block (by simpa only [kEscapeBlock, kBlock, block64] using hk)
      omega
    exact readLanes32_positionsBytes (m := ms) (ar.xp + 4 * nxp)
      (kEscapeBlockAt bs i) hbound hread
  · exact hprefix
  · rw [hcarryR, lastBackslash_succ, kCarry_succ_carry64 bs hi]
  · have hframe' : UnchangedOutside mem ms (escapeCallRegions ar.xp xcount xcarry
        (nxp + (kEscapeBlockAt bs i).length)) := by
      simpa only [kEscapeBlockAt, kEscapeBlock, kBlock, block64, List.length_map] using hframe
    exact escapeReach_writeRegions_of_frame (ent := ent) (blocks := 1)
      (xp := ar.xp) (xn := xcount) (carry := xcarry) hframe'

/-- One iteration of the block loop. -/
def stageLoop_stepStatement : Prop :=
  ∀ (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
    (mem : Mem) (env : Env) (next : Nat)
    (hinv : StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env)
    (hi : i + 1 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks) ,
    ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
        { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
      StageLoopInv bs ar carry xcarry entw xcount masks (i + 1) k' nxp' quote' prevS' mem' env' ∧
      p.length = 1 ∧
      k' = k + (kEntryBlock bs i).length ∧
      nxp' = nxp + (kEscapeBlock bs i).length ∧
      quote' = quote ||| quoteWord bs i ∧
      prevS' = (kScalarWord bs i).getLsbD 63

/-- The loop's exit: the complete staged arrays and the quote accumulator. -/
def stageLoop_exitStatement : Prop :=
  ∀ (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (i k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
    (mem : Mem) (env : Env) (next : Nat)
    (hinv : StageLoopInv bs ar carry xcarry entw xcount masks i k nxp quote prevS mem env)
    (hi : i = blocksOf bs.length - 1)
    (hpos : 0 < blocksOf bs.length)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks) ,
    ∃ (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := next, pc := "80", pre := some "80" }
        { env := env', mem := mem', next := next, pc := "120", pre := some "80" }),
      p.length = 1 ∧
      readLanes32 mem' ar.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
      readLanes32 mem' ar.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
      readBytes mem' xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
      lookupName env' "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))

/-- The first backedge iteration (at least two blocks): the gate's head is
`pre = some "73"` with none of the four sources, so the phis take the literals
and the step lands the invariant at `i = 1` on the backedge head. -/
def stageLoop_entryStatement : Prop :=
  ∀ (bs : List UInt8) {base : Nat} (ar : StageArena bs base)
    (carry xcarry entw xcount masks : Nat) (mem : Mem) (env : Env) (next : Nat)
    (hpos : 1 < blocksOf bs.length)
    (hhead : StageLoopHead bs ar carry xcarry entw xcount masks 0 0 0 0 false mem env)
    (hn : bs.length ≤ 2 ^ 30 - 1)
    (hsep : StageLoopSeparated bs ar carry xcarry entw xcount masks) ,
    ∃ (k' nxp' : Nat) (quote' : BitVec 64) (prevS' : Bool) (mem' : Mem) (env' : Env)
      (p : Path (stageCalls base ar.win) tapeStagingFunction (fun _ => True)
        { env := env, mem := mem, next := next, pc := "80", pre := some "73" }
        { env := env', mem := mem', next := next, pc := "80", pre := some "80" }),
      StageLoopInv bs ar carry xcarry entw xcount masks 1 k' nxp' quote' prevS' mem' env' ∧
      p.length = 1 ∧
      k' = (kEntryBlock bs 0).length ∧
      nxp' = (kEscapeBlock bs 0).length ∧
      quote' = quoteWord bs 0 ∧
      prevS' = (kScalarWord bs 0).getLsbD 63

/-- The loop's whole run: the gate and the block loop reach the staged state. -/
def stageLoop_runStatement : Prop :=
  ∀ (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) ,
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      StageStaged bs fr st.mem ∧
      lookupName st.env "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length)))

/-- The empty document: the gate's `n = 0` exit leaves the empty streams. -/
def stageLoop_emptyStatement : Prop :=
  ∀ (l : Limits) (bs : List UInt8) {base : Nat}
    (ar : StageArena bs base) (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hzero : bs.length = 0)
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) ,
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + 2 ∧
      st.pc = "117" ∧
      StageStaged bs fr st.mem ∧
      readBytes st.mem fr.xcount 8 = some (wordBytes 8 0)

/-- The walk's staged inputs: the arrays the loop left and the argument list. -/
def staging_walk_supplyStatement : Prop :=
  ∀ (l : Limits) (bs : List UInt8) {base : Nat}
    (fr : StageFrame l bs) (mem : Mem)
    (hpre : StagePre fr mem) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hpos : 0 < bs.length) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hstage : ∃ s : Staged, stage l bs = .ok s)
    (hbase0 : 0 < fr.base)
    (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) ,
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      WalkStaged fr st.mem ∧
      lookupName st.env "%0"   = some (.ptr fr.data) ∧
      lookupName st.env "%70"  = some (.ptr fr.arena.win) ∧
      lookupName st.env "%1"   = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName st.env "%60"  = some (.ptr fr.arena.ep) ∧
      lookupName st.env "%111" = some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length)) ∧
      lookupName st.env "%64"  = some (.ptr fr.arena.xp) ∧
      readBytes st.mem fr.xcount 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
      lookupName st.env "%67"  = some (.ptr fr.arena.scratch) ∧
      lookupName st.env "%47"  = some (.int 64 (BitVec.ofNat 64 (bs.length + 64))) ∧
      lookupName st.env "%11"  = some (.ptr (fr.alloc + 80)) ∧
      lookupName st.env "%17"  = some (.ptr (fr.alloc + 216)) ∧
      lookupName st.env "%12"  = some (.ptr (fr.alloc + 104))

inductive StageExit (l : Limits) (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem) :
    Value → Mem → Prop where
  | refusedShort (r : PRefusal) (M' : Mem)
      (hstage : stage l bs = .error r)
      (hstatus : r.status = 1 ∨ r.status = 2)
      (hheader : readBytes M' fr.out 48 = some
        (headerBytes r.status r.reason r.found r.lit r.offset r.count))
      (hframe : UnchangedOutside mem M' [(fr.out, 48)]) :
      StageExit l bs fr mem (.int 64 (BitVec.ofNat 64 r.status)) M'
  | noMemory (M' : Mem)
      (hheader : readBytes M' fr.out 48 = some (headerBytes 5 0 0 0 0 0))
      (hframe : UnchangedOutside mem M' [(fr.out, 48)]) :
      StageExit l bs fr mem (.int 64 (BitVec.ofNat 64 5)) M'
  | staged (M' : Mem)
      (hstage : ∃ s : Staged, stage l bs = .ok s)
      (hutf8 : kUtf8Verdict bs = true)
      (hstaged : WalkStaged fr M')
      (hframe : UnchangedOutside mem M'
        [(fr.out, 48), (fr.masks, 48), (fr.arena.ep, 4 * fr.arena.epWords),
         (fr.arena.xp, 4 * fr.arena.xpWords),
         (fr.arena.window, 3 + bs.length + 128),
         (fr.carry, 24), (fr.xcarry, 16), (fr.entw, 8), (fr.xcount, 8)]) :
      StageExit l bs fr mem (.int 64 (BitVec.ofNat 64 0)) M'

/-- **The staging slice refines the staging model's gate and block loop.**  From
the frame's pre, for a document whose UTF-8 verdict holds, the emitted slice
returns the model's refusal word or the `malloc` failure, or the loop leaves the
staged entry and escape arrays and the walk's argument list.  The UTF-8 premise
is the slice's boundary: the emitted UTF-8 call is outside the fixture, so the
slice does not itself refuse a document that fails it.

This is a target `Prop`, not a theorem: nothing in the module inhabits it, and no axiom pin is
taken on it. -/
def tapeStaging_refines : Prop :=
  ∀ (l : Limits) (bs : List UInt8) (fr : StageFrame l bs) (mem : Mem),
    StagePre fr mem →
    kUtf8Verdict bs = true →
    0 < fr.base →
    fr.alloc + 296 < 2 ^ 64 →
    fr.base + arenaBytes bs < 2 ^ 64 →
    l.maxInput < 2 ^ 64 →
    bs.length < 2 ^ 64 →
    ∃ (v : Value) (M' : Mem),
      runFuel (stageCalls fr.base fr.arena.win) (stageGateBudget + blocksOf bs.length + 3)
        tapeStagingFunction (EntryState tapeStagingFunction fr.args mem fr.alloc) =
        some (.ret (some v) M') ∧
      StageExit l bs fr mem v M'

/-! ### Axiom pins -/

#print axioms stageCalls_masks          -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageCalls_entry_b8       -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stageCalls_escape         -- expected: [propext, Classical.choice, Quot.sound]
#print axioms runFuel_ret_none_of_void  -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stagingNatToBytes8_inj           -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stagingFlagBytes_inj             -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stagingCarrySlot_flags           -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stagingCarrySlot_inside          -- expected: [propext, Classical.choice, Quot.sound]
#print axioms stagingBlock64_inj               -- expected: [propext, Classical.choice, Quot.sound]
#print axioms kCarry_succ_carry64       -- expected: [propext, Classical.choice, Quot.sound]
#print axioms lastBackslash_succ        -- expected: [propext, Classical.choice, Quot.sound]
#print axioms readBytes_block64         -- expected: [propext, Classical.choice, Quot.sound]
#print axioms denoteCode_callVoid       -- expected: [propext, Classical.choice, Quot.sound]
#print axioms denoteCode_call           -- expected: [propext, Classical.choice, Quot.sound]
#print axioms masks_at_block            -- expected: [propext, Classical.choice, Quot.sound]
#print axioms entryWord_at_block        -- expected: [propext, Classical.choice, Quot.sound]
#print axioms escape_at_block           -- expected: [propext, Classical.choice, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
