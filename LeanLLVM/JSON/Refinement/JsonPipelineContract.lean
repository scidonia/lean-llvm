/-
The assembled pipeline's unit-level record.

`kernel/json/pipeline.c` is the caller the five stage-1 units were hoisted for:
its ABI is `kernel/json/pipeline.h`'s twenty arguments, its body is the pinned
AST `JsonPipelineIR.pipelineBody`, and its call census is
`JsonPipelineIR.censusSymbols` — the mask unit, both entry emitters, UTF-8, the
escape list and the stage-2 slot, six symbols at the pipeline's own ABI (the
escape expander is reached one level down inside stage 2, so it is not a
pipeline call site).

**This module states the record the body satisfies, `Γ_pipeline_units`, and not
the specification record.** The specification record is a separate object with
its own module and its own post: `Σ_pipeline` is the reference parser's
predicate at `LeanLLVM.JSON.Limits.default`, stated in `JsonPipelineSpec` (D1),
and the composition from this record's post to that one is `Satisfies.mono`
applied to the finalisation lemma — D2. Keeping the two apart is deliberate: the
body's record is an object with a definition, a budget and a post about the
buffers the run leaves, while a record whose post were `Σ_pipeline` would make
the pipeline's proof depend on a predicate nothing in this module constrains.
A reader who meets `Γ_pipeline` elsewhere should read it as the specification
record and `Γ_pipeline_units` as this one.

The clauses below are not new promises: each is the caller-side staging clause
of one of the six unit records, read at the arguments this body passes, with the
census fixing which records are consumed and where. Their sources are named at
each clause. Two clauses are the pipeline's own and have no unit counterpart:
the padded input window the last partial block needs, and the entry-table region
`pipeline.h` does not carry but the initialiser fills and the pos8 emitter reads.
-/
import LeanLLVM.JSON.Refinement.JsonPipelineIR
import LeanLLVM.JSON.Refinement.JsonEscapeSteps
import LeanLLVM.JSON.Refinement.JsonStage2Scratch
import LeanLLVM.JSON.Parse

namespace LeanLLVM.Refinement

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonS1MasksIR
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonEntrySteps

/-! ### The budget and the block count -/

/-- The document's block count.  The mask unit runs on one 64-byte block per
iteration, and the last block is padded to 64 bytes, so the count is the
document length rounded up, exactly as `%n`'s loop bound forms it. -/
def pipelineBlocks (n : Nat) : Nat := (n + 63) / 64

/-- One iteration's control-step allowance.  `runFuel` counts one step per basic
block (`step` executes a block's instructions and terminator together), and the
emission's loop body is a single block that branches to itself — so an iteration
is one step, and the four here cover the arm-selection entry blocks the pinned
body visits once per document plus slack.  This is a bound and not a count:
`runFuel_mono_le` lifts the loop's actual count to it. -/
def pipelineBlockAllowance : Nat := 4

/-- The tail's control-step allowance: the entry and arm-selection blocks, the
once-only UTF-8 call, the exit tests and the final stage-2 call with its stores,
all among the pinned body's twelve blocks; sixteen covers them with slack. -/
def pipelineFinalisationAllowance : Nat := 16

/-- The pipeline's own fuel, an arguments-only counted bound
`pipelineBlockAllowance * blocks + pipelineFinalisationAllowance`, derived from
the document length the ABI already carries.  It is arguments-only because the
pipeline's per-block cost is a uniform allowance; the B8 slot's budget folds
over memory-read word values instead, which is why that record's budget uses the
memory argument and this one ignores it. -/
def pipelineBudget (args : List Value) (_mem : Mem) : Nat :=
  match args with
  | [_, .int 64 n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      pipelineBlockAllowance * pipelineBlocks n.toNat + pipelineFinalisationAllowance
  | _ => 0

/-! ### The read set -/

/-- The extents the run reads, as the union of the units' own read clauses at
the arguments this body passes, plus the regions the pipeline's staging owns
(the padded window and the table; the document's read-past tail is the staging's
own clause beside this list):

* the document at `b`, padded to its block count — the mask unit reads each
  64-byte block (`Γ_masks.pre`), the UTF-8 stage its window (`Γ_utf8.pre`), and
  stage 2 the document itself.  The listed extent is the UTF-8 window's, because
  it is the widest of the two windows: `utf8Window bs n nb = [0, 0, 0] ++ bs ++
  padding` is read at `b - 3` for `3 + 64 * nb` bytes, so the three bytes below
  the document are part of the region and the mask unit's blocks are inside it.
  The decoder's read-past tail is not summed into this entry: the list is the
  units' read clauses at the padded window, and the tail is a presence promise
  no unit clause names, so it is the staging's own `HasBytes` clause beside this
  list at the extent `Γ_stage2.pre` asks of the call site;
* the pos8 table at `tab`, all 8 KiB — `Γ_entry_pos8.pre` reads
  `readBytes mem tab 8192 = some pos8Table`;
* the mask unit's carry slot `sc` (24 bytes, `Γ_masks.pre`) and its mask slot
  `mk` (48 bytes, read back by the pipeline's own loads at
  `json-pipeline.candidate.ll:77`);
* the entry word `entw` (8 bytes, read by the entry emitter at `:100/:135/:176`);
* the entry stream's prefix and its cursor `nk` (the fixture loads `nk` at
  `:54`), the escape list's prefix and its count slot `nxp` (loaded at `:233`),
  and the escape list's carry slot `xcarry` (16 bytes, `Γ_escape_positions.pre`);
* the cursor slots and the refusal slot `ndst`, `nev`, `err` — the stage-2 slot
  reads and writes its cursors, and `pipeline.h` names `*err` as the refusal
  output.

The entry table appears once, under the two names the sources use for the same
region: `tab`'s 8 KiB in `Γ_entry_pos8` (the capture appended the static table
as a parameter, §15.41) and the 1024-`u64` `xl_pos8` the caller initialises in
§15.51.  They are the same 8192 bytes holding `pos8Table`, so the region is
listed once with its extent.  `HasBytes` is the promise a caller can make about
a region in this memory model; an extent the proof needs and this list omits
would be an unreadable read, which is the F2-class defect §15.15 records. -/
def pipelineReads (base tab nk0 nxp0 : Nat) (args : List Value) : List (Nat × Nat) :=
  match args with
  | [.ptr _, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 _,
     .ptr nk, .ptr xp, .int 64 _, .ptr nxp, .ptr xcarry, .ptr _, .int 64 _,
     .ptr ndst, .ptr _, .int 64 _, .ptr nev, .ptr err, .int 64 _] =>
      [(base - 3, 3 + 64 * pipelineBlocks n.toNat), (tab, 8192), (sc, 24), (mk, 48),
       (entw, 8), (ep, 4 * (nk0 + 64 * pipelineBlocks n.toNat + 9)), (nk, 8),
       (xp, 4 * (nxp0 + 64 * pipelineBlocks n.toNat + 8)), (nxp, 8),
       (xcarry, 16), (ndst, 8), (nev, 8), (err, 8)]
  | _ => []

/-! ### The staged objects and their separation -/

/-- The objects the caller stages, each at the extent the record claims about
it.  The entry stream's and escape list's extents are the windows the units
write, not their full capacities: a caller is not asked to keep bytes apart that
no clause reaches.  The arena's entry is its **capacity** `dstcap`, the same
extent its presence clause promises: stage 2's call reads the whole arena, the
loop's own write list (`pipelineLoopWrites`) must be shown to miss the bytes the
tail hands the run, and a separation at the expander's reached extent would leave
the bytes between that extent and the capacity unstaged and unwritable by
nothing.  The document's entry is the UTF-8 window's extent, and the pair beside
it is the read-past tail the staging's `HasBytes` clause claims: the decoder
reads those thirty-two bytes, so no writable object may be staged there, which is
what the separate pair states rather than widening the window's.

The two count slots are entries of their own, at `(nk, 8)` and `(nxp, 8)` — the
words the loop writes back and the tail reads in.  Being entries, their separation
from every other staged object is `DisjointRegions`'s, which is the half a record
at this ABI can state.  The half it cannot is the pair against stage two's seven
appended objects, whose addresses are not arguments here; that is the adapter's
list (`JsonStage2Contract.stage2StagedRegions`). -/
def pipelineRegions (base tab nk0 nxp0 : Nat) (args : List Value) : List (Nat × Nat) :=
  match args with
  | [.ptr _, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 _,
     .ptr nk, .ptr xp, .int 64 _, .ptr nxp, .ptr xcarry, .ptr dst, .int 64 dstcap,
     .ptr ndst, .ptr ev, .int 64 evcap, .ptr nev, .ptr err, .int 64 _] =>
      [(base - 3, 3 + 64 * pipelineBlocks n.toNat), (base + 64 * pipelineBlocks n.toNat, 32),
       (tab, 8192), (sc, 24), (mk, 48),
       (entw, 8), (ep, 4 * (nk0 + 64 * pipelineBlocks n.toNat + 9)), (nk, 8),
       (xp, 4 * (nxp0 + 64 * pipelineBlocks n.toNat + 8)), (nxp, 8),
       (xcarry, 16), (dst, dstcap.toNat), (ndst, 8),
       (ev, evcap.toNat), (nev, 8), (err, 8)]
  | _ => []

/-- Every listed object is a separate region: no byte of one is a byte of
another.  This is the composition of the pairwise exclusions the unit records
demand at this body's arguments — `Γ_masks.pre`'s three disjunctions over the
input block, the carry and the mask slot; the entry emitters' entry-word and
table exclusions against the entry stream; `Γ_escape_positions.pre`'s count
against the stream and the carry — together with `pipeline.h`'s statement that
the four scratch objects are real caller-sized memory objects.  The stage-2
slot's own exclusions and the document's read-past tail are the pipeline's: the
tail's pair above is separated from every writable object, and the remaining
stage-2 extents (`stage2Regions`) are separated once they are seen to be these
objects' sub-extents. -/
def DisjointRegions (rs : List (Nat × Nat)) : Prop :=
  rs.Pairwise fun r s => r.1 + r.2 ≤ s.1 ∨ s.1 + s.2 ≤ r.1

/-! ### The stage-2 walk's work space

The flattened stage-2 body takes eight appended objects (`stage2StagingArgs`): the
seven the walk writes and `%d.i`.  In the emitted code they are the body's stack
slots; the model has no stack allocation, so the caller stages them, exactly as
`JsonStage2Contract.stage2StagedPre` requires.  They live at fixed offsets above
the POS8 table, whose base `pipelineCalls` already carries, so the concrete
stage-2 selection can be built from `tab` and the callee's frame can be read at
the same addresses. -/

/-- The workspace's base: immediately above the 8 KiB entry table. -/
def stage2WorkBase (tab : Nat) : Nat := tab + 8192

/-- `%d.i`'s slot. -/
def stage2WorkD (tab : Nat) : Nat := stage2WorkBase tab

/-- The cursor record `%c.i`. -/
def stage2WorkC (tab : Nat) : Nat := stage2WorkBase tab + 8

/-- The type stack `%ctype.i`. -/
def stage2WorkCtype (tab : Nat) : Nat := stage2WorkBase tab + 1200

/-- The state stack `%cst.i`. -/
def stage2WorkCst (tab : Nat) : Nat := stage2WorkBase tab + 1720

/-- The token `%t352.i`. -/
def stage2WorkTok (tab : Nat) : Nat := stage2WorkBase tab + 2240

/-- The decoder state `%s`. -/
def stage2WorkS (tab : Nat) : Nat := stage2WorkBase tab + 2264

/-- The log `%z`. -/
def stage2WorkZ (tab : Nat) : Nat := stage2WorkBase tab + 2384

/-- The refusal record `%e`. -/
def stage2WorkE (tab : Nat) : Nat := stage2WorkBase tab + 2448

/-- The eight appended arguments, in `stage2StagingArgs`' order. -/
def stage2WorkArgs (tab : Nat) : List Value :=
  [.ptr (stage2WorkD tab), .ptr (stage2WorkC tab), .ptr (stage2WorkCtype tab),
   .ptr (stage2WorkCst tab), .ptr (stage2WorkTok tab), .ptr (stage2WorkS tab),
   .ptr (stage2WorkZ tab), .ptr (stage2WorkE tab)]

/-- The workspace's extents: `%d.i`'s eight bytes and the seven staged objects. -/
def stage2WorkExtents (tab : Nat) : List (Nat × Nat) :=
  [(stage2WorkD tab, 8), (stage2WorkC tab, stage2CursorExtent),
   (stage2WorkCtype tab, stage2StackExtent), (stage2WorkCst tab, stage2StackExtent),
   (stage2WorkTok tab, stage2TokenExtent), (stage2WorkS tab, stage2StateExtent),
   (stage2WorkZ tab, stage2LogExtent), (stage2WorkE tab, stage2ErrorExtent)]

/-- **The stage-2 work space, staged beside the caller's objects.**  The workspace
is present at its extents, separate from every object `pipelineRegions` names —
which includes the caller's `%nk` and `%nxp` — and ends at or below the cursor the
call is made at.  The first clause is the caller's promise (the eight objects are
the callee's frame, which the model cannot allocate) and the last is
`stage2StagedPre`'s watermark; the separation is what lets the stage-2 record's
frame be read, after the call, as silence over the caller's count slots.

The witness set is `pipelineRegions`' own, so the predicate is stated at the
argument list the caller passes and the staging it has already promised.  The
escape count's slot is read back as the witness the extent is drawn at, so a
consumer reads one number from the slot rather than guessing which of two
witnesses the list was separated at. -/
def pipelineStage2Workspace (tab base : Nat) (args : List Value) (mem : Mem)
    (next : Nat) : Prop :=
  ∃ (n : BitVec 64) (sc mk entw ep nk xp nxp xcarry dst ndst ev nev err nxp0 : Nat)
      (epcap xpcap dstcap evcap arm : BitVec 64),
    args = [.ptr base, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep,
      .int 64 epcap, .ptr nk, .ptr xp, .int 64 xpcap, .ptr nxp, .ptr xcarry,
      .ptr dst, .int 64 dstcap, .ptr ndst, .ptr ev, .int 64 evcap, .ptr nev,
      .ptr err, .int 64 arm] ∧
    (∀ r ∈ stage2WorkExtents tab, HasBytes mem r.1 r.2) ∧
    DisjointRegions (pipelineRegions base tab 0 nxp0 args ++ stage2WorkExtents tab) ∧
    (∀ r ∈ stage2WorkExtents tab, r.1 + r.2 ≤ next) ∧
    -- **The escape count's slot is the count the staging names.**  The extent
    -- above is `pipelineRegions`' `xp` entry drawn at `nxp0`, so a consumer that
    -- reads the staging's own `nxp0` off the slot must be able to identify the
    -- two numbers: one slot, one word.
    readBytes mem nxp 8 = some (wordBytes 8 nxp0) ∧
    nxp0 < 2 ^ 64

/-! ### The caller's objects and its allocator cursor

`pipelineStaging` is a predicate of the memory: it says which bytes the caller
staged and how they are separated, and every clause of it is a read or a
presence.  The two stage-2 calls the pipeline makes are judged at a *cursor*
(`MemContract.pre`'s third argument, the callee's `next`), and stage 2's own
`pre` bounds the objects it reads by that cursor.  Nothing in the staging can say
where the cursor is, and nothing in a memory can either: the model's `next` is a
number the caller passes, not an address the memory stores.

So the relation between the two is an input fact, named here once.  It is true of
every real caller — the caller allocated these objects before it called, so they
lie below the cursor it passes — and `exists_stagedBelow` shows every staging is
admissible at *some* cursor: the clause excludes only the pair of a staging and a
cursor below its objects.

This is the one place the pipeline's input domain is tightened relative to the
staging alone, and it is stated as its own predicate rather than folded into
`pipelineStaging` so that the tightening is visible at the record that applies it
(`Γ_pipeline_units.pre`) instead of changing the meaning of every staging the
other modules read. -/

/-- The escape count's slot, as the argument list names it: the entry
`pipelineRegions` reads `nxp0` from.  An unshaped list names address zero, which
`pipelineRegions`' own empty answer makes inert. -/
def pipelineNxpSlot (args : List Value) : Nat :=
  match args with
  | [_, _, _, _, _, _, _, _, _, _, .ptr nxp, _, _, _, _, _, _, _, _, _] => nxp
  | _ => 0

/-- **The caller's staged objects lie below the cursor it enters at.**  For every
value below the word's width that the escape count slot reads as, every region the
staging names ends at or below `next`.

The quantifier is over the values the slot *can* denote rather than over one
number: an eight-byte word fixes its value only below `2 ^ 64`
(`wordBytes_residue`), and above it the same word denotes every congruent number.
A reader with the staging's own `nxp0` in hand instantiates the clause at it — the
staging's `cursorRoom` clause puts it below `2 ^ 63` — and reads the bound at the
regions `pipelineRegions` lists. -/
def pipelineStagedBelow (tab base : Nat) (args : List Value) (mem : Mem)
    (next : Nat) : Prop :=
  ∀ nxp0 : Nat, nxp0 < 2 ^ 64 →
    readBytes mem (pipelineNxpSlot args) 8 = some (wordBytes 8 nxp0) →
    ∀ r ∈ pipelineRegions base tab 0 nxp0 args, r.1 + r.2 ≤ next

/-! ### The cursors' room

The two per-block units that advance a cursor — POS8's entry emitter and the
escape list — each state their 64-bit domain as a clause of their own `pre`:
`k + 64 * ent.length + 9 < 2 ^ 63` and `xn0 < 2 ^ 63`.  Both are the same
arithmetic at the same document, so they are stated here once, as the room a
cursor needs to survive the whole document's growth.  A call site that carries
`cursorRoom count blocks reserve` reads either unit's clause off
`cursorRoom_bounds` and does not restate the other unit's sum.
-/

/-- A cursor that starts at `count`, advances by at most one block's sixty-four
lanes per block, and has `reserve` slots past the last true value stays inside
the 64-bit address domain. -/
def cursorRoom (count blocks reserve : Nat) : Prop :=
  count + 64 * blocks + reserve < 2 ^ 63

/-- **One room clause, both units' cursor preconditions.**  A call at block `i`
that covers `nblk` more blocks receives a count at most `count + 64 * i`; POS8's
`pre` asks `k + 64 * nblk + 9 < 2 ^ 63` of it, and the escape list's asks
`xn0 < 2 ^ 63` with no reserve.  Both follow from the same room clause, which is
why the staging states the room and not either record's sum. -/
theorem cursorRoom_bounds {count blocks reserve i nblk : Nat}
    (h : cursorRoom count blocks reserve) (hin : i + nblk ≤ blocks)
    (hres : 9 ≤ reserve) :
    count + 64 * i + 64 * nblk + 9 < 2 ^ 63 ∧ count + 64 * i < 2 ^ 63 := by
  have hroom : count + 64 * blocks + reserve < 2 ^ 63 := h
  have hroom' : count + (64 * blocks + reserve) < 2 ^ 63 := by
    simpa only [Nat.add_assoc] using hroom
  have hmul : 64 * (i + nblk) ≤ 64 * blocks := Nat.mul_le_mul_left 64 hin
  have hsum : 64 * i + 64 * nblk + 9 ≤ 64 * blocks + reserve := by
    calc
      64 * i + 64 * nblk + 9 = 64 * (i + nblk) + 9 := by rw [Nat.mul_add]
      _ ≤ 64 * blocks + 9 := Nat.add_le_add_right hmul 9
      _ ≤ 64 * blocks + reserve := Nat.add_le_add_left hres _
  have hpos8 : count + (64 * i + 64 * nblk + 9) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hsum count) hroom'
  have hi : i ≤ blocks := Nat.le_trans (Nat.le_add_right i nblk) hin
  have hmi : 64 * i ≤ 64 * blocks := Nat.mul_le_mul_left 64 hi
  have hesc : count + 64 * i < 2 ^ 63 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left hmi count) (Nat.le_add_right _ reserve))
      hroom
  exact ⟨by simpa only [Nat.add_assoc] using hpos8, hesc⟩

/-! ### The staging precondition -/

/-- The caller's staging promise, at the pipeline's twenty-argument ABI.  Each
clause names the unit record it is read from:

* the argument shape is `pipeline.h`'s ABI and `pipelineBody.params`;
* the document and its padded window are the mask record's 64-byte block read
  lifted over the whole run, and the bound is `Limits.default.maxInput`, the
  limit `Σ_pipeline` is stated at (`Parse.lean:34`);
* the document's read-past tail is the escape expander's `HasBytes mem (b + n)
  32` (`Γ_escape_expand.pre`, read one level below at stage 2's `b + n`), staged
  at the padded window's end because the block window alone leaves fewer than
  thirty-two bytes past a document whose length is a multiple of sixty-four; it
  is presence only — no clause reads those bytes — so it is stated as a
  `HasBytes` clause and not as a wider window, which the mask and UTF-8 calls
  read block for block;
* the three bytes below the document are the UTF-8 stage's window, which
  `Γ_utf8.pre` reads at `b - 3` as `[0, 0, 0] ++ bs ++ padding`; and the document
  is non-empty because that record's `pre` and post both require `0 < n`, while
  the entry test sends a zero-length document past the loop to the stage — so the
  empty document is outside this record's domain, not a case on which a verdict
  is promised;
* the entry table is `Γ_entry_pos8.pre`'s `pos8Table` clause, the same region
  §15.51 gives the caller to initialise.  Its address is the parameter `tab`,
  not a witness: `pipelineCalls tab base` appends the table to the POS8 call's
  arguments, so the staging must name the address the call environment reads —
  an existential here would promise a table at some address while the entry call
  reads another, and the entry record's `pre` would be unsatisfiable at every
  memory that staged the table somewhere else;
* the carry slots are the inputs the mask and escape-list records read for a
  document's first block (`pipeline.h`: both zero);
* the counts are the records' cursor slots, read in.  **The two words are staged
  objects, not just reads.**  `nk` and `nxp` are `pipelineRegions`' entries 7 and
  9, so `DisjointRegions` already separates them from the thirteen ABI objects the
  stage-2 call names — the arena, both streams, both cursors, the refusal slot and
  the document.  What the staging cannot state is the other half: stage 2 also
  writes seven appended objects at addresses this ABI does not carry, and a pair
  against those is not a term this record can form.  That half is stated at the
  adapter (`JsonStage2Contract.stage2StagedRegions`, whose list adds these two
  words to the fifteen), and the producer of the value is here: the slot's word is
  fixed below and the caller promises its separation at the same place.  A reader
  looking for "the count slots are separate from the walk's scratch" should read
  the adapter's list, and `stage2StagedPre_countSlots` for the projection;
* the entry-stream capacity is `Γ_entry_pos8.pre`'s `k + 64 * nblk + 9 ≤ outCap`
  at one block per iteration and at most sixty-four entries per block;
* the entry count is zero, and there is therefore no caller-staged prefix.  The
  entry stream the tail's stage-2 call reads is wholly the loop's — its emitters
  append from the count onwards — so the staging states the count slot as the
  empty stream's count (`readBytes mem nk 8 = some (wordBytes 8 0)`) rather than
  accepting a caller's lanes below it.  A prefix the caller supplied would have
  to be ordered and bounded against the appended part, and the staging is not a
  place those facts can be stated: an arbitrary prefix's order is a property of
  the caller's bytes, and the loop's appended positions are computed.  The
  counterexample is one stored count word: `ent0 = [5]` is ordered and inside a
  sixty-four-byte document, while the first appended position of a block whose
  byte 3 is structural is 3, so the stream `[5] ++ [3]` stage 2 would read is not
  increasing.  Requiring the zero count is what excludes that staging, and
  `wordBytes_zero_ne_five` is the arithmetic: a slot holding five does not read
  as the empty stream's count;
* the escape-list capacity is `Γ_escape_positions.pre`'s `HasBytes` clause at
  the last block's incoming count plus the batch reserve;
* the arena is the caller's `dst` at its ABI capacity `dstcap`, with the
  expander's reached extent `ndst0 + n + 64` inside it (C126).  The promise is
  the capacity and not the reached extent because stage 2's own record reads the
  capacity (`stage2.h:49-52`): the narrower clause admitted a caller whose arena
  ended at the reached extent while its `dstcap` argument named more, which
  stage 2's `pre` refuses, so the staging could not hand that call its
  precondition.  The reached extent stays as the lower bound that puts it inside
  the capacity; and the event stream is the caller's `ev` at its ABI capacity
  **and its write room**: presence alone is not what stage 2's append needs, so
  the clause is the header's written-buffer promise at the encoding's worst
  case, `nev0 + 13 * bs.length ≤ evcap` (`stage2.h:13-21`), and it lives here:
  the specification's pre reads it off this staging rather than repeating it;
* the 64-bit domains are the units' own, stated once: `cursorRoom` bounds both
  growing cursors over the whole document, so POS8's
  `k + 64 * ent.length + 9 < 2 ^ 63` and the escape list's `xn0 < 2 ^ 63` follow
  by `cursorRoom_bounds` rather than being restated here; the entry position base
  is a `uint32` that does not truncate;
* the arm word is a selector, and its reserved bits are zero (`pipeline.h`).
-/
def pipelineStaging (tab base : Nat) (args : List Value) (mem : Mem) : Prop :=
  ∃ (sc mk entw ep nk xp nxp xcarry dst ndst ev nev err nxp0 ndst0
      nev0 : Nat)
    (n epcap xpcap dstcap evcap arm : BitVec 64) (bs : List UInt8),
    args = [.ptr base, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 epcap,
      .ptr nk, .ptr xp, .int 64 xpcap, .ptr nxp, .ptr xcarry, .ptr dst,
      .int 64 dstcap, .ptr ndst, .ptr ev, .int 64 evcap, .ptr nev, .ptr err,
      .int 64 arm] ∧
    -- the document, its limit, and the zero-padded window the last block reads
    n.toNat = bs.length ∧
    bs.length ≤ (Limits.default).maxInput ∧
    readBytes mem base (64 * pipelineBlocks bs.length) =
      some (bs ++ List.replicate (64 * pipelineBlocks bs.length - bs.length) 0) ∧
    -- the document's read-past tail.  The last read past the document is the
    -- escape expander's, `HasBytes mem (b + n) 32` (`Γ_escape_expand.pre`), so
    -- a body ending at the document's last byte needs thirty-two readable bytes
    -- past it.  The padded window above does not carry them: it ends at
    -- `64 * pipelineBlocks bs.length`, and `#guard decide (64 * pipelineBlocks 64
    -- < 64 + 32)` holds, so a sixty-four-byte document stages one block and the
    -- decoder reads past its end.  This is the reserve window's defect class in
    -- the other direction — a region the body touches and the staging left
    -- unstaged — so it is staged here rather than narrowed out of the unit's
    -- clause.  The number is `JsonStage2Contract`'s `stage2ReadTail`; that
    -- module imports this one, so the extent is written out rather than read
    -- through the import, and the two `#guard`s beside each definition keep them
    -- equal.  It is a presence promise and not a wider read window: the window
    -- is what the mask and UTF-8 calls read, block for block, and its last block
    -- is `bs ++ padding` exactly; no clause reads these bytes' contents.
    HasBytes mem (base + 64 * pipelineBlocks bs.length) 32 ∧
    -- the UTF-8 stage's window begins three bytes below the document, and those
    -- bytes are zero: `Γ_utf8.pre` stages
    -- `readBytes mem (base - 3) (3 + 64 * nb) = some (utf8Window bs n nb)` and
    -- `utf8Window bs n nb` is `[0, 0, 0] ++ bs ++ padding`, so this clause and
    -- the document window above are that one window byte for byte
    3 ≤ base ∧
    readBytes mem (base - 3) 3 = some (List.replicate 3 0) ∧
    -- the stage is not defined on an empty document: `Γ_utf8.pre` requires
    -- `0 < n` and its post requires it too, while the entry test
    -- (`%cmp79.not = (n + 63) < 64`) sends a zero-length document straight past
    -- the loop to `for.cond.cleanup`, where the stage is called all the same.
    -- **The consequence is part of the clause.**  The empty document is outside
    -- this record's domain, so nothing is claimed about it: neither acceptance
    -- nor refusal at length zero is covered, and a reader who takes a refusal at
    -- zero as promised by `Γ_pipeline_units` is reading the record wrong.  The
    -- bound is `Γ_utf8`'s and the pipeline's staging carries it because the call
    -- site needs it; if that record widens to admit `n = 0`, this clause goes
    -- rather than standing as a limit the pipeline no longer has.
    0 < bs.length ∧
    -- the entry table: 8 KiB = 1024 u64 words, `pos8Table`
    readBytes mem tab 8192 = some pos8Table ∧
    -- the two carry slots, all zero for the document's first block; the escape
    -- list's is `carryPair`, the same definition the mask unit's `%sc` slot names
    -- at its first two words
    readBytes mem sc 24 = some (carrySlot false false false) ∧
    carryPair mem xcarry ⟨false, false⟩ false false ∧
    -- the counts, read in by the pipeline and by the escape list
    -- the count the loop starts at is zero: the caller stages the entry stream
    -- from its first lane, so the count slot reads as the empty stream's count.
    readBytes mem nk 8 = some (wordBytes 8 0) ∧
    readBytes mem nxp 8 = some (wordBytes 8 nxp0) ∧
    -- the entry stream's capacity, lifted over the whole document.  The count
    -- the loop starts at is the slot's zero above, so the capacity is the block
    -- count's lanes plus the emitter's nine-entry reserve and no caller prefix.
    64 * pipelineBlocks bs.length + 9 ≤ epcap.toNat ∧
    -- the escape list's capacity, with the batch reserve at every block
    HasBytes mem xp (4 * (nxp0 + 64 * pipelineBlocks bs.length + 8)) ∧
    -- the arena at its capacity, and the expanse the expander reaches inside it.
    -- The presence clause is the capacity because that is what stage 2's record
    -- reads (`Γ_stage2.pre`'s `HasBytes mem dst dstcap`), and a promise at the
    -- reached extent alone would leave the tail's call without its
    -- precondition.  The reached extent stays as the bound that puts it inside
    -- the capacity (`hasBytes_of_le`).  `pipelineRegions` stages the arena at
    -- the same capacity: the loop's write extents are separated from the staged
    -- entries, and a separation at the reached extent only would leave the bytes
    -- between it and the capacity unprotected, so the tail could not carry this
    -- promise past the loop.
    ndst0 + n.toNat + 64 ≤ dstcap.toNat ∧
    HasBytes mem dst dstcap.toNat ∧
    -- the event stream's presence *and* its room.  Presence alone admits a
    -- caller whose `evcap` is smaller than the stream stage 2 would append, and
    -- the measured body traps on that rather than overrunning; so the staging
    -- carries the header's written-buffer promise at the encoding's worst case
    -- — at most one record per input byte, at most thirteen bytes per record —
    -- and it lives here, so the specification's pre reads it off this staging
    -- rather than restating it.
    HasBytes mem ev evcap.toNat ∧
    nev0 + 13 * bs.length ≤ evcap.toNat ∧
    -- the stage-2 cursors, read in (the refusal slot is in the read set below)
    readBytes mem ndst 8 = some (wordBytes 8 ndst0) ∧
    readBytes mem nev 8 = some (wordBytes 8 nev0) ∧
    -- the two growing cursors' 64-bit room over the whole document.  The
    -- initial cursors' own bounds do not survive the growth: with `nk0 < 2 ^ 63`
    -- and a capacity at `2 ^ 63 + 100`, one block already hands POS8 a count of
    -- `2 ^ 63 + 63` — the witness beside this record.  The room is what the
    -- next iteration's calls consume, and both units' clauses read it through
    -- `cursorRoom_bounds`.
    cursorRoom 0 (pipelineBlocks bs.length) 9 ∧
    cursorRoom nxp0 (pipelineBlocks bs.length) 9 ∧
    64 * pipelineBlocks bs.length + 63 < 2 ^ 32 ∧
    -- the arm selector, bits three and above reserved and zero
    arm.toNat < 8 ∧
    -- the read set, and the staged objects' separation
    (∀ r ∈ pipelineReads base tab 0 nxp0 args, HasBytes mem r.1 r.2) ∧
    DisjointRegions (pipelineRegions base tab 0 nxp0 args) ∧
    -- **The document's base and the entry stream's are 64-bit words.**  The
    -- wrapper writes both addresses into eight-byte words the stages read back
    -- (`%sc`'s record, the entry stream's lanes), and a value at or above `2 ^ 64`
    -- would be read as itself modulo the word.  The base is also non-null: the
    -- stage-2 call's `%invariant.gep` is a signed `getelementptr` at `-1` from it,
    -- so `Γ_stage2.pre` asks `0 < b`, and the `3 ≤ base` below is the same
    -- statement for this staging.
    base < 2 ^ 64 ∧ ep < 2 ^ 64 ∧
    -- **The three staged addresses are 64-bit words, and the event cursor is
    -- a signed index.**  `%dst`, `%ev` and `%err` are the objects stage 2's walk
    -- hands its sub-calls, appends to and stores its refusal through, and the
    -- log's words naming the first two are eight-byte residues; the stage-2
    -- record states the same clauses (`stage2Pre`'s `dst`, `ev` and `err`
    -- widths), so the tail's call needs them here.  The last is the cursor's own
    -- bound: `if.then328.i` forms its record pointers from a signed index, and
    -- `nev0 + 13 * bs.length` is the worst case `evlen` reaches at the integers'
    -- own count (`evlen = nev0 + sum (map encodedSize)`, each size at most
    -- thirteen and each record for one input byte).  The last is the adapter's
    -- own: the eight appended staging objects sit at fixed offsets above the
    -- table (`stage2WorkExtents`), and the refusal record's address is stored
    -- into the cursor record's eight-byte error word, so it is a word too.
    dst < 2 ^ 64 ∧ ev < 2 ^ 64 ∧ err < 2 ^ 64 ∧ stage2WorkE tab < 2 ^ 64 ∧
    nev0 + 13 * bs.length < 2 ^ 63

/-! ### The count slot's witness

Kept beside the staging, as the room clause's is, because it is why the count
clause reads zero rather than accepting a caller's prefix: a stored count is the
caller's own word, and one entry stored below the emitters' first position makes
the stream the tail reads decreasing.
-/

/-- **A word holding five is not the empty stream's count.**  The staging states
the count slot as `wordBytes 8 0`; this is the arithmetic that makes a slot
holding five a different eight bytes. -/
theorem wordBytes_zero_ne_five : wordBytes 8 5 ≠ wordBytes 8 0 := by decide

/-- **The `[5]`-at-block-3 staging is refused.**  The count slot is the argument
list's eighth slot, and `pipelineStaging` pins that slot's eight bytes to the
empty stream's count.  A caller that stages one entry there — the `ent0 = [5]`
witness, whose next appended position is 3, so the stream the tail would read is
`[5, 3]` — therefore stages no pipeline at all: the slot's two readings are the
same eight bytes, and `wordBytes_zero_ne_five` is why they cannot be both five and
zero.  The refusal is at the record's own count clause and not at the entry lanes,
which is what makes the empty-count staging a clause rather than a convention the
call site could decline. -/
theorem prefix_slot_refused {tab base : Nat} {mem : Mem} {nk : Nat}
    {sc mk entw ep xp nxp xcarry dst ndst ev nev err : Nat}
    {n epcap xpcap dstcap evcap arm : BitVec 64}
    (hst : pipelineStaging tab base
      [.ptr base, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 epcap,
       .ptr nk, .ptr xp, .int 64 xpcap, .ptr nxp, .ptr xcarry, .ptr dst, .int 64 dstcap,
       .ptr ndst, .ptr ev, .int 64 evcap, .ptr nev, .ptr err, .int 64 arm] mem)
    (hfive : readBytes mem nk 8 = some (wordBytes 8 5)) : False := by
  obtain ⟨sc', mk', entw', ep', nk', xp', nxp', xcarry', dst', ndst', ev', nev', err',
    nxp0, ndst0, nev0, n', epcap', xpcap', dstcap', evcap', arm', bs, hargs, _hn, _hlim,
    _hwin, _htail, _hb3, _hzero3, _hpos, _htab, _hsc, _hcarry, hcount, -⟩ := hst
  -- the eighth slot's address is the one the staging's count clause names
  have hslot : nk = nk' := by
    have hptr := congrArg (fun l : List Value => (l.drop 7).head?) hargs
    simpa using hptr
  rw [← hslot] at hcount
  rw [hfive] at hcount
  exact wordBytes_zero_ne_five (Option.some.inj hcount)

/-! ### The room clause's witness

Kept beside the staging rather than in a later module, because it is the reason
the clause is written the way it is: the clauses the staging used to state about
the entry count admitted a state whose second iteration hands POS8 a count at or
above `2 ^ 63`.  The state below satisfies the initial-cursor bound, the block
count's `uint32` bound and the capacity clause, and fails the room.
-/

/-- **The room clause is not implied by the staging's other count clauses.**  A
one-block document with `nk0 = 2 ^ 63 - 1` and a capacity at `2 ^ 63 + 100`
satisfies `nk0 < 2 ^ 63`, `64 * blocks + 63 < 2 ^ 32` and
`nk0 + 64 * blocks + 9 ≤ epcap.toNat`, and the count the next block's POS8 call
receives is at or above `2 ^ 63`, which its `pre` refuses.  The same arithmetic
applies to the escape count with `nxp0` in place of `nk0`, which is why the
staging states the room for both. -/
theorem cursorRoom_not_implied_by_old_staging :
    ∃ (nk0 blocks : Nat) (epcap : BitVec 64),
      nk0 < 2 ^ 63 ∧ 64 * blocks + 63 < 2 ^ 32 ∧
      nk0 + 64 * blocks + 9 ≤ epcap.toNat ∧
      ¬ cursorRoom nk0 blocks 9 := by
  refine ⟨2 ^ 63 - 1, 1, BitVec.ofNat 64 (2 ^ 63 + 100), ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
    decide
  · have hlt : ¬ (2 ^ 63 - 1 + 64 * 1 + 9 < 2 ^ 63) := by
      have h72 : 2 ^ 63 - 1 + 64 * 1 + 9 = 2 ^ 63 + 72 := by decide
      rw [h72]
      exact Nat.not_lt_of_ge (Nat.le_add_right _ 72)
    simpa only [cursorRoom] using hlt

/-! ### The extents the post names

The run reports the arena's and the event stream's extents in its two cursor
slots, and the post's reads, its frame and the specification's clauses are all
stated at those two numbers.  A *consumer* that has to say something at them
cannot take them from this post's existential witnesses: those are bound inside
the post, and two existential witnesses are two numbers until something
identifies them.  So the pair is a named component here —
`pipelineOutputExtents` — and a reader who needs the extents names this rather
than carrying a witness of its own.

**What pins the pair, and why the bound is part of it.**  The slot's eight-byte
word alone identifies a value modulo `2 ^ 64`: `w` and `w + 2 ^ 64` encode to
the same eight bytes, so the word leaves the extent free in its residue class,
and every longer readable prefix of the buffer would satisfy the post's read
clause as well.  The bound is what makes the word decide the number: `bytesToNat`
recovers the residue from the eight bytes, so the value below the word's width is
unique (`pipelineOutputExtents_unique`).  A correspondence stated at these
extents is then satisfiable at the run's own pair; without the bound it would
still have to hold at every readable prefix, which is the shape the parser half
carried before this clause existed.

**The bound is the caller's already.**  It adds no promise to `pipelineStaging`:
the stage-2 post's growth clauses give `ndst' ≤ ndst0 + n` and
`nev' ≤ nev0 + 13 * n`, and the staging's capacities give
`ndst0 + n + 64 ≤ dstcap.toNat < 2 ^ 64` and
`nev0 + 13 * n ≤ evcap.toNat < 2 ^ 64`, so both bounds are arithmetic over
numbers the record already names.  The arena's extent here is the slot's, the
decoder's output, and it reaches those numbers through `ndstU ≤ ndst'`: the
reserve charged the window the frame names, so the reported extent is at most
the reserved one and the reserved one carries the capacity arithmetic. -/
def pipelineOutputExtents (args : List Value) (o : Outcome)
    (ndst' nev' : Nat) : Prop :=
  match o with
  | .ret (some (.int 64 _)) m =>
      match args with
      | [.ptr _, .int 64 _, .ptr _, .ptr _, .ptr _, .ptr _, .int 64 _,
         .ptr _, .ptr _, .int 64 _, .ptr _, .ptr _, .ptr _, .int 64 _,
         .ptr ndst, .ptr _, .int 64 _, .ptr nev, .ptr _, .int 64 _] =>
          ndst' < 2 ^ 64 ∧ nev' < 2 ^ 64 ∧
          readBytes m ndst 8 = some (wordBytes 8 ndst') ∧
          readBytes m nev 8 = some (wordBytes 8 nev')
      | _ => False
  | _ => False

/-! ### The post -/

/-- The boundary projection of the loop-exit invariant and the tail's per-unit
facts, at the outcome the run returns.

On return the verdict is the ABI's accept/refuse word and the caller observes,
at its own buffers, what the units left there: the four cursors advance, the
entry stream, the escape list, the decoded arena and the event stream hold their
prefixes, the refusal word is written exactly when the run refuses, and no byte
outside the extents the run wrote has moved.  Those are the loop's exit state
counts and prefixes and the tail units' own post shapes, read at this body's
arguments; the semantic content — that the stream decodes to `decodeTape`'s
value, that the verdict is `parseBytes`'s — is `Σ_pipeline`'s and deliberately
not restated here.  `.ub` is refused by the `match`, and a non-`i64` return or a
void return is outside the shape `retsValued pipelineBody` pins.

**The unchanged extents are the units' whole touched extents, reserve included.**
A callee that stores eight entries past the count it reports, or a vector past
the decoded extent, has written those bytes whatever it reports, and a frame
naming only the counted extent is false exactly where a reserve is written: it
would leave a byte the run moved outside every extent the post names.  So each of
the three extents below is the unit's own width and not a figure chosen here:
the entry emitter's frame reaches `o + 4 * (k' + 8)`
(`JsonEntrySteps.lean:31-34`, where the eight is its sentinel lane), giving
`(ep, 4 * (nk' + 8))`; the escape batch reserves eight entries past its block's
count (`batchReserve`), and the list record's frame starts at the stream's cursor —
`(xp + 4 * xn0, 4 * (len + batchReserve))`, its own positions and that reserve —
while a consumer orders its regions against the block's touched extent
`(xp, 4 * touchedPositions xn0 len)`, the frame's widening to the stream's base.  So
composing the blocks' frames while the counts only grow reaches at most
`nxp' + batchReserve` entries, giving `(xp, 4 * (nxp' + batchReserve))`; and the
decoder writes `US_SLACK`,
sixty-four bytes, past the decoded extent (`kernel/json/stage2.h`), giving
`(dst, ndst' + 64)`.

**The pattern the two widened records share, named where a reader meets its
members.**  `pipelineStaging` above stated the event stream's presence
(`HasBytes mem ev evcap.toNat`) without the room stage 2 appends into; and the
extents below were the counted output rather than the touched region.
`escapePositionsPost` is the third member of that family, in its other direction:
its frame named the stream's *capacity* while its own presence clause
(`HasBytes m xp (4 * blockMax xn0)`) names the capacity too, so the two clauses
said the same width — one demanding silence over bytes the run never wrote and one
promising they are present — and the block's touched extent, the only width the run
kept, appeared nowhere.  It names the touched extent now, with the capacity left to
the presence clause.  **Every region a record names is the callee's whole touched
extent, including its reserve, and every staging a record requires is presence
*and* room to write.**  A reader about to narrow one of these regions to the count a
callee returns should read the other two first: that narrowing is exactly the
defect each of them carried, because a frame *below* the touched extent leaves the
reserve outside every region the post names.  A frame *above* it is the opposite
defect — a silence the run never kept — and the escape record carried both readings
until the two clauses were separated.

**The arena and event extents are named here, and named once.**  `ndst'` and
`nev'` below were witnesses of the post only, which left a consumer that has to
state something at them with nothing to name: the extents are the cursor slots'
values, so a second witness is the same number only modulo `2 ^ 64`.  The post
therefore names the pair through `pipelineOutputExtents`, whose clauses are the
two slot reads together with the bound that makes each word decide its value, and
a reader who needs "the extents this record reports" names that component.  The
alternative — an equality here pinning this post's pair to whatever a second
party calls the extents — is not smaller: it needs that party's extents to be a
term both sides can write, and the only such term is the slot word plus the
bound, which is what the component states.  So the component is the whole of the
change, and it is where the next reader meets the extents.

**The arena has two extents, and the post names both.**  The cursor cell holds the
*used* extent, the decoder's output `ndstU`; the reserve charged a window that
reaches sixty-four bytes past it, and that window is the *reserved* extent
`ndst'`, which is where the frame's arena entry, the presence claim and the
capacity arithmetic are stated.  A frame at `ndstU` would leave the reserve
outside every region the post names, so both numbers are witnesses and
`ndstU ≤ ndst'` relates them.  The output pair and `out`'s read are at `ndstU`;
the frame's arena entry is `(dst, ndst' + 64)`.  The event stream has no reserve
of its own in this shape, so its pair of extents coincides and `nev'` is one
number.

**The two count slots are in the post twice, and in two senses.**  Their words are
read at `nk` and `nxp` (presence and value), and both extents are entries of the
`UnchangedOutside` list — the list is the regions the run *may* write, and the
loop's emitters write these two.  What the post does not and cannot say is that
the tail's stage-2 call left them alone: `Γ_stage2` is a record at thirteen
arguments that do not include these two addresses, so its post has no term for
them.  That fact lives at the adapter instead, as the separation of the two words
from the seven objects the walk writes (`stage2StagedPre_countSlots`), and the
pipeline's proof takes it as an explicit hypothesis — `Stage2SlotKeeps`, named in
`PipelineDischarge` where both sides are in scope.  A post cannot supply it: the
callee's scratch is the callee's, and this record's arguments are the caller's.

**The frame names the callee's scratch too, and its stack slots.**  The stage-2
selection writes seven objects the stage-2 ABI does not carry (`%c.i`, both
container stacks, the token, `%s`, `%z`, `%e`), the number path's output slot
`%d.i`, and the stack its allocating calls write — the four `alloca`s its `entry`
block takes (`%ei.i`, `%root_done.i`, `%xj.i`, `%outn.i`) and every slot a later
allocating call takes above them — so a frame that stopped at the five ABI write
regions would be false of the composite run.  All of them therefore appear as
witnesses of this post's existential and their extents are appended to the
`UnchangedOutside` list:
the seven and `%d.i` through `stage2ReportScratch`, and the stack through the
interval from `alloc` to `allocEnd` — the same shape the stage-2 record's own frame
names, since the callee's allocator is monotone and a fixed five-slot window is
false of a run that has allocated past it.

The stack's two ends are the *callee's*, so the caller cannot name them: they
enter as witnesses, exactly as the seven do.  A witness is not a licence — moving
either end changes the bytes the frame demands silence over — and the values the
run supplies are the cursor its stage-2 call was made at and the cursor that call
reached, which the tail reads off the stage-2 post it consumes
(`PipelineDischarge.pipelineTailTarget`).  `_next` stays unused: the callee's
cursor is `≥` the pipeline's, and the model carries no monotonicity to transport
it, so the number is the callee's business as the callee's scratch is. -/
def pipelineUnitsPost (args : List Value) (mem : Mem) (_next : Nat)
    (o : Outcome) : Prop :=
  match o with
  | .ub => False
  | .ret (some (.int 64 verdict)) m =>
      match args with
      | [.ptr _, .int 64 _, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 _,
         .ptr nk, .ptr xp, .int 64 _, .ptr nxp, .ptr xcarry, .ptr dst, .int 64 _,
         .ptr ndst, .ptr ev, .int 64 _, .ptr nev, .ptr err, .int 64 _] =>
          (verdict = 0 ∨ verdict = 1) ∧
          ∃ (nk' nxp' ndstU ndst' nev' : Nat) (ent : List Nat) (ps : List Nat)
            (out evs : List UInt8) (c ctype cst tok s z e d alloc allocEnd : Nat),
            ndstU ≤ ndst' ∧
            pipelineOutputExtents args o ndstU nev' ∧
            readBytes m nk 8 = some (wordBytes 8 nk') ∧
            readBytes m nxp 8 = some (wordBytes 8 nxp') ∧
            readLanes32 m ep nk' = some ent ∧
            readBytes m xp (4 * nxp') = some (positionsBytes 4 ps) ∧
            readBytes m dst ndstU = some out ∧
            readBytes m ev nev' = some evs ∧
            (verdict = 0 →
              ∃ e : Nat, readBytes m err 8 = some (wordBytes 8 e)) ∧
            (verdict = 1 → readBytes m err 8 = readBytes mem err 8) ∧
            alloc ≤ allocEnd ∧
            UnchangedOutside mem m
              (([(sc, 24), (mk, 48), (entw, 8), (ep, 4 * (nk' + 8)), (nk, 8),
                 (xp, 4 * (nxp' + batchReserve)), (nxp, 8), (xcarry, 16),
                 (dst, ndst' + 64), (ndst, 8), (ev, nev'), (nev, 8), (err, 8)] ++
                stage2ReportScratch c ctype cst tok s z e d) ++
                [(alloc, allocEnd - alloc)])
      | _ => False
  | _ => False

/-! ### The extent pair is the record's own

The bound in `pipelineOutputExtents` is not decoration: it is what turns the
slot's word into the extent.  The two lemmas below are the arithmetic — the
decoder `bytesToNat` reads the residue back out of the eight bytes, so a word and
a bound decide the value — and the corollary states the consequence at the shape
the post is written in: a pair satisfying the component is *the* pair, so a
correspondence stated at the record's extents is satisfiable at one pair rather
than at every readable prefix. -/

/-- **Eight bytes of a word decide the value's residue.**  `bytesToNat` is a
function of the bytes, and `natToBytes_toNat` says it recovers `v % 256 ^ 8`. -/
theorem wordBytes_residue {x y : Nat} (h : wordBytes 8 x = wordBytes 8 y) :
    x % 2 ^ 64 = y % 2 ^ 64 := by
  have h1 := congrArg bytesToNat h
  simp only [wordBytes, natToBytes_toNat,
    show (256 : Nat) ^ 8 = 2 ^ 64 from by decide] at h1
  exact h1

/-- **A slot's word and the bound decide the value.**  Two numbers below the
word's width whose encodings are the same eight bytes are equal; above it the
encoding is only the residue, which is why the component carries the bound. -/
theorem slotExtent_eq {m : Mem} {slot x y : Nat} (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64)
    (h : readBytes m slot 8 = some (wordBytes 8 x))
    (h' : readBytes m slot 8 = some (wordBytes 8 y)) : x = y := by
  have hw : wordBytes 8 x = wordBytes 8 y :=
    Option.some.inj (h.symm.trans h')
  have hr := wordBytes_residue hw
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hr
  exact hr

/-- **The pair the post names is unique.**  At the argument shape the post is
stated at the component reads only the two cursor slots, so two pairs satisfying
it for the same outcome agree: each extent is its slot's word below the bound. -/
theorem pipelineOutputExtents_unique {m : Mem} {ndst nev : Nat}
    {ndst' nev' ndst'' nev'' : Nat}
    (h : pipelineOutputExtents
      [.ptr 0, .int 64 0, .ptr 0, .ptr 0, .ptr 0, .ptr 0, .int 64 0, .ptr 0,
       .ptr 0, .int 64 0, .ptr 0, .ptr 0, .ptr 0, .int 64 0, .ptr ndst,
       .ptr 0, .int 64 0, .ptr nev, .ptr 0, .int 64 0]
      (.ret (some (.int 64 0)) m) ndst' nev')
    (h' : pipelineOutputExtents
      [.ptr 0, .int 64 0, .ptr 0, .ptr 0, .ptr 0, .ptr 0, .int 64 0, .ptr 0,
       .ptr 0, .int 64 0, .ptr 0, .ptr 0, .ptr 0, .int 64 0, .ptr ndst,
       .ptr 0, .int 64 0, .ptr nev, .ptr 0, .int 64 0]
      (.ret (some (.int 64 0)) m) ndst'' nev'') :
    ndst' = ndst'' ∧ nev' = nev'' := by
  simp only [pipelineOutputExtents] at h h'
  obtain ⟨hx, hy, hw, hz⟩ := h
  obtain ⟨hx', hy', hw', hz'⟩ := h'
  exact ⟨slotExtent_eq hx hx' hw hw', slotExtent_eq hy hy' hz hz'⟩

/-! ### A cursor above every staged object exists

`pipelineStagedBelow` is satisfiable at every staging, so the clause it adds to
the record's precondition excludes no caller's memory: a caller that stages these
objects has a cursor above them (its own, after the last allocation), and the
number below is that cursor's existence proof.  The witness is the sum of the
regions' end addresses, which bounds each of them. -/

/-- The sum of the listed regions' end addresses. -/
def stagedExtentSum (rs : List (Nat × Nat)) : Nat :=
  rs.foldr (fun r acc => r.1 + r.2 + acc) 0

/-- **A member's end is inside the sum.** -/
theorem le_stagedExtentSum : ∀ (rs : List (Nat × Nat)) (r : Nat × Nat),
    r ∈ rs → r.1 + r.2 ≤ stagedExtentSum rs
  | [], r, hr => absurd hr (by simp)
  | s :: ss, r, hr => by
      simp only [stagedExtentSum, List.foldr_cons]
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · have h := le_stagedExtentSum ss r hr
        simp only [stagedExtentSum] at h
        omega

/-- **Every staging is admissible at some cursor.**  The staging's own escape
count is below the word's width (`cursorRoom nxp0 blocks 9`), so the only value
the count slot reads as is that one, and the sum of the staged ends is above every
region at it. -/
theorem exists_stagedBelow {tab base : Nat} {args : List Value} {mem : Mem}
    (hst : pipelineStaging tab base args mem) :
    ∃ next, pipelineStagedBelow tab base args mem next := by
  obtain ⟨sc, mk, entw, ep, nk, xp, nxp, xcarry, dst, ndst, ev, nev, err, nxp0, ndst0,
    nev0, n, epcap, xpcap, dstcap, evcap, arm, bs, hargs, hn, hlim, hwin, htail, hb3,
    hzero3, hpos, htab, hsc, hcarry, hnk, hnxp, hepcap, hxp, hdstcap, hdst, hev,
    hevcap, hndst, hnev, hroomk, hroomxn, hblk, harm, hreads, hdisj, hbLt, hepLt⟩ := hst
  subst hargs
  have hnxp0lt : nxp0 < 2 ^ 64 := by
    have h := hroomxn
    simp only [cursorRoom] at h
    omega
  refine ⟨stagedExtentSum (pipelineRegions base tab 0 nxp0
    [.ptr base, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 epcap,
     .ptr nk, .ptr xp, .int 64 xpcap, .ptr nxp, .ptr xcarry, .ptr dst,
     .int 64 dstcap, .ptr ndst, .ptr ev, .int 64 evcap, .ptr nev, .ptr err,
     .int 64 arm]), ?_⟩
  intro nxp0' hlt hread
  have hread' : readBytes mem nxp 8 = some (wordBytes 8 nxp0') := by
    simpa only [pipelineNxpSlot] using hread
  have hword : wordBytes 8 nxp0 = wordBytes 8 nxp0' :=
    Option.some.inj (hnxp.symm.trans hread')
  have hres : nxp0 = nxp0' := by
    have h := wordBytes_residue hword
    rwa [Nat.mod_eq_of_lt hnxp0lt, Nat.mod_eq_of_lt hlt] at h
  subst hres
  exact fun r hr =>
    le_stagedExtentSum (pipelineRegions base tab 0 nxp0
      [.ptr base, .int 64 n, .ptr sc, .ptr mk, .ptr entw, .ptr ep, .int 64 epcap,
       .ptr nk, .ptr xp, .int 64 xpcap, .ptr nxp, .ptr xcarry, .ptr dst,
       .int 64 dstcap, .ptr ndst, .ptr ev, .int 64 evcap, .ptr nev, .ptr err,
       .int 64 arm]) r hr

/-! ### The record -/

/-- The assembled pipeline's unit-level record: the staging above, the
arguments-only counted budget, and the boundary projection of the loop-exit
invariant with the tail's per-unit facts.  It is `Γ_pipeline_units`, not the
specification record; see the module docstring.

Both the table and the document are parameters because `Satisfies` fixes the
call environment before it quantifies over arguments: `pipelineCalls tab base`
chooses the POS8 table and the escape record's base, so the pre must promise the
table at that `tab`, and the staging now names it.

**The precondition names the cursor too, and that is the one tightening of the
input domain.**  The staging is about the memory; the two stage-2 calls the tail
makes are judged at a cursor, and stage 2's `pre` bounds the objects it reads by
that cursor.  The relation between the two cannot be a clause of a memory
predicate: `next` is the caller's allocator cursor, a number the caller passes.
So the record's `pre` is the staging *and* `pipelineStagedBelow`, which says the
staged objects end at or below that cursor.  Every real caller satisfies it — it
allocated these objects before it called — and `exists_stagedBelow` shows every
staging is admissible at some cursor, so no staged memory is excluded; what is
excluded is a cursor *below* the objects the caller staged, which no execution
presents.  Before this clause the pipeline's post was stated at a cursor the
records never named, and the two stage-2 calls' watermark had to be assumed at
the tail instead (`PipelineDischarge.stage2Watermark`, now a projection of the
exit predicate's own last conjunct). -/
def Γ_pipeline_units (tab base : Nat) : MemContract where
  budget := pipelineBudget
  pre := fun args mem next =>
    pipelineStaging tab base args mem ∧ pipelineStagedBelow tab base args mem next ∧
    pipelineStage2Workspace tab base args mem next
  post := pipelineUnitsPost

/-! ### Sanity checks on the statement's arithmetic -/

-- A block count rounds up and a zero-length document is one no-op block.
#guard decide (pipelineBlocks 0 = 0 ∧ pipelineBlocks 1 = 1 ∧
  pipelineBlocks 64 = 1 ∧ pipelineBlocks 65 = 2)

-- A shaped argument list gives the thirteen regions, including the entry
-- table once at 8 KiB; an unshaped one gives none.
#guard (pipelineReads 0 1024 0 0
  [.ptr 0, .int 64 1, .ptr 8, .ptr 32, .ptr 80, .ptr 88, .int 64 256,
   .ptr 120, .ptr 128, .int 64 256, .ptr 160, .ptr 168, .ptr 184,
   .int 64 4096, .ptr 208, .ptr 216, .int 64 4096, .ptr 240, .ptr 248,
   .int 64 0]).length == 13
#guard (pipelineReads 0 1024 0 0 []).length == 0

-- The staged document is two adjacent extents: the UTF-8 window's padded block,
-- ending at `base + 64 * blocks`, and the read-past tail that begins there.  At
-- `base = 64` and a sixty-four-byte document the window is `61 .. 128` and the
-- tail `128 .. 160`, which is where the decoder's read past the padded window
-- lands — the arithmetic the staging's `HasBytes` clause stages.
#guard decide ((pipelineRegions 64 4096 0 0
  [.ptr 0, .int 64 64, .ptr 8, .ptr 32, .ptr 80, .ptr 88, .int 64 256,
   .ptr 120, .ptr 128, .int 64 256, .ptr 160, .ptr 168, .ptr 184,
   .int 64 4096, .ptr 208, .ptr 216, .int 64 4096, .ptr 240, .ptr 248,
   .int 64 0]).take 2 = [(61, 67), (128, 32)])
#guard (pipelineRegions 64 4096 0 0
  [.ptr 0, .int 64 1, .ptr 8, .ptr 32, .ptr 80, .ptr 88, .int 64 256,
   .ptr 120, .ptr 128, .int 64 256, .ptr 160, .ptr 168, .ptr 184,
   .int 64 4096, .ptr 208, .ptr 216, .int 64 4096, .ptr 240, .ptr 248,
   .int 64 0]).length == 16

-- The two count slots are the staging's own entries 7 and 9, at the arguments'
-- `%nk` (120) and `%nxp` (160): the control for the docstrings above, so their
-- membership is read off the list rather than counted out of the prose.
#guard (pipelineRegions 64 4096 0 0
  [.ptr 0, .int 64 1, .ptr 8, .ptr 32, .ptr 80, .ptr 88, .int 64 256,
   .ptr 120, .ptr 128, .int 64 256, .ptr 160, .ptr 168, .ptr 184,
   .int 64 4096, .ptr 208, .ptr 216, .int 64 4096, .ptr 240, .ptr 248,
   .int 64 0])[7]? == some (120, 8)
#guard (pipelineRegions 64 4096 0 0
  [.ptr 0, .int 64 1, .ptr 8, .ptr 32, .ptr 80, .ptr 88, .int 64 256,
   .ptr 120, .ptr 128, .int 64 256, .ptr 160, .ptr 168, .ptr 184,
   .int 64 4096, .ptr 208, .ptr 216, .int 64 4096, .ptr 240, .ptr 248,
   .int 64 0])[9]? == some (160, 8)

/-! ### Axiom footprints

The room derivation carries no axioms, and the witnesses only `propext` (their
`decide` closes a closed comparison).  The extent lemmas sit at `propext` and
`Quot.sound` — `bytesToNat` and the division lemmas are choice-free, so pinning
the extents adds no carrier.
-/

/-- info: 'LeanLLVM.Refinement.cursorRoom' does not depend on any axioms -/
#guard_msgs in
#print axioms cursorRoom

/-- info: 'LeanLLVM.Refinement.cursorRoom_bounds' does not depend on any axioms -/
#guard_msgs in
#print axioms cursorRoom_bounds

/-- info: 'LeanLLVM.Refinement.cursorRoom_not_implied_by_old_staging' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cursorRoom_not_implied_by_old_staging

/-- info: 'LeanLLVM.Refinement.wordBytes_zero_ne_five' does not depend on any axioms -/
#guard_msgs in
#print axioms wordBytes_zero_ne_five

/-- info: 'LeanLLVM.Refinement.prefix_slot_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prefix_slot_refused

/-- info: 'LeanLLVM.Refinement.pipelineOutputExtents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pipelineOutputExtents

/-- info: 'LeanLLVM.Refinement.pipelineOutputExtents_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pipelineOutputExtents_unique

end LeanLLVM.Refinement
