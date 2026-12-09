/-
The delegate walk's pinned body and its entry contract.

`kernel/json/tape_native.c` compiles `kernel/json/tape_walk.c` into
`@leanllvm_json_walk`, the sink-driven walk that the tape entry calls at
`tape_native.c:376`.  Its emission is captured at
`20261207T200542Z-Q6Q5CC` (revision `794e816`, lane
`FLAT_VALIDATE=1 TAPE_BATCH=0`), and `probes/install/ir/tape-delegate-walk.ll`
is that function's whole text, normalised for the reader with every
normalisation documented in its own header.

This module states the walk lane's entry contract at that emission.  The
contract is `delegateWalkEntry`: from the state the twelve `walkArgs` of a
`WalkEntrySupply` produce, with the document's bytes readable at the frame's
`data`, the walk — run under the fixed `delegateWalkCalls` — returns a
`DelegateWalkSummary` — its status word, the packed words its sink wrote and
their count, and the refusal words it left at the caller's error record
`fr.alloc + 104` — within `delegateWalkFuel bs` control steps.
The body calls `walk_body` and runs 220 blocks, so the contract is declared as
one statement-level axiom rather than proved here; the walk's cutpoint family
discharges it and removes the axiom.  The axiom's report at the end of this file
is the record of that obligation, and the fixture pin below is its evidence: the
guards read the committed text, check the function the contract is stated at,
and check that each pinned block parses to the literal AST the contract cites.

The pin mirrors `JsonTapeWalkEntrySim`'s: the entry block's unlabelled shape
gets a name from the parser's free-label rule (`LeanLLVM/Parser.lean`), and the
literal AST is tied to the parsed function at elaboration time, with a mutation
control so the equality is not vacuous.
-/
import LeanLLVM.JSON.Refinement.JsonTapeWalkIR
import LeanLLVM.JSON.Refinement.JsonTapeStaging.WalkSupply
import LeanLLVM.Parser

set_option autoImplicit false

namespace LeanLLVM.Refinement.JsonTapeDelegateWalkIR

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeStaging

/-! ### The fixture -/

/-- The delegate walk's whole function, as captured and normalised. -/
def delegateWalkSrc : String :=
  include_str "../../../probes/install/ir/tape-delegate-walk.ll"

/-- The same text with the entry's `%4` guard inverted: the parse-correspondence
control. -/
def delegateWalkSrcMutated : String :=
  delegateWalkSrc.replace "  %35 = icmp eq i64 %4, 0"
    "  %35 = icmp ne i64 %4, 0"

/-- Parse a fixture and take its single function. -/
def firstFunction (src : String) : Option Function :=
  match parseModule src with
  | .ok m => m.functions.head?
  | .error _ => none

/-- The fixture's own parse.  Every guard below reads this, and the contract is
stated at the function it yields. -/
def delegatePinnedFunction : Option Function := firstFunction delegateWalkSrc

/-- The pinned function.  The guards prove the parse succeeds, so the fallback
is never taken; it exists because a `Function` value, not an `Option`, is what
the contract's state is built from. -/
def delegateFunction : Function :=
  delegatePinnedFunction.getD
    { name := "", retTy := .void, params := [], blocks := [] }

/-- The unlabelled entry block's synthesized name: the smallest decimal that
appears neither as a token nor as a `%`-register anywhere in the body.  The
emission's own entry label is `%12`, which the fixture carries only in a
predecessor comment, and `0` through `992` all appear as literals or registers,
so `993` is free. -/
def delegateEntryLabel : String := "993"

/-! ### The pinned AST

The three blocks the entry contract cites: the prologue's single block, the
`umin` guard block, and the value dispatch's first cutpoint. -/

/-- The entry block, transcribed from the fixture's `define` body: the five
allocations, the five lifetime markers, the two `memset`s, the container frame
and error record the walk initialises, the guard `icmp eq i64 %4, 0`, and the
branch to the refusal exit `42` or to the guard block `36`. -/
def blockDelegateEntry : Block :=
  { name := delegateEntryLabel,
    instrs :=
      [ .alloca "%13" (.int 64) 8, .alloca "%14" (.array 520 (.int 8)) 16,
        .alloca "%15" (.struct "OdCur" 1192) 8,
        .alloca "%16" (.struct "Err" 24) 8,
        .alloca "%17" (.struct "Walk" 40) 8,
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 8#64)), (.ptr, .reg "%13")],
        .store (.int 64) (.imm (.int 64 0#64)) (.reg "%13"),
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 520#64)), (.ptr, .reg "%14")],
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 1192#64)), (.ptr, .reg "%15")],
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 24#64)), (.ptr, .reg "%16")],
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 40#64)), (.ptr, .reg "%17")],
        .callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg "%11"), (.int 8, .imm (.int 8 0#8)),
           (.int 64, .imm (.int 64 16#64)), (.int 1, .imm (.int 1 0#1))],
        .store .ptr (.reg "%11") (.reg "%17"),
        .gep "%18" (.int 8) (.reg "%17") (.imm (.int 64 8#64)),
        .store .ptr (.reg "%10") (.reg "%18"),
        .load "%19" .ptr (.reg "%10"),
        .gep "%20" (.int 8) (.reg "%17") (.imm (.int 64 16#64)),
        .store .ptr (.reg "%19") (.reg "%20"),
        .gep "%21" (.int 8) (.reg "%17") (.imm (.int 64 24#64)),
        .store (.int 64) (.imm (.int 64 0#64)) (.reg "%21"),
        .gep "%22" (.int 8) (.reg "%9") (.imm (.int 64 16#64)),
        .load "%23" (.int 64) (.reg "%22"),
        .gep "%24" (.int 8) (.reg "%17") (.imm (.int 64 32#64)),
        .store (.int 64) (.reg "%23") (.reg "%24"),
        .gep "%25" (.int 8) (.reg "%9") (.imm (.int 64 8#64)),
        .load "%26" (.int 64) (.reg "%25"),
        .store (.int 32) (.imm (.int 32 1#32)) (.reg "%16"),
        .gep "%27" (.int 8) (.reg "%16") (.imm (.int 64 8#64)),
        .store (.int 64) (.imm (.int 64 0#64)) (.reg "%27"),
        .gep "%28" (.int 8) (.reg "%16") (.imm (.int 64 16#64)),
        .store .ptr (.global "@.str") (.reg "%28"),
        .gep "%29" (.int 8) (.reg "%15") (.imm (.int 64 32#64)),
        .callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg "%29"), (.int 8, .imm (.int 8 0#8)),
           (.int 64, .imm (.int 64 1160#64)), (.int 1, .imm (.int 1 0#1))],
        .store .ptr (.reg "%0") (.reg "%15"),
        .gep "%30" (.int 8) (.reg "%15") (.imm (.int 64 8#64)),
        .store (.int 64) (.reg "%2") (.reg "%30"),
        .gep "%31" (.int 8) (.reg "%15") (.imm (.int 64 16#64)),
        .store .ptr (.reg "%3") (.reg "%31"),
        .gep "%32" (.int 8) (.reg "%15") (.imm (.int 64 24#64)),
        .store (.int 64) (.reg "%4") (.reg "%32"),
        .gep "%33" (.int 8) (.reg "%15") (.imm (.int 64 1112#64)),
        .store .ptr (.reg "%16") (.reg "%33"),
        .gep "%34" (.int 8) (.reg "%0") (.imm (.int 64 0xffffffffffffffff#64)),
        .icmp "%35" .eq 64 (.reg "%4") (.imm (.int 64 0#64)) ],
    term := .condbr (.reg "%35") "42" "36" }

/-- The guard block, transcribed from the fixture: the `umin(%26, 520)` lowering,
the container-frame pointer it stores through, and the truncation the depth test
reads. -/
def blockDelegate36 : Block :=
  { name := "36",
    instrs :=
      [ .icmp "%37c" .ult 64 (.reg "%26") (.imm (.int 64 520#64)),
        .select "%37" (.int 64) (.reg "%37c") (.reg "%26")
          (.imm (.int 64 520#64)),
        .gep "%38" (.int 8) (.reg "%15") (.imm (.int 64 32#64)),
        .trunc "%39" 64 32 (.reg "%37") ],
    term := .br "46" }

/-- The first cutpoint, transcribed from the fixture: the loop's three carried
registers at their entry values, the entry word, and the dispatch `switch` on
the document's byte. -/
def blockDelegate46 : Block :=
  { name := "46",
    instrs :=
      [ .phi "%47" (.int 64) [("36", .imm (.int 64 0#64)),
                                ("345", .reg "%348")],
        .phi "%48" (.int 32) [("36", .imm (.int 32 0#32)),
                                ("345", .reg "%347")],
        .phi "%49" (.int 8) [("36", .imm (.int 8 0#8)),
                              ("345", .reg "%346")],
        .binop "%50" .add 64 (.reg "%47") (.imm (.int 64 1#64)),
        .gep "%51" (.int 32) (.reg "%3") (.reg "%47"),
        .load "%52" (.int 32) (.reg "%51"),
        .zext "%53" 32 64 (.reg "%52"),
        .gep "%54" (.int 8) (.reg "%0") (.reg "%53"),
        .load "%55" (.int 8) (.reg "%54") ],
    term := .switch (.int 8) (.reg "%55") "616"
      [(.int 8 0x7b#8, "56"), (.int 8 0x5b#8, "125"),
       (.int 8 0x22#8, "312")] }

/-- The pinned blocks, in the emission's order. -/
def delegateRowBlocks : List Block :=
  [blockDelegateEntry, blockDelegate36, blockDelegate46]

/-- The delegate walk's twelve parameters. -/
def delegateParams : List (String × Ty) :=
  [("%0", .ptr), ("%1", .ptr), ("%2", .int 64), ("%3", .ptr),
   ("%4", .int 64), ("%5", .ptr), ("%6", .int 64), ("%7", .ptr),
   ("%8", .int 64), ("%9", .ptr), ("%10", .ptr), ("%11", .ptr)]

/-! ### The parse correspondence

The literal AST above and the parsed 85,430-byte fixture are tied at elaboration
time: the parsed function is the pinned function, it has 220 blocks, its entry
block is the literal `blockDelegateEntry`, and each block the contract cites
parses to that same block.  The mutation inverts the entry's guard and checks
the equality notices, so the correspondence is not vacuous. -/

#guard decide (delegatePinnedFunction.map (fun f => f.blocks.length) = some 220)
#guard decide (delegatePinnedFunction.map
  (fun f => (f.name, f.retTy, f.params)) =
  some ("leanllvm_json_walk", .int 32, delegateParams))
#guard decide (delegatePinnedFunction.map
  (fun f => (f.blocks.head?).map (·.name)) = some (some delegateEntryLabel))
#guard decide (delegatePinnedFunction.map
  (fun f => delegateRowBlocks.all (fun b => decide (f.findBlock b.name = some b)))
  = some true)
#guard decide (delegatePinnedFunction.map
  (fun f => (f.findBlock "36").isSome && (f.findBlock "46").isSome) = some true)
#guard decide (blockDelegate46.instrs.take 3 |>.all (fun i => i.isPhi))

/- The contract is stated at `delegateFunction`; these two guards tie that
function to the pinned parse, so the `getD` fallback is not what the contract
names. -/
#guard decide (delegateFunction.blocks.length = 220)
#guard decide (delegateFunction.name = "leanllvm_json_walk" ∧
  delegateFunction.params = delegateParams)

/-- The fixture with the entry's guard inverted: the control. -/
def delegateControlFunction : Option Function := firstFunction delegateWalkSrcMutated

#guard decide (delegateControlFunction.map
  (fun f => decide ((f.findBlock delegateEntryLabel) = some blockDelegateEntry))
  ≠ some true)
#guard decide (delegateControlFunction.map (fun f => f.blocks.length) = some 220)

/-! ### The entry contract

The delegate walk's callee surface is the flat walk's: the lifetime markers
write nothing and `memset` writes its bytes, while the in-module `walk_body` and
`od_gap_recover` the fixture declares, and whatever the sink's direct calls
reach, answer through the selection below. -/

/-- The state the walk's entry block is run from: the twelve `walkArgs` cells,
with the `@.str` symbol's address consed ahead of them.  `EntryState` binds only
the parameters, and block `%28` stores the global `@.str` into the error record,
so at the bare `EntryState` that store reads no value and the entry block is
`ub`; the global's address is therefore part of the contract's premises. -/
def delegateWalkStartState {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) (next : Nat) (strA : Nat) : State :=
  { EntryState delegateFunction (walkArgs fr) mem next with
    env := ("@.str", .ptr strA) ::
      (EntryState delegateFunction (walkArgs fr) mem next).env }

/-- The helper selection the contract is stated at.  `walk_body` answers the
accepting status zero, and `od_gap_recover` — whose result the walk discards —
answers like every other callee; neither moves the memory.  The sink's writes
are inlined in the walk's own blocks, so no sink callee is reached through this
selection.  The helpers' own whole-function contracts replace it when the
cutpoint family discharges the axiom. -/
def delegateSub : Calls := fun _ _ mem next => some ⟨.int 32 0, mem, next⟩

/-- The delegate walk's call environment: the lifetime markers and `memset`
under `walkCalls`, and every other callee through `delegateSub`. -/
def delegateWalkCalls : Calls := walkCalls delegateSub

/-- The entry contract's control-step budget: the flat walk's
`dispatch_fuel_accept` shape, linear in the entry stream the walk consumes.
`kEntryPositions bs` is the staged entry array `WalkEntrySupply` carries. -/
def delegateWalkFuel (bs : List UInt8) : Nat :=
  16 * (2 * (kEntryPositions bs).length + 1) + 8

/-- A status word followed by a reason and an offset: the sixteen bytes of the
`loads_error` record the walk writes at its caller's `err`. -/
def refuseBytes (result reason offset : Nat) : List UInt8 :=
  natToBytes result 4 ++ natToBytes reason 4 ++ natToBytes offset 8

/-- The delegate walk's summary, the returning analogue of the flat walk's
`WalkSummary`: the state the run returns in, the status word it returns, the
packed words its sink wrote at the record buffer's base with their count, and
the refusal words it left at the caller's error record `fr.alloc + 104`.  The
record buffer and its count slot are the run's outputs — the buffer's address is
the caller's writer's first field, which the entry supply does not name — so
they are existentially bound. -/
structure DelegateWalkSummary (l : Limits) (bs : List UInt8)
    (fr : StageFrame l bs) (strA : Nat) (st : State) (ws : List UInt64)
    (status result reason offset : Nat) where
  s' : State
  hrun : runFuel delegateWalkCalls (delegateWalkFuel bs) delegateFunction
      (delegateWalkStartState fr st.mem st.next strA) =
    some (.ret (some (.int 32 (BitVec.ofNat 32 status))) s'.mem)
  hstatus : status < 5
  hsink : ∃ recA, RecordsAt s'.mem recA ws
  hcount : ∃ countA, readBytes s'.mem countA 8 = some (natToBytes ws.length 8)
  hrefuse : readBytes s'.mem (fr.alloc + 104) 16 = some (refuseBytes result reason offset)

/-- **The walk lane's entry contract.**  At the state the twelve `walkArgs` of a
`WalkEntrySupply` produce under the `@.str` binding's address `strA`, with the
document's bytes readable at `fr.data` and the caller's writer and limit words
readable, the delegate walk — run under `delegateWalkCalls` — returns a
`DelegateWalkSummary`: its status word (the `range(i32 0, 5)` model), the packed
words its sink wrote and their count, and the refusal words at the caller's
error record `fr.alloc + 104`, within `delegateWalkFuel bs` control steps.

The run starts at `delegateWalkStartState`, the entry environment with the
`@.str` address the entry block's store reads, and the three words the entry
block loads out of the caller's record are premises: the sink's first word (the
writer pointer) and the two limit words the walk frame carries.

This is stated, not proved: the body runs 220 blocks and calls `walk_body`, so
the entry-to-summary row is the walk lane's C6 obligation, and the cutpoint
family discharges it and removes this axiom.  The fixture pin above is its
evidence — the contract is stated at the function that committed text parses
to. -/
axiom delegateWalkEntry (l : Limits) (bs : List UInt8)
    (fr : StageFrame l bs) (st : State) (strA : Nat)
    (hEntry : WalkEntrySupply l bs fr st)
    (hdata : readBytes st.mem fr.data bs.length = some bs)
    (hreadTw : readBytes st.mem (fr.alloc + 216) 8 = some (natToBytes fr.tw 8))
    (hreadTokens : readBytes st.mem (fr.alloc + 96) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxTokens).toNat 8))
    (hreadDepth : readBytes st.mem (fr.alloc + 88) 8 =
      some (natToBytes (BitVec.ofNat 64 l.maxDepth).toNat 8)) :
    ∃ (ws : List UInt64) (status result reason offset : Nat),
      Nonempty (DelegateWalkSummary l bs fr strA st ws status result
        reason offset)

/-! ### Axiom report -/

/-- info: 'LeanLLVM.Refinement.JsonTapeDelegateWalkIR.delegateWalkEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 delegateWalkEntry] -/
#guard_msgs in
#print axioms delegateWalkEntry

end LeanLLVM.Refinement.JsonTapeDelegateWalkIR
