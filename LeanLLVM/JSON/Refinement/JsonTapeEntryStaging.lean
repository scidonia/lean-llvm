/-
The fast lane at the staging block loop: the adapter's producer call joined to
the staging rows, the four document shapes, the UTF-8 refusal, the `any_hi`
dispatch value and the walk's supply.

`@leanllvm_json_tape_flat` (`tape_flat.c`) is not captured as parsed IR.  The
adapter's body is: `@leanllvm_json_tape_native` calls `run_tape_entry`, whose
block 47 calls the producer symbol `%4` with eight arguments — the input past its
four-word header, the length, the three limits, the record buffer, the length
again as the capacity, and the output header.  The manifest resolves `%4` to the
`leanllvm_json_tape_flat` contract.  `fastArgs` and `fastStageFrame` name that
argument vector and the staging frame it describes, and every row below is
stated at the entry state those values initialise.

What is claimed:

* the exported wrapper's call, the adapter's producer call and the manifest
  substitution, as decidable facts about the pinned parsed bodies;
* the argument vector at the callee is the staging frame's, with the capacity
  argument equal to the document length and the inline-lane premise stated as
  `bs.length ≤ l.maxTokens`;
* for the empty, single-block, aligned multiblock and padded-tail shapes, the
  run from that entry reaches the empty tail at `pc = "117"` or the walk call at
  `pc = "120"` with the model's staged streams, escape count and walk argument
  cells, and, for the multiblock shapes, the block-loop invariant at every
  block index and the exact-count exit;
* the UTF-8 refusal word of the gate and the pinned UTF-8 unit's own body
  contract at the gate's window, `ungated := false`;
* the `any_hi` value the model stages and the dispatch flag it produces, equal
  to the compiled body scan's noncharacter report.

What is not claimed:

* no parsed-IR body for `@leanllvm_json_tape_flat`, and no equality between the
  staging fixture and the flat lane's text; the fixture is `@leanllvm_json_tape`'s
  gate and block loop, and the correspondence is the model's;
* no store text or width for the `any_hi` word (blocks 180-202 are outside the
  captured fixture); the value the store carries is the model's `Staged.hi`;
* no equality between the UTF-8 unit's verdict and the gate's `kUtf8Verdict`;
  the model's gate word and the unit's contract are stated separately;
* no walk execution: `WalkEntrySupply` is the callee's premises, and `WalkSim`
  at the walk's own entry is not stated here;
* no delegate branch (taken when the capacity or token bound is not met), no
  post-walk status packing, and no refinement to the reference parser.
-/
import LeanLLVM.JSON.Refinement.JsonTapeEntryIR
import LeanLLVM.JSON.Refinement.JsonTapeAbiIR
import LeanLLVM.JSON.Refinement.JsonTapeStagingIR
import LeanLLVM.JSON.Refinement.JsonUtf8Steps
import LeanLLVM.JSON.Refinement.JsonTapePolicyDispatch

namespace LeanLLVM.Refinement

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8Steps
open LeanLLVM.JSON.Refinement
open LeanLLVM.JSON.Refinement.TapeEntry
open LeanLLVM.Refinement.JsonUtf8IR

/-- The eight values the adapter passes to the producer symbol: the input data
past its header, the document length, the three limits, the record buffer, the
document length again as the capacity, and the output header. -/
def fastArgs (inPtr n maxInput maxDepth maxTokens recv out : Nat) : List Value :=
  [.ptr (inPtr + 24), .int 64 (BitVec.ofNat 64 n), .int 64 (BitVec.ofNat 64 maxInput),
   .int 64 (BitVec.ofNat 64 maxDepth), .int 64 (BitVec.ofNat 64 maxTokens), .ptr recv,
   .int 64 (BitVec.ofNat 64 n), .ptr out]

/-- The staging frame at the adapter's call: data is the input past its
four-word header, and the capacity argument is the document length. -/
def fastStageFrame (l : Limits) (bs : List UInt8) (inPtr recv out base alloc : Nat)
    (arena : StageArena bs base) : StageFrame l bs :=
  { data := inPtr + 24, recv := recv, cap := bs.length, out := out,
    base := base, alloc := alloc, arena := arena }

/-- What the staging run hands the walk: the staged streams, the escape count,
and the twelve argument cells the call site leaves in the caller's environment. -/
structure WalkEntrySupply (l : Limits) (bs : List UInt8) (fr : StageFrame l bs)
    (st : State) : Prop where
  staged : WalkStaged fr st.mem
  count : readBytes st.mem fr.xcount 8 = some (wordBytes 8 (kEscapePositions bs).length)
  data0 : lookupName st.env "%0" = some (.ptr fr.data)
  win : lookupName st.env "%70" = some (.ptr fr.arena.win)
  n : lookupName st.env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length))
  ep : lookupName st.env "%60" = some (.ptr fr.arena.ep)
  epLen : lookupName st.env "%111" =
    some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))
  xp : lookupName st.env "%64" = some (.ptr fr.arena.xp)
  scratch : lookupName st.env "%67" = some (.ptr fr.arena.scratch)
  scratchBytes : lookupName st.env "%47" =
    some (.int 64 (BitVec.ofNat 64 (bs.length + 64)))
  slot80 : lookupName st.env "%11" = some (.ptr (fr.alloc + 80))
  slot216 : lookupName st.env "%17" = some (.ptr (fr.alloc + 216))
  slot104 : lookupName st.env "%12" = some (.ptr (fr.alloc + 104))

theorem entryStaging_wrapper_step (calls : Calls)
    (v0 v1 v2 v3 : Value) (g : Nat) (mem : Mem) (a0 p : Nat) (mem' : Mem) (nxt : Nat)
    (hv0 : v0 ≠ .poison) (hv1 : v1 ≠ .poison) (hv2 : v2 ≠ .poison) (hv3 : v3 ≠ .poison)
    (hcall : calls "run_tape_entry" [v0, v1, v2, v3, .ptr g] mem a0 =
      some { ret := .ptr p, mem := mem', next := nxt }) :
    let s : State :=
      { EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0 with
        env := ("@leanllvm_json_tape_flat", .ptr g) ::
          (EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0).env }
    evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
        (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
        (Ty.ptr, .global "@leanllvm_json_tape_flat")] =
      some [v0, v1, v2, v3, .ptr g] ∧
    ∃ s' : State,
      LeanLLVM.step calls nativeEntryFunction s = .ret (some (.ptr p)) s' ∧
      s'.mem = mem' ∧ s'.next = nxt
  := by
  dsimp only
  let s : State :=
    { EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0 with
      env := ("@leanllvm_json_tape_flat", .ptr g) ::
        (EntryState nativeEntryFunction [v0, v1, v2, v3] mem a0).env }
  change (evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
        (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
        (Ty.ptr, .global "@leanllvm_json_tape_flat")] =
      some [v0, v1, v2, v3, .ptr g] ∧
    ∃ s' : State,
      LeanLLVM.step calls nativeEntryFunction s = .ret (some (.ptr p)) s' ∧
      s'.mem = mem' ∧ s'.next = nxt)
  have hl0 : lookupName s.env "%0" = some v0 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%0")]
    simp [lookupName, List.map, List.zipWith]
  have hl1 : lookupName s.env "%1" = some v1 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%1")]
    simp [lookupName, List.map, List.zipWith]
  have hl2 : lookupName s.env "%2" = some v2 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%2")]
    simp [lookupName, List.map, List.zipWith]
  have hl3 : lookupName s.env "%3" = some v3 := by
    simp only [s, EntryState, nativeEntryFunction, List.zip, List.zipWith, List.map,
      lookupName]
    rw [if_neg (by decide : "@leanllvm_json_tape_flat" ≠ "%3")]
    simp [lookupName, List.map, List.zipWith]
  have e0 : evalOperand s (.reg "%0") = some v0 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%0") (v := v0) hl0 (hv := hv0)
  have e1 : evalOperand s (.reg "%1") = some v1 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%1") (v := v1) hl1 (hv := hv1)
  have e2 : evalOperand s (.reg "%2") = some v2 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%2") (v := v2) hl2 (hv := hv2)
  have e3 : evalOperand s (.reg "%3") = some v3 :=
    LeanLLVM.evalOperand_reg_of (s := s) (n := "%3") (v := v3) hl3 (hv := hv3)
  have eg : evalOperand s (.global "@leanllvm_json_tape_flat") = some (.ptr g) := by
    simp [evalOperand, s, EntryState, nativeEntryFunction, List.map, List.zip, List.zipWith,
      lookupName]
  have hargs : evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
      (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
      (Ty.ptr, .global "@leanllvm_json_tape_flat")] = some [v0, v1, v2, v3, .ptr g] := by
    simp [evalOperands, e0, e1, e2, e3, eg]
  constructor
  · exact hargs
  · let s' : State := { s with env := ("%5", .ptr p) :: s.env, mem := mem', next := nxt }
    refine ⟨s', ?_, rfl, rfl⟩
    have hpc : s.pc = "entry" := by
      simp [s, EntryState, nativeEntryFunction, Function.entry?, List.head?, Option.map,
        Option.getD]
    have hsm : s.mem = mem := rfl
    have hsn : s.next = a0 := rfl
    have hc' : calls "run_tape_entry" [v0, v1, v2, v3, .ptr g] s.mem s.next =
        some { ret := .ptr p, mem := mem', next := nxt } := by
      rw [hsm, hsn]
      exact hcall
    let b : Block :=
      { name := "entry",
        instrs :=
          [Instr.call "%5" (Ty.ptr) "run_tape_entry"
             [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
              (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
              (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]],
        term := Term.ret (Ty.ptr) (some (Operand.reg "%5")) }
    have hfind : nativeEntryFunction.findBlock "entry" = some b := by
      simp [nativeEntryFunction, b, Function.findBlock, findBlockList]
    have hcode : denoteCode calls b.instrs s = some s' := by
      have hb : b.instrs =
          [Instr.call "%5" (Ty.ptr) "run_tape_entry"
             [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
              (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
              (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]] := rfl
      rw [hb, denoteCode_cons_of _ _ _ _ _
        (LeanLLVM.Refinement.BlockSemantics.evalInstr_call hargs hc')]
      rfl
    have hterm : execTerm s' b.term = .ret (some (.ptr p)) s' := by
      have h5 : evalOperand s' (.reg "%5") = some (.ptr p) :=
        LeanLLVM.evalOperand_reg_of (lookupName_cons_self "%5" (.ptr p) s.env)
      simp only [b, execTerm, h5]
    simp only [LeanLLVM.step, hpc, hfind, hcode, hterm]
set_option maxHeartbeats 8000000 in
theorem entryStaging_dispatch :
    nativeEntryFunction.blocks =
      [{ name := "entry",
         instrs :=
           [Instr.call "%5" (Ty.ptr) "run_tape_entry"
              [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
               (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
               (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]],
         term := Term.ret (Ty.ptr) (some (Operand.reg "%5")) }] ∧
    (abiBody.findBlock "47").map (fun b => b.instrs) = some abi47Instrs ∧
    Instr.call "%61" (Ty.int 64) "%4"
      [(Ty.ptr, Operand.reg "%48"), (Ty.int 64, Operand.reg "%22"),
       (Ty.int 64, Operand.reg "%1"), (Ty.int 64, Operand.reg "%2"),
       (Ty.int 64, Operand.reg "%3"), (Ty.ptr, Operand.reg "%60"),
       (Ty.int 64, Operand.reg "%22"), (Ty.ptr, Operand.reg "%6")] ∈ abi47Instrs ∧
    ("%4", .contract "leanllvm_json_tape_flat") ∈ releaseManifest.substitutions ∧
    releaseManifest.entryEdge = .parsed "entry" "run_tape_entry"
  := by
  decide

theorem entryStaging_frame (l : Limits) (bs : List UInt8) (inPtr recv out base alloc : Nat)
    (arena : StageArena bs base) (hmaxTokens : bs.length ≤ l.maxTokens) :
    StageFrame.args (fastStageFrame l bs inPtr recv out base alloc arena) =
      fastArgs inPtr bs.length l.maxInput l.maxDepth l.maxTokens recv out ∧
    (fastStageFrame l bs inPtr recv out base alloc arena).cap = bs.length ∧
    bs.length ≤ (fastStageFrame l bs inPtr recv out base alloc arena).cap ∧
    bs.length ≤ l.maxTokens
  := by
  exact ⟨rfl, rfl, Nat.le_refl _, hmaxTokens⟩

theorem entryStaging_empty (l : Limits) (bs : List UInt8) (s : Staged)
    (m : Mem) (inPtr recv out base alloc : Nat) (arena : StageArena bs base)
    (hIn : AbiInput m inPtr bs.length) (hmaxTokens : bs.length ≤ l.maxTokens)
    (hpre : StagePre (fastStageFrame l bs inPtr recv out base alloc arena) m)
    (hstage : stage l bs = .ok s) (hzero : bs.length = 0)
    (hbase0 : 0 < base) (halloc : alloc + 296 < 2 ^ 64)
    (hbase : base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls base arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs inPtr bs.length l.maxInput l.maxDepth l.maxTokens recv out) m alloc) st),
      p.length ≤ stageGateBudget + 2 ∧
      st.pc = "117" ∧
      readLanes32 st.mem arena.ep s.ep.length = some s.ep ∧
      readLanes32 st.mem arena.xp s.xp.length = some s.xp ∧
      readBytes st.mem alloc 8 = some (wordBytes 8 0) ∧
      blocksOf bs.length = 0 ∧
      bs.length ≤ hIn.capacity ∧
      readBytes m (inPtr + 24) bs.length = some bs
  := by
  obtain ⟨st, p, hlen, hpc, hep, hxp, hc⟩ :=
    staging_staged_empty l bs s hpre hstage hzero hbase0 halloc hbase
  refine ⟨st, p, hlen, hpc, hep, hxp, hc, ?_, hIn.cap_ge, hpre.1⟩
  rw [hzero]
  decide

theorem entryStaging_single (l : Limits) (bs : List UInt8) (s : Staged)
    (m : Mem) (inPtr recv out base alloc : Nat) (arena : StageArena bs base)
    (hIn : AbiInput m inPtr bs.length) (hmaxTokens : bs.length ≤ l.maxTokens)
    (hpre : StagePre (fastStageFrame l bs inPtr recv out base alloc arena) m)
    (hstage : stage l bs = .ok s) (hpos : 0 < bs.length) (hsingle : bs.length ≤ 64)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hbase0 : 0 < base) (halloc : alloc + 296 < 2 ^ 64)
    (hbase : base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls base arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs inPtr bs.length l.maxInput l.maxDepth l.maxTokens recv out) m alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      WalkEntrySupply l bs (fastStageFrame l bs inPtr recv out base alloc arena) st ∧
      blocksOf bs.length = 1 ∧
      bs.length ≤ hIn.capacity ∧
      readBytes m (inPtr + 24) bs.length = some bs
  := by
  obtain ⟨st, p, hlen, hpc, hwalk, h0, h70, h1, h60, h111, h64, hxc, h67, h47, h11,
    h17, h12⟩ :=
    staging_walk_supply l bs (base := base) (fastStageFrame l bs inPtr recv out base alloc arena) m
      hpre hn hpos hmax hmaxlt ⟨s, hstage⟩ hbase0 halloc hbase
  have hb1 : blocksOf bs.length = 1 := by
    unfold blocksOf
    apply Nat.div_eq_of_lt_le (k := 1)
    · omega
    · omega
  refine ⟨st, p, hlen, hpc, ⟨hwalk, hxc, h0, h70, h1, h60, h111, h64, h67, h47, h11,
    h17, h12⟩, hb1, hIn.cap_ge, hpre.1⟩

theorem entryStaging_blocks (l : Limits) (bs : List UInt8)
    (m : Mem) (inPtr recv out base alloc : Nat) (arena : StageArena bs base)
    (hIn : AbiInput m inPtr bs.length) (hmaxTokens : bs.length ≤ l.maxTokens)
    (hpre : StagePre (fastStageFrame l bs inPtr recv out base alloc arena) m)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hnotBom : ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF))
    (hbig : 64 < bs.length) (haligned : bs.length % 64 = 0)
    (hbase0 : 0 < base) (halloc : alloc + 296 < 2 ^ 64)
    (hbase : base + arenaBytes bs < 2 ^ 64) :
    ∃ (memg : Mem) (envg : Env)
      (pg : Path (stageCalls base arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs inPtr bs.length l.maxInput l.maxDepth l.maxTokens recv out) m alloc)
        { env := envg, mem := memg, next := alloc + 296, pc := "80", pre := some "73" }),
      pg.length ≤ stageGateBudget ∧
      StageGateHead bs (fastStageFrame l bs inPtr recv out base alloc arena) memg envg ∧
      (∀ i, 1 ≤ i → i ≤ blocksOf bs.length - 1 →
        ∃ (mem' : Mem) (env' : Env) (k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
          (p : Path (stageCalls base arena.win) tapeStagingFunction (fun _ => True)
            { env := envg, mem := memg, next := alloc + 296, pc := "80", pre := some "73" }
            { env := env', mem := mem', next := alloc + 296, pc := "80", pre := some "80" }),
          StageLoopInv bs arena (alloc + 120) (alloc + 192) (alloc + 208) alloc (alloc + 144)
            i k nxp quote prevS mem' env' ∧ p.length = i) ∧
      (∃ (mem' : Mem) (env' : Env)
        (p : Path (stageCalls base arena.win) tapeStagingFunction (fun _ => True)
          { env := envg, mem := memg, next := alloc + 296, pc := "80", pre := some "73" }
          { env := env', mem := mem', next := alloc + 296, pc := "120", pre := some "80" }),
        p.length = blocksOf bs.length ∧
        readLanes32 mem' arena.ep (kEntryPositions bs).length = some (kEntryPositions bs) ∧
        readLanes32 mem' arena.xp (kEscapePositions bs).length = some (kEscapePositions bs) ∧
        readBytes mem' alloc 8 = some (wordBytes 8 (kEscapePositions bs).length) ∧
        lookupName env' "%88" = some (.int 64 (kQuotePrefix bs (blocksOf bs.length))) ∧
        lookupName env' "%111" =
          some (.int 64 (BitVec.ofNat 64 (kEntryPositions bs).length))) ∧
      bs.length ≤ hIn.capacity ∧
      readBytes m (inPtr + 24) bs.length = some bs
  := by
  obtain ⟨memg, envg, hhead, pg, hpg⟩ :=
    stageGate_run_head (base := base) bs (fastStageFrame l bs inPtr recv out base alloc arena) m
      hpre hn (by omega) hmax hmaxlt hnotBom hbase0 halloc hbase
  have hsep := stageWalk_separated_of_pre bs (fastStageFrame l bs inPtr recv out base alloc arena)
    m hpre hbase0 hbase
  have hq2 : 1 < blocksOf bs.length := by
    have hb := JsonS1BlocksRefine.blocksOf_eq_div haligned
    have hdm := Nat.div_add_mod bs.length 64
    have hEq : bs.length = 64 * (bs.length / 64) := by omega
    have hq : 2 ≤ bs.length / 64 := by
      by_contra hlt
      have hle : bs.length / 64 ≤ 1 := by omega
      have hle64 : bs.length ≤ 64 := by
        calc bs.length = 64 * (bs.length / 64) := hEq
          _ ≤ 64 * 1 := Nat.mul_le_mul_left 64 hle
      omega
    rw [hb]
    omega
  have hloop := staging_loop_invariant bs (fastStageFrame l bs inPtr recv out base alloc arena).arena
    (fastStageFrame l bs inPtr recv out base alloc arena).carry
    (fastStageFrame l bs inPtr recv out base alloc arena).xcarry
    (fastStageFrame l bs inPtr recv out base alloc arena).entw
    (fastStageFrame l bs inPtr recv out base alloc arena).xcount
    (fastStageFrame l bs inPtr recv out base alloc arena).masks
    memg envg (alloc + 296) hq2 hhead.1 hn hsep
  refine ⟨memg, envg, pg, hpg, hhead, hloop.1, ?_, hIn.cap_ge, hpre.1⟩
  obtain ⟨mem', env', p, hlen, hr1, hr2, hc, hq, h111⟩ := hloop.2
  exact ⟨mem', env', p, hlen, hr1, hr2, hc, hq, h111⟩

theorem entryStaging_tail (l : Limits) (bs : List UInt8) (s : Staged)
    (m : Mem) (inPtr recv out base alloc : Nat) (arena : StageArena bs base)
    (hIn : AbiInput m inPtr bs.length) (hmaxTokens : bs.length ≤ l.maxTokens)
    (hpre : StagePre (fastStageFrame l bs inPtr recv out base alloc arena) m)
    (hstage : stage l bs = .ok s)
    (hbig : 64 < bs.length) (hpad : bs.length % 64 ≠ 0)
    (hn : bs.length ≤ 2 ^ 30 - 1) (hmax : bs.length ≤ l.maxInput)
    (hmaxlt : l.maxInput < 2 ^ 64)
    (hbase0 : 0 < base) (halloc : alloc + 296 < 2 ^ 64)
    (hbase : base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls base arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs inPtr bs.length l.maxInput l.maxDepth l.maxTokens recv out) m alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      WalkEntrySupply l bs (fastStageFrame l bs inPtr recv out base alloc arena) st ∧
      blocksOf bs.length = bs.length / 64 + 1 ∧
      bs.length ≤ hIn.capacity ∧
      readBytes m (inPtr + 24) bs.length = some bs
  := by
  obtain ⟨st, p, hlen, hpc, hwalk, h0, h70, h1, h60, h111, h64, hxc, h67, h47, h11,
    h17, h12⟩ :=
    staging_walk_supply l bs (base := base) (fastStageFrame l bs inPtr recv out base alloc arena) m
      hpre hn (by omega) hmax hmaxlt ⟨s, hstage⟩ hbase0 halloc hbase
  have hb : blocksOf bs.length = bs.length / 64 + 1 := by
    unfold blocksOf
    have hdm := Nat.div_add_mod bs.length 64
    have hrlt : bs.length % 64 < 64 := Nat.mod_lt _ (by decide)
    have hrpos : 0 < bs.length % 64 := Nat.pos_of_ne_zero hpad
    have heq : bs.length + 63 = 64 * (bs.length / 64 + 1) + (bs.length % 64 - 1) := by
      omega
    have hzero : (bs.length % 64 - 1) / 64 = 0 := Nat.div_eq_of_lt (by omega)
    rw [heq, Nat.mul_add_div (by decide : 0 < 64), hzero]
  refine ⟨st, p, hlen, hpc, ⟨hwalk, hxc, h0, h70, h1, h60, h111, h64, h67, h47, h11,
    h17, h12⟩, hb, hIn.cap_ge, hpre.1⟩

theorem entryStaging_utf8_refusal (l : Limits) (bs : LeanLLVM.JSON.Bytes)
    (mem : Mem) (b : Nat)
    (hnotlong : ¬ (bs.toList.length > l.maxInput ∨ bs.toList.length > 2 ^ 30 - 1))
    (hnotbom : ¬ (bs.toList.length ≥ 3 ∧ bs.toList[0]? = some 0xEF ∧
      bs.toList[1]? = some 0xBB ∧ bs.toList[2]? = some 0xBF))
    (hbad : kUtf8Verdict bs.toList = false)
    (hb : 3 ≤ b) (hlen : bs.length + 63 < 2 ^ 64) (haddr : bs.length < 2 ^ 63)
    (hread : readBytes mem (b - 3) (3 + 64 * ((bs.length + 63) / 64)) =
      some (utf8Window bs.toList bs.length ((bs.length + 63) / 64)))
    (hpos : 0 < bs.length) :
    stageGate l bs.toList =
      .error { status := statusInvalid, reason := rBadUtf8, offset := bs.toList.length } ∧
    ∃ (err' : Nat) (mem' : Mem),
      runFuel utf8Calls (fuelOf ((bs.length + 63) / 64)) utf8Function
        { (initState utf8Function [.ptr b, .int 64 bs.length, .int 32 0]) with mem := mem } =
        some (.ret (some (.int 64 err')) mem') ∧
      (err' = 0 ∨ err' = 1) ∧
      (err' = 0 ↔ utf8WinPrefix (utf8Window bs.toList bs.length ((bs.length + 63) / 64))) ∧
      mem' = mem
  := by
  have hbomF : (bs.toList.length ≥ 3 && bs.toList[0]? = some 0xEF &&
      bs.toList[1]? = some 0xBB && bs.toList[2]? = some 0xBF) = false := by
    cases hb' : (bs.toList.length ≥ 3 && bs.toList[0]? = some 0xEF &&
        bs.toList[1]? = some 0xBB && bs.toList[2]? = some 0xBF)
    · rfl
    · exfalso
      have hb := hb'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨h3, h0⟩, h1⟩, h2⟩ := hb
      exact hnotbom ⟨h3, h0, h1, h2⟩
  refine ⟨stageGate_badUtf8 l bs.toList hnotlong hbomF hbad, ?_⟩
  obtain ⟨err', mem', hrun, h01, hpre0, hmem⟩ :=
    utf8_stage_refines bs bs.length ((bs.length + 63) / 64) mem b false rfl rfl hb hlen haddr
      hread hpos
  exact ⟨err', mem', by simpa using hrun, h01, hpre0, hmem⟩

theorem entryStaging_anyHi (l : Limits) (bs : List UInt8) (s : Staged)
    (hstage : stage l bs = .ok s) :
    s.hi = anyHi bs ∧
    dispatchedHi bs = (s.hi && (twBodyScan bs).nonchar) ∧
    dispatchedHi bs = (anyHi bs && (kBodyScan bs false).reported.nonchar)
  := by
  have hs : s = { ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } := by
    have h' := hstage
    unfold stage at h'
    split at h'
    · cases h'
    · have hEq : ({ ep := entryPositions bs, xp := stagedEscapes bs, hi := anyHi bs } :
          Staged) = s := by
        simpa only [Except.ok.injEq] using h'
      exact hEq.symm
  refine ⟨?_, ?_, dispatchedHi_eq_kernel bs⟩
  · rw [hs]
  · rw [hs]
    rfl

theorem entryStaging_walk_supply (l : Limits) (bs : List UInt8) (s : Staged)
    {fr : StageFrame l bs} {mem : Mem}
    (hpre : StagePre fr mem) (hstage : stage l bs = .ok s)
    (hpos : 0 < bs.length) (hn : bs.length ≤ 2 ^ 30 - 1)
    (hmax : bs.length ≤ l.maxInput) (hmaxlt : l.maxInput < 2 ^ 64)
    (hbase0 : 0 < fr.base) (halloc : fr.alloc + 296 < 2 ^ 64)
    (hbase : fr.base + arenaBytes bs < 2 ^ 64) :
    ∃ (st : State)
      (p : Path (stageCalls fr.base fr.arena.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction fr.args mem fr.alloc) st),
      p.length ≤ stageGateBudget + blocksOf bs.length + 2 ∧
      st.pc = "120" ∧
      WalkEntrySupply l bs fr st ∧
      walkArgs fr =
        [.ptr fr.data, .ptr fr.arena.win, .int 64 (BitVec.ofNat 64 bs.length),
         .ptr fr.arena.ep, .int 64 (BitVec.ofNat 64 (kEntryPositions bs).length),
         .ptr fr.arena.xp, .int 64 (BitVec.ofNat 64 (kEscapePositions bs).length),
         .ptr fr.arena.scratch, .int 64 (BitVec.ofNat 64 (bs.length + 64)),
         .ptr (fr.alloc + 80), .ptr (fr.alloc + 216), .ptr (fr.alloc + 104)]
  := by
  obtain ⟨st, p, hlen, hpc, hwalk, h0, h70, h1, h60, h111, h64, hxc, h67, h47, h11,
    h17, h12⟩ :=
    staging_walk_supply l bs (base := fr.base) fr mem hpre hn hpos hmax hmaxlt ⟨s, hstage⟩
      hbase0 halloc hbase
  exact ⟨st, p, hlen, hpc,
    ⟨hwalk, hxc, h0, h70, h1, h60, h111, h64, h67, h47, h11, h17, h12⟩, rfl⟩



section Witnesses

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private def bytesFrom (a : Nat) (vs : List UInt8) : Mem :=
  (List.range vs.length).map (fun j => (a + j, vs.getD j 0))

private def zerosFrom (a n : Nat) : Mem :=
  (List.range n).map (fun j => (a + j, (0 : UInt8)))

private def abiHdr (n : Nat) : List UInt8 :=
  natToBytes 1 4 ++ natToBytes 0xF8000000 4 ++ natToBytes n 8 ++ natToBytes n 8

private def wMemOf (bs : List UInt8) : Mem :=
  bytesFrom 88 bs ++ bytesFrom 64 (abiHdr bs.length) ++
    zerosFrom 1024 (arenaBytes bs) ++ zerosFrom 4096 48 ++ zerosFrom 8192 8 ++
    zerosFrom 8312 24 ++ zerosFrom 8384 16

private def wBs3 : List UInt8 := [0x22, 0x41, 0x22]

private def wAr3 : StageArena wBs3 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFr3 : StageFrame Limits.default wBs3 :=
  fastStageFrame Limits.default wBs3 64 512 4096 1024 8192 wAr3

private def wMem3 : Mem := wMemOf wBs3

private def wStaged3 : Staged :=
  { ep := entryPositions wBs3, xp := stagedEscapes wBs3, hi := anyHi wBs3 }

private theorem wPre3 : StagePre wFr3 wMem3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · exact ⟨List.replicate (arenaBytes wBs3) 0, by decide⟩

private def wIn3 : AbiInput wMem3 64 3 := by
  refine ⟨wBs3, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem wStage3 : stage Limits.default wBs3 = .ok wStaged3 := by
  have hg : stageGate Limits.default wBs3 = .ok () := by decide
  unfold stage
  rw [hg]
  rfl

private def wBs0 : List UInt8 := []

private def wAr0 : StageArena wBs0 1024 :=
  { ep := 1024, xp := 1056, scratch := 1344, window := 1408, win := 1411,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFr0 : StageFrame Limits.default wBs0 :=
  fastStageFrame Limits.default wBs0 64 512 4096 1024 8192 wAr0

private def wMem0 : Mem := wMemOf wBs0

private def wStaged0 : Staged :=
  { ep := entryPositions wBs0, xp := stagedEscapes wBs0, hi := anyHi wBs0 }

private theorem wPre0 : StagePre wFr0 wMem0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · exact ⟨List.replicate (arenaBytes wBs0) 0, by decide⟩

private def wIn0 : AbiInput wMem0 64 0 := by
  refine ⟨[], 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem wStage0 : stage Limits.default wBs0 = .ok wStaged0 := by
  have hg : stageGate Limits.default wBs0 = .ok () := by decide
  unfold stage
  rw [hg]
  rfl

private def wBs6 : List UInt8 := List.replicate 65 0x41

private def wAr6 : StageArena wBs6 1024 :=
  { ep := 1024, xp := 1568, scratch := 2368, window := 2497, win := 2500,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFr6 : StageFrame Limits.default wBs6 :=
  fastStageFrame Limits.default wBs6 64 512 4096 1024 8192 wAr6

private def wMem6 : Mem := wMemOf wBs6

private def wStaged6 : Staged :=
  { ep := entryPositions wBs6, xp := stagedEscapes wBs6, hi := anyHi wBs6 }

private theorem wPre6 : StagePre wFr6 wMem6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · exact ⟨List.replicate (arenaBytes wBs6) 0, by decide⟩

private def wIn6 : AbiInput wMem6 64 65 := by
  refine ⟨wBs6, 65, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem wStage6 : stage Limits.default wBs6 = .ok wStaged6 := by
  have hg : stageGate Limits.default wBs6 = .ok () := by decide
  unfold stage
  rw [hg]
  rfl

private def wBs5 : List UInt8 := List.replicate 128 0x41

private def wAr5 : StageArena wBs5 1024 :=
  { ep := 1024, xp := 1568, scratch := 2368, window := 2560, win := 2563,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFr5 : StageFrame Limits.default wBs5 :=
  fastStageFrame Limits.default wBs5 64 512 4096 1024 8192 wAr5

private def wMem5 : Mem := wMemOf wBs5

private theorem wPre5 : StagePre wFr5 wMem5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · simp only [RegionsApart]; decide
  · exact ⟨List.replicate (arenaBytes wBs5) 0, by decide⟩

private def wIn5 : AbiInput wMem5 64 128 := by
  refine ⟨wBs5, 128, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def wUtf8 : LeanLLVM.JSON.Bytes :=
  LeanLLVM.JSON.ByteString.literal [0x22, 0xFF, 0x22]

private def wUtf8Mem : Mem :=
  bytesFrom 1923 (utf8Window [0x22, 0xFF, 0x22] 3 ((3 + 63) / 64))

private theorem wUtf8_toList : wUtf8.toList = [0x22, 0xFF, 0x22] := by
  simpa [wUtf8] using (LeanLLVM.JSON.ByteString.toList_literal [0x22, 0xFF, 0x22])

private theorem wUtf8_length : wUtf8.length = 3 := by
  simpa [wUtf8, LeanLLVM.JSON.ByteString.length_eq_size] using
    (LeanLLVM.JSON.ByteString.size_literal [0x22, 0xFF, 0x22])

private def wrapperCalls : Calls := fun callee args mem next =>
  if callee = "run_tape_entry" then
    some { ret := .ptr 0, mem := mem, next := next }
  else none

example :
    nativeEntryFunction.blocks =
      [{ name := "entry",
         instrs :=
           [Instr.call "%5" (Ty.ptr) "run_tape_entry"
              [(Ty.ptr, Operand.reg "%0"), (Ty.int 64, Operand.reg "%1"),
               (Ty.int 64, Operand.reg "%2"), (Ty.int 64, Operand.reg "%3"),
               (Ty.ptr, Operand.global "@leanllvm_json_tape_flat")]],
         term := Term.ret (Ty.ptr) (some (Operand.reg "%5")) }] ∧
    (abiBody.findBlock "47").map (fun b => b.instrs) = some abi47Instrs ∧
    Instr.call "%61" (Ty.int 64) "%4"
      [(Ty.ptr, Operand.reg "%48"), (Ty.int 64, Operand.reg "%22"),
       (Ty.int 64, Operand.reg "%1"), (Ty.int 64, Operand.reg "%2"),
       (Ty.int 64, Operand.reg "%3"), (Ty.ptr, Operand.reg "%60"),
       (Ty.int 64, Operand.reg "%22"), (Ty.ptr, Operand.reg "%6")] ∈ abi47Instrs ∧
    ("%4", .contract "leanllvm_json_tape_flat") ∈ releaseManifest.substitutions ∧
    releaseManifest.entryEdge = .parsed "entry" "run_tape_entry" :=
  entryStaging_dispatch

example :
    StageFrame.args wFr3 =
      fastArgs 64 wBs3.length Limits.default.maxInput Limits.default.maxDepth
        Limits.default.maxTokens 512 4096 ∧
    wFr3.cap = wBs3.length ∧
    wBs3.length ≤ wFr3.cap ∧
    wBs3.length ≤ Limits.default.maxTokens :=
  entryStaging_frame Limits.default wBs3 64 512 4096 1024 8192 wAr3 (by decide)

example :
    wStaged3.hi = anyHi wBs3 ∧
    dispatchedHi wBs3 = (wStaged3.hi && (twBodyScan wBs3).nonchar) ∧
    dispatchedHi wBs3 = (anyHi wBs3 && (kBodyScan wBs3 false).reported.nonchar) :=
  entryStaging_anyHi Limits.default wBs3 wStaged3 wStage3

example :
    stageGate Limits.default wUtf8.toList =
      .error { status := statusInvalid, reason := rBadUtf8, offset := wUtf8.toList.length } ∧
    ∃ (err' : Nat) (mem' : Mem),
      runFuel utf8Calls (fuelOf ((wUtf8.length + 63) / 64)) utf8Function
        { (initState utf8Function [.ptr 1926, .int 64 wUtf8.length, .int 32 0]) with
          mem := wUtf8Mem } =
        some (.ret (some (.int 64 err')) mem') ∧
      (err' = 0 ∨ err' = 1) ∧
      (err' = 0 ↔ utf8WinPrefix (utf8Window wUtf8.toList wUtf8.length
        ((wUtf8.length + 63) / 64))) ∧
      mem' = wUtf8Mem :=
  entryStaging_utf8_refusal Limits.default wUtf8 wUtf8Mem 1926
    (by rw [wUtf8_toList]; decide) (by rw [wUtf8_toList]; decide)
    (by rw [wUtf8_toList]; decide) (by decide)
    (by rw [wUtf8_length]; decide) (by rw [wUtf8_length]; decide)
    (by rw [wUtf8_toList, wUtf8_length]; decide)
    (by rw [wUtf8_length]; decide)



example :
    let s : State :=
      { EntryState nativeEntryFunction [.ptr 64, .int 64 3, .int 64 0, .int 64 0] [] 1 with
        env := ("@leanllvm_json_tape_flat", .ptr 1) ::
          (EntryState nativeEntryFunction [.ptr 64, .int 64 3, .int 64 0,
            .int 64 0] [] 1).env }
    evalOperands s [(Ty.ptr, .reg "%0"), (Ty.int 64, .reg "%1"),
        (Ty.int 64, .reg "%2"), (Ty.int 64, .reg "%3"),
        (Ty.ptr, .global "@leanllvm_json_tape_flat")] =
      some [.ptr 64, .int 64 3, .int 64 0, .int 64 0, .ptr 1] ∧
    ∃ s' : State,
      LeanLLVM.step wrapperCalls nativeEntryFunction s = .ret (some (.ptr 0)) s' ∧
      s'.mem = [] ∧ s'.next = 1 :=
  entryStaging_wrapper_step wrapperCalls (.ptr 64) (.int 64 3) (.int 64 0)
    (.int 64 0) 1 [] 1 0 [] 1 (by decide) (by decide) (by decide) (by decide) (by rfl)

example :
    ∃ (st : State)
      (p : Path (stageCalls 1024 wAr0.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs 64 wBs0.length Limits.default.maxInput Limits.default.maxDepth
            Limits.default.maxTokens 512 4096) wMem0 8192) st),
      p.length ≤ stageGateBudget + 2 ∧ st.pc = "117" ∧
      readLanes32 st.mem wAr0.ep wStaged0.ep.length = some wStaged0.ep ∧
      readLanes32 st.mem wAr0.xp wStaged0.xp.length = some wStaged0.xp ∧
      readBytes st.mem 8192 8 = some (wordBytes 8 0) ∧
      blocksOf wBs0.length = 0 ∧
      wBs0.length ≤ wIn0.capacity ∧
      readBytes wMem0 (64 + 24) wBs0.length = some wBs0 :=
  entryStaging_empty Limits.default wBs0 wStaged0 wMem0 64 512 4096 1024 8192 wAr0 wIn0
    (by decide) wPre0 wStage0 (by decide) (by decide) (by decide) (by decide)

example :
    ∃ (st : State)
      (p : Path (stageCalls 1024 wAr3.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs 64 wBs3.length Limits.default.maxInput Limits.default.maxDepth
            Limits.default.maxTokens 512 4096) wMem3 8192) st),
      p.length ≤ stageGateBudget + blocksOf wBs3.length + 2 ∧ st.pc = "120" ∧
      WalkEntrySupply Limits.default wBs3 wFr3 st ∧
      blocksOf wBs3.length = 1 ∧
      wBs3.length ≤ wIn3.capacity ∧
      readBytes wMem3 (64 + 24) wBs3.length = some wBs3 :=
  entryStaging_single Limits.default wBs3 wStaged3 wMem3 64 512 4096 1024 8192 wAr3
    wIn3 (by decide) wPre3 wStage3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example :
    ∃ (st : State)
      (p : Path (stageCalls 1024 wAr6.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs 64 wBs6.length Limits.default.maxInput Limits.default.maxDepth
            Limits.default.maxTokens 512 4096) wMem6 8192) st),
      p.length ≤ stageGateBudget + blocksOf wBs6.length + 2 ∧ st.pc = "120" ∧
      WalkEntrySupply Limits.default wBs6 wFr6 st ∧
      blocksOf wBs6.length = wBs6.length / 64 + 1 ∧
      wBs6.length ≤ wIn6.capacity ∧
      readBytes wMem6 (64 + 24) wBs6.length = some wBs6 :=
  entryStaging_tail Limits.default wBs6 wStaged6 wMem6 64 512 4096 1024 8192 wAr6
    wIn6 (by decide) wPre6 wStage6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example :
    ∃ (st : State)
      (p : Path (stageCalls 1024 wAr3.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction wFr3.args wMem3 8192) st),
      p.length ≤ stageGateBudget + blocksOf wBs3.length + 2 ∧ st.pc = "120" ∧
      WalkEntrySupply Limits.default wBs3 wFr3 st ∧
      walkArgs wFr3 =
        [.ptr wFr3.data, .ptr wFr3.arena.win, .int 64 (BitVec.ofNat 64 wBs3.length),
         .ptr wFr3.arena.ep, .int 64 (BitVec.ofNat 64 (kEntryPositions wBs3).length),
         .ptr wFr3.arena.xp, .int 64 (BitVec.ofNat 64 (kEscapePositions wBs3).length),
         .ptr wFr3.arena.scratch, .int 64 (BitVec.ofNat 64 (wBs3.length + 64)),
         .ptr (wFr3.alloc + 80), .ptr (wFr3.alloc + 216), .ptr (wFr3.alloc + 104)] :=
  entryStaging_walk_supply Limits.default wBs3 wStaged3 (fr := wFr3) (mem := wMem3)
    wPre3 wStage3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)


example :
    ∃ (memg : Mem) (envg : Env)
      (pg : Path (stageCalls 1024 wAr5.win) tapeStagingFunction (fun _ => True)
        (EntryState tapeStagingFunction
          (fastArgs 64 wBs5.length Limits.default.maxInput Limits.default.maxDepth
            Limits.default.maxTokens 512 4096) wMem5 8192)
        { env := envg, mem := memg, next := 8192 + 296, pc := "80", pre := some "73" }),
      pg.length ≤ stageGateBudget ∧
      StageGateHead wBs5 wFr5 memg envg ∧
      (∀ i, 1 ≤ i → i ≤ blocksOf wBs5.length - 1 →
        ∃ (mem' : Mem) (env' : Env) (k nxp : Nat) (quote : BitVec 64) (prevS : Bool)
          (q : Path (stageCalls 1024 wAr5.win) tapeStagingFunction (fun _ => True)
            { env := envg, mem := memg, next := 8192 + 296, pc := "80", pre := some "73" }
            { env := env', mem := mem', next := 8192 + 296, pc := "80", pre := some "80" }),
          StageLoopInv wBs5 wAr5 (8192 + 120) (8192 + 192) (8192 + 208) 8192 (8192 + 144)
            i k nxp quote prevS mem' env' ∧ q.length = i) ∧
      (∃ (mem' : Mem) (env' : Env)
        (q : Path (stageCalls 1024 wAr5.win) tapeStagingFunction (fun _ => True)
          { env := envg, mem := memg, next := 8192 + 296, pc := "80", pre := some "73" }
          { env := env', mem := mem', next := 8192 + 296, pc := "120", pre := some "80" }),
        q.length = blocksOf wBs5.length ∧
        readLanes32 mem' wAr5.ep (kEntryPositions wBs5).length = some (kEntryPositions wBs5) ∧
        readLanes32 mem' wAr5.xp (kEscapePositions wBs5).length = some (kEscapePositions wBs5) ∧
        readBytes mem' 8192 8 = some (wordBytes 8 (kEscapePositions wBs5).length) ∧
        lookupName env' "%88" = some (.int 64 (kQuotePrefix wBs5 (blocksOf wBs5.length))) ∧
        lookupName env' "%111" =
          some (.int 64 (BitVec.ofNat 64 (kEntryPositions wBs5).length))) ∧
      wBs5.length ≤ wIn5.capacity ∧
      readBytes wMem5 (64 + 24) wBs5.length = some wBs5 :=
  entryStaging_blocks Limits.default wBs5 wMem5 64 512 4096 1024 8192 wAr5 wIn5
    (by decide) wPre5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Witnesses

#print axioms entryStaging_wrapper_step
#print axioms entryStaging_dispatch
#print axioms entryStaging_frame
#print axioms entryStaging_empty
#print axioms entryStaging_single
#print axioms entryStaging_blocks
#print axioms entryStaging_tail
#print axioms entryStaging_utf8_refusal
#print axioms entryStaging_anyHi
#print axioms entryStaging_walk_supply

end LeanLLVM.Refinement
