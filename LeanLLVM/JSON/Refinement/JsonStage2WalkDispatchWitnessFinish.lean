import LeanLLVM.JSON.Refinement.JsonStage2WalkDispatchWitnessState
import LeanLLVM.JSON.Refinement.JsonStage2WalkFinal
import LeanLLVM.JSON.Refinement.JsonStage2WalkInduce

/-! # The `finish` alternative

`hlast_finish`'s terminal outcome: the dispatch consumed the
last entry and the merge at `cleanup478.i` selects the *terminal* index, `%k.2.i = %nep`.
The dispatch note's longest path is the twenty-two blocks from `while.body.i` to the merge,
and the refusal module's three instruments carry over unchanged — a named prefix per state,
peels stated in the form the elaborator reduces (`lookupName`, closed by `rfl`), and the
trace split into segments composed by `WalkSegment.trans`.

**What this file has so far.**  The path's empty-body blocks, whose step is one `br`: the
elaborator's `walkBrStep` gives the successor outright, and naming it costs only
`Ctrl.jump`'s injectivity.

**What the rest of the path owes, block by block.**  The pattern is the layer's where a
fact's producer is elsewhere (`walkIfThen_step`): the block's `denoteCode` is the caller's
hypothesis and the step names the successor.  Which core a block needs depends on whether
it touches memory, and on whether its call's result is a contract:

| block | core | the hypothesis it owes |
|---|---|---|
| `cond.true345.i` | `pureCore` (no store) | **the frame's entry-stream preservation at the cursor**; the lane read itself is the cheap half — `denoteCode_gep32_ofNat`, `denoteCode_load_i32` and `readLanes32_nth` give it outright |
| `if.end372.i` | store variant (`refusalStore`'s shape) | `denoteCode` **and** the frame for its store through `%end.i`; its `phi` over eight predecessors is `cleanup478_denote`'s sibling |
| `if.then413.i` | store variant + call | `denoteCode`, which consumes `s2_value_pos`'s contract at this call site, plus the frame for the `%kind404.i` store |
| `if.then425.i` | call consumer | **`od_scalar_value`'s contract at `(%c.i, %t352.i, %z)`**, then the frame for its writes |
| `if.then447.i` | call consumer | **`s2_after_value`'s contract** at the two stack pointers, then the scan's test |
| `if.end473.i` | `pureCore` (no store) | only `denoteCode`: `llvm.lifetime.end.p0` writes nothing, so `hmem` is `rfl` |
| `cleanup478.i` | `pureCore` (no store) | the two `phi`s' selection at `pre = some "if.end473.i"` — `cleanup478_denote` is exactly that, and `%cmp.i`'s bit picks `while.body.i` or `if.then485.i` |

Three of the seven therefore fit `pureCore`'s no-store shape and are one `denoteCode` away;
two need the store variant of the same pattern, where the frame is the extra obligation as it
was for `if.end59.i`'s nesting check; and two are *call* consumers, whose step is honest only
with the helper's contract named as its hypothesis — `s2_value_pos`, `od_scalar_value` and
`s2_after_value`, in the handoff's own names.

That is why this file is sized rather than finished: the refusal side is closed by
the witness modules, and `finish`'s remaining work is these seven blocks, four of which are
contract consumers rather than block arithmetic.-/

namespace LeanLLVM.Refinement
namespace WalkScope

open LeanLLVM
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonStage2IR

set_option autoImplicit false

/-- **`if.else387.i`'s target, named.**  An empty body and one `br`: the successor is the
state itself at `NodeBlock62`. -/
theorem walkIfElse387_at {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "if.else387.i") :
    ∃ (s' : State), WalkLink calls G C s { C with block := "NodeBlock62" } s' ∧
      s' = { s with pc := "NodeBlock62", pre := some s.pc } := by
  obtain ⟨s', hl⟩ := WalkLink.if_else387_i (calls := calls) G C s hInv hblock
  refine ⟨s', hl, ?_⟩
  have hfind : stage2Body.findBlock s.pc = some walkIf_else387_i := by
    rw [hInv.pc_eq, hblock]; exact walkIf_else387_i_find
  have hstep := walkBrStep (calls := calls) (s := s) (b := walkIf_else387_i)
    (dest := "NodeBlock62") hfind rfl rfl
  exact Ctrl.jump.inj ((WalkLink.step hl).symm.trans hstep)

/-- **`if.then403.i`'s target, named.**  An empty body and one `br`, at `if.then413.i`. -/
theorem walkIfThen403_at {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "if.then403.i") :
    ∃ (s' : State), WalkLink calls G C s { C with block := "if.then413.i" } s' ∧
      s' = { s with pc := "if.then413.i", pre := some s.pc } := by
  obtain ⟨s', hl⟩ := WalkLink.if_then403_i (calls := calls) G C s hInv hblock
  refine ⟨s', hl, ?_⟩
  have hfind : stage2Body.findBlock s.pc = some walkIf_then403_i := by
    rw [hInv.pc_eq, hblock]; exact walkIf_then403_i_find
  have hstep := walkBrStep (calls := calls) (s := s) (b := walkIf_then403_i)
    (dest := "if.then413.i") hfind rfl rfl
  exact Ctrl.jump.inj ((WalkLink.step hl).symm.trans hstep)

/-- **`if.then403.i`'s step as a segment.**  One link is `WalkSegment.of_link`'s count, so
the path's empty blocks enter the algebra with no extra machinery: the segment carries the
successor's carry, state and invariant, which is what a composition consumes. -/
theorem walkIfThen403_seg {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "if.then403.i") :
    ∃ (C' : WalkCarry G) (s' : State), WalkSegment calls G C s C' s' 1 ∧
      C' = { C with block := "if.then413.i" } ∧
      s' = { s with pc := "if.then413.i", pre := some s.pc } ∧
      WalkInv G C' s' := by
  obtain ⟨s', hl, hs'⟩ := walkIfThen403_at (calls := calls) G C s hInv hblock
  exact ⟨_, s', WalkSegment.of_link hl, rfl, hs', hl.inv'⟩

/-! ### The merge's other arm

`cleanup478_denote` states the merge at `k2 < nepv.toNat`, which is the *back edge*: the
`icmp .ult` is one, and the successor is `while.body.i`.  The `finish` outcome needs the
same phi selection with the test **false** — `k2 = nepv.toNat`, the terminal index — whose
successor is `if.then485.i`.  The lemma is restated here as the twin rather than changed,
because `WalkScope`'s form is the loop's and this one is the exit's: the two differ in the
bit and in nothing else. -/

/-- **The merge's `denoteCode` at the terminal index.**  The two `phi`s select the
dispatch's depth and index, and `%cmp.i` is zero because the index has reached the entry
count. -/
theorem cleanup478_denote_finish (calls : Calls) (s : State) (p : String)
    {spv k2 : Nat} {spOp kOp : Operand} {nepv : BitVec 64}
    (hpre : s.pre = some p)
    (hsp : phiIncoming p cleanupSpIncoming = some spOp)
    (hspv : evalOperand s spOp = some (.int 32 (BitVec.ofNat 32 spv)))
    (hk : phiIncoming p cleanupKIncoming = some kOp)
    (hkv : evalOperand s kOp = some (.int 64 (BitVec.ofNat 64 k2)))
    (hnep : lookupName s.env "%nep" = some (.int 64 nepv))
    (hterm : k2 = nepv.toNat) :
    denoteCode calls cleanup478Block.instrs s =
      some (((s.bind "%sp.i.1" (.int 32 (BitVec.ofNat 32 spv))).bind
        "%k.2.i" (.int 64 (BitVec.ofNat 64 k2))).bind
        "%cmp.i" (.int 1 (0 : BitVec 1))) := by
  have hk2lt : k2 < 2 ^ 64 := by
    rw [hterm]; exact nepv.isLt
  have hult : evalICmp .ult (BitVec.ofNat 64 k2) nepv = (0 : BitVec 1) := by
    have hge : ¬ ((BitVec.ofNat 64 k2).toNat < nepv.toNat) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2lt, hterm]
      omega
    have hfalse : BitVec.ult (BitVec.ofNat 64 k2) nepv = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hge ((BitVec.ult_iff_toNat_lt).1 h)
    rw [show evalICmp .ult (BitVec.ofNat 64 k2) nepv
          = BitVec.ofBool (BitVec.ult (BitVec.ofNat 64 k2) nepv) from rfl, hfalse]
    rfl
  have hsel : PhiSelects s p
      [{ dst := "%sp.i.1", ty := Ty.int 32, incoming := cleanupSpIncoming },
       { dst := "%k.2.i", ty := Ty.int 64, incoming := cleanupKIncoming }]
      [("%sp.i.1", .int 32 (BitVec.ofNat 32 spv)),
       ("%k.2.i", .int 64 (BitVec.ofNat 64 k2))] :=
    PhiSelects.cons hsp hspv (PhiSelects.cons hk hkv PhiSelects.nil)
  have hspecs : cleanup478Block.instrs =
      ([{ dst := "%sp.i.1", ty := Ty.int 32, incoming := cleanupSpIncoming },
        { dst := "%k.2.i", ty := Ty.int 64, incoming := cleanupKIncoming }].map
          PhiSpec.instr) ++
        [Instr.icmp "%cmp.i" IPred.ult 64 (Operand.reg "%k.2.i")
          (Operand.reg "%nep")] := by
    simp [cleanup478Block, PhiSpec.instr]
  rw [hspecs, denoteCode_phiRun (specs :=
      [{ dst := "%sp.i.1", ty := Ty.int 32, incoming := cleanupSpIncoming },
       { dst := "%k.2.i", ty := Ty.int 64, incoming := cleanupKIncoming }])
      (vs := [("%sp.i.1", .int 32 (BitVec.ofNat 32 spv)),
              ("%k.2.i", .int 64 (BitVec.ofNat 64 k2))])
      (rest := [Instr.icmp "%cmp.i" IPred.ult 64 (Operand.reg "%k.2.i")
        (Operand.reg "%nep")]) hpre hsel (by rfl)]
  rw [show s.bindAll [("%sp.i.1", .int 32 (BitVec.ofNat 32 spv)),
        ("%k.2.i", .int 64 (BitVec.ofNat 64 k2))] =
      stateAt (("%k.2.i", .int 64 (BitVec.ofNat 64 k2)) ::
        ("%sp.i.1", .int 32 (BitVec.ofNat 32 spv)) :: s.env) s from rfl]
  rw [denoteCode_icmp_ult_reg (x := BitVec.ofNat 64 k2) (y := nepv)
    calls _ s "%cmp.i" "%k.2.i" "%nep"
    (by simp only [lookupName_cons_self])
    (by
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
      exact hnep)
    []]
  rw [hult]
  rfl

end WalkScope

open LeanLLVM.Refinement.BlockEval

/-! ### The invariant, across a block change

`WalkInv` mentions the carry's `block` in exactly two fields — `pc_eq`, which says the
state is at it, and `blockLocal`, which is `WalkLocal` read at it.  Every other field is
about the index, the cursors, the two maps, the staging, the environment, the memory or
the geometry, and a `with` on `block` leaves all of those alone.  So a step that changes a
block and nothing else transports the invariant, with the two block-reading fields
re-supplied — which is the whole cost of a block change, and it is why a step into the
exit's blocks needs no field-by-field construction.

This belongs beside `WalkInv` in the invariant's own module; it is stated here because that
module is not this slice's to extend, and its consumers are the exit's steps, which are. -/

/-- **The invariant transports across a block change.**  `pc_eq` becomes the new state's
position and `blockLocal` the `WalkLocal` at the new block; every other field is the
invariant's own, because none of them reads `C.block`. -/
theorem WalkInv.reblock {m0 : Mem} {G : WalkGeom m0} {C : WalkCarry G} {s : State}
    {b : String} (h : WalkInv G C s) (hpc : s.pc = b)
    (hphase : walkEmitC C.block ≤ walkEmitC b)
    (hloc : WalkLocal { C with block := b } s) :
    WalkInv G { C with block := b } s where
  pc_eq := hpc
  blockIndex := h.blockIndex
  k_le := h.k_le
  events_le := by
    show C.events.length ≤ C.k + walkEmitC b
    have hev := h.events_le
    omega
  events_nep := h.events_nep
  evlen_eq := h.evlen_eq
  evBytes := h.evBytes
  alen_le_sum := h.alen_le_sum
  alen_ge := h.alen_ge
  spans_order := h.spans_order
  spans_inside := h.spans_inside
  spans_end := h.spans_end
  pending_at := h.pending_at
  pending_len := h.pending_len
  pending_cursor := h.pending_cursor
  eoff_le := h.eoff_le
  inner_cap := h.inner_cap
  depth_cap := h.depth_cap
  depth_reg := h.depth_reg
  sp_le_wlen := h.sp_le_wlen
  wlen_cap := h.wlen_cap
  tyBytes := h.tyBytes
  stBytes := h.stBytes
  ptrs := h.ptrs
  regs := h.regs
  iter := h.iter
  log_hash := h.log_hash
  log_len := h.log_len
  log_cap := h.log_cap
  log_alen := h.log_alen
  log_acap := h.log_acap
  log_base := h.log_base
  log_dst := h.log_dst
  owned := h.owned
  root_slot := h.root_slot
  next_ge := h.next_ge
  frame := h.frame
  inc_reg := h.inc_reg
  idx_reg := h.idx_reg
  blockLocal := hloc

/-- **A block change is free at a non-scan block**: `WalkLocal` there is `True`, so the
transport needs only the state's position. -/
theorem WalkInv.reblock_true {m0 : Mem} {G : WalkGeom m0} {C : WalkCarry G} {s : State}
    {b : String} (h : WalkInv G C s) (hpc : s.pc = b)
    (hphase : walkEmitC C.block ≤ walkEmitC b)
    (hloc : WalkLocal { C with block := b } s = True) :
    WalkInv G { C with block := b } s :=
  h.reblock hpc hphase (by rw [hloc]; trivial)



/-- **The invariant transports across a bind whose name no field reads.**  The `WalkInv`
fields read four registers and the two carriers: `%k.0.i249` (the block index),
`%sp.i.0248` (the depth), `%7`/`%8` (the lane and the byte), the six pointer names, and
`walkStaticNames` — and `blockLocal` is `WalkLocal`, whose reads are the block's own.  A
bind at a name outside that set leaves every field alone, so the transport is the three
carrier lemmas plus a field copy — which is what `pureCore` assembles inline at each use.

`reblock`'s companion: a step that prepends cells *and* changes block uses both, bind
first and block second. -/
theorem WalkInv.bind {m0 : Mem} {G : WalkGeom m0} {C : WalkCarry G} {s : State}
    {d : String} {v : Value} (h : WalkInv G C s)
    (hst : walkFreshName d) (hki : d ≠ "%k.0.i249") (hspp : d ≠ "%sp.i.0248")
    (h3 : d ≠ "%3") (h5 : d ≠ "%5") (hk11 : d ≠ "%k11.i") (hct : d ≠ "%ctype.i")
    (hcs : d ≠ "%cst.i") (hhash : d ≠ "%hash1.i.i") (h7 : d ≠ "%7") (h8 : d ≠ "%8")
    (hloc : WalkLocal C (s.bind d v)) :
    WalkInv G C (s.bind d v) where
  pc_eq := h.pc_eq
  blockIndex := by
    simp only [State.bind, lookupName_cons_ne _ _ hki]
    exact h.blockIndex
  k_le := h.k_le
  events_le := h.events_le
  events_nep := h.events_nep
  evlen_eq := h.evlen_eq
  evBytes := h.evBytes
  alen_le_sum := h.alen_le_sum
  alen_ge := h.alen_ge
  spans_order := h.spans_order
  spans_inside := h.spans_inside
  spans_end := h.spans_end
  pending_at := h.pending_at
  pending_len := h.pending_len
  pending_cursor := h.pending_cursor
  eoff_le := h.eoff_le
  inner_cap := h.inner_cap
  depth_cap := h.depth_cap
  depth_reg := by
    simp only [State.bind, lookupName_cons_ne _ _ hspp]
    exact h.depth_reg
  sp_le_wlen := h.sp_le_wlen
  wlen_cap := h.wlen_cap
  tyBytes := h.tyBytes
  stBytes := h.stBytes
  ptrs := h.ptrs.bind h3 h5 hk11 hct hcs hhash
  regs := h.regs.bind hst.1
  iter := h.iter.bind ⟨h7, h8, hst.2.2.1⟩
  log_hash := h.log_hash
  log_len := h.log_len
  log_cap := h.log_cap
  log_alen := h.log_alen
  log_acap := h.log_acap
  log_base := h.log_base
  log_dst := h.log_dst
  owned := h.owned
  root_slot := h.root_slot
  next_ge := h.next_ge
  frame := h.frame
  inc_reg := by
    simp only [State.bind, lookupName_cons_ne _ _ hst.2.1]
    exact h.inc_reg
  idx_reg := by
    simp only [State.bind, lookupName_cons_ne _ _ hst.2.2.2]
    exact h.idx_reg
  blockLocal := hloc

/-- **The invariant transports across a cell list and a block change at once.**  The state
this produces — `cells cs`'s environment at the block `b` and the given predecessor — is the
one a `denoteCode`'s successor has, so a step is `bindAt` and nothing else.

The fused form is necessary rather than convenient: `bind` pins the *source's* `pc`, so a
chain of `bind`s cannot reach a successor whose position the term's own `br`/`condbr`
chooses.  Two facts make the fusion cheap — **no `WalkInv` field reads `pre`**, and `pc` is
read by `pc_eq` alone — so the whole content is the environment change: one field copy for
the two registers that read it (`%k.0.i249`, `%sp.i.0248`) and the three carriers, whose
side conditions are `WalkLink.refusalStore`'s list. -/
theorem WalkInv.bindAt {m0 : Mem} {G : WalkGeom m0} {C : WalkCarry G} {s : State}
    {b : String} {cs : List (String × Value)} {pr : Option String}
    (h : WalkInv G C s)
    (hfree : ∀ n ∈ cs.map (·.1), n ∉ walkCarriedNames)
    (hki : ∀ n ∈ cs.map (·.1), n ≠ "%k.0.i249")
    (hspp : ∀ n ∈ cs.map (·.1), n ≠ "%sp.i.0248")
    (hptr : ∀ c ∈ cs, c.1 ≠ "%3" ∧ c.1 ≠ "%5" ∧ c.1 ≠ "%k11.i" ∧ c.1 ≠ "%ctype.i"
      ∧ c.1 ≠ "%cst.i" ∧ c.1 ≠ "%hash1.i.i")
    (hphase : walkEmitC C.block ≤ walkEmitC b)
    (hloc : WalkLocal { C with block := b } { s with env := cells cs s.env, pc := b, pre := pr }) :
    WalkInv G { C with block := b } { s with env := cells cs s.env, pc := b, pre := pr } where
  pc_eq := rfl
  blockIndex := by
    rw [lookupName_cells_of_notin cs "%k.0.i249" s.env
      (fun hin => hki "%k.0.i249" hin rfl)]
    exact h.blockIndex
  k_le := h.k_le
  events_le := by
    show C.events.length ≤ C.k + walkEmitC b
    have hev := h.events_le
    omega
  events_nep := h.events_nep
  evlen_eq := h.evlen_eq
  evBytes := h.evBytes
  alen_le_sum := h.alen_le_sum
  alen_ge := h.alen_ge
  spans_order := h.spans_order
  spans_inside := h.spans_inside
  spans_end := h.spans_end
  pending_at := h.pending_at
  pending_len := h.pending_len
  pending_cursor := h.pending_cursor
  eoff_le := h.eoff_le
  inner_cap := h.inner_cap
  depth_cap := h.depth_cap
  depth_reg := by
    rw [lookupName_cells_of_notin cs "%sp.i.0248" s.env
      (fun hin => hspp "%sp.i.0248" hin rfl)]
    exact h.depth_reg
  sp_le_wlen := h.sp_le_wlen
  wlen_cap := h.wlen_cap
  tyBytes := h.tyBytes
  stBytes := h.stBytes
  ptrs := h.ptrs.cells_of cs hptr
  regs := h.regs.cells_of cs (fun n hn => by
    have hc : n ∉ walkCarriedNames := hfree n hn
    simp only [walkCarriedNames, List.mem_cons, not_or] at hc
    exact hc.2.2.2.2.2)
  iter := by
    have hgo : ∀ (l : List (String × Value)),
        (∀ n ∈ l.map (·.1), n ∉ walkCarriedNames) → WalkIter G C.k (cells l s.env) := by
      intro l
      induction l with
      | nil => intro _; exact h.iter
      | cons c cs ih =>
          intro hcl
          have hc : c.1 ∉ walkCarriedNames := hcl c.1 (by simp)
          simp only [walkCarriedNames, List.mem_cons, not_or] at hc
          exact WalkIter.bind
            (ih (fun n hn => hcl n (by simp [hn]))) ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    exact hgo cs hfree
  inc_reg := by
    rw [lookupName_cells_of_notin cs "%inc.i" s.env
      (fun hin => hfree "%inc.i" hin (by simp [walkCarriedNames]))]
    exact h.inc_reg
  idx_reg := by
    rw [lookupName_cells_of_notin cs "%idxprom.i" s.env
      (fun hin => hfree "%idxprom.i" hin (by simp [walkCarriedNames]))]
    exact h.idx_reg
  log_hash := h.log_hash
  log_len := h.log_len
  log_cap := h.log_cap
  log_alen := h.log_alen
  log_acap := h.log_acap
  log_base := h.log_base
  log_dst := h.log_dst
  owned := h.owned
  root_slot := h.root_slot
  next_ge := h.next_ge
  frame := h.frame
  blockLocal := hloc

end LeanLLVM.Refinement


namespace LeanLLVM.Refinement
namespace WalkScope

open LeanLLVM
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonStage2IR

set_option autoImplicit false

/-- **The merge's step at the terminal index.**  The dispatch has consumed the last entry,
so `cleanup478.i`'s test is zero and the run takes the *exit* arm: one control step to
`if.then485.i`, the three cells the merge binds in the environment, and `WalkInv` at the
exit's block — which is `WalkDispatchOutcome.finish`'s `Cd`/`sd` pair.

The invariant comes from `bindAt` (cells plus block, one copy) rather than from a
field-by-field assembly: the merge binds three names no invariant field reads, so the
transport is exactly the one the transport lemmas state. -/
theorem walkFinishMerge_at {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "cleanup478.i")
    {p : String} {spv k2 : Nat} {spOp kOp : Operand} {nepv : BitVec 64}
    (hpre : s.pre = some p)
    (hsp : phiIncoming p cleanupSpIncoming = some spOp)
    (hspv : evalOperand s spOp = some (.int 32 (BitVec.ofNat 32 spv)))
    (hk : phiIncoming p cleanupKIncoming = some kOp)
    (hkv : evalOperand s kOp = some (.int 64 (BitVec.ofNat 64 k2)))
    (hnep : lookupName s.env "%nep" = some (.int 64 nepv))
    (hterm : k2 = nepv.toNat) :
    ∃ (e : State), step calls stage2Body s = .jump e ∧
      WalkInv G { C with block := "if.then485.i" } e ∧
      e = { s with
        env := (cells [("%cmp.i", .int 1 (0 : BitVec 1)),
          ("%k.2.i", .int 64 (BitVec.ofNat 64 k2)),
          ("%sp.i.1", .int 32 (BitVec.ofNat 32 spv))] s.env)
        pc := "if.then485.i"
        pre := some "cleanup478.i" } := by
  have hpc : s.pc = "cleanup478.i" := by rw [hInv.pc_eq, hblock]
  have hden := cleanup478_denote_finish calls s p hpre hsp hspv hk hkv hnep hterm
  have hfind : stage2Body.findBlock s.pc = some cleanup478Block := by
    rw [hpc]; exact cleanup478_find
  have hterm' : cleanup478Block.term =
      Term.condbr (.reg "%cmp.i") "while.body.i" "if.then485.i" := rfl
  let cs : List (String × Value) :=
    [("%cmp.i", .int 1 (0 : BitVec 1)),
     ("%k.2.i", .int 64 (BitVec.ofNat 64 k2)),
     ("%sp.i.1", .int 32 (BitVec.ofNat 32 spv))]
  let e : State :=
    { s with
      env := (cells cs s.env)
      pc := "if.then485.i"
      pre := some "cleanup478.i" }
  have hstep : step calls stage2Body s = .jump e := by
    simp only [LeanLLVM.step, hfind, hden, hterm']
    rw [walkExecTerm_condbr (d := "%cmp.i") (tl := "while.body.i") (fl := "if.then485.i")
      (bit := (0 : BitVec 1)) (by simp only [State.bind]; simp [lookupName])]
    dsimp only [e, cs, State.bind]
    rw [hpc]
    rfl
  refine ⟨e, hstep, ?_, rfl⟩
  refine hInv.bindAt (b := "if.then485.i") (cs := cs) (pr := some "cleanup478.i")
    ?_ ?_ ?_ (fun c hc => ?_) ?_
    (hphase := by
      have hone := walkEmitC_le_one C.block
      have hj : walkEmitC "if.then485.i" = 1 := walkEmitC_of_contains (by decide)
      omega)
  · intro n hn
    simp only [cs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    rcases hn with h | h | h <;> (rw [h]; decide)
  · intro n hn
    simp only [cs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    rcases hn with h | h | h <;> (rw [h]; decide)
  · intro n hn
    simp only [cs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    rcases hn with h | h | h <;> (rw [h]; decide)
  · have hkey : c.1 ∈ ["%cmp.i", "%k.2.i", "%sp.i.1"] := by
      simpa [cs] using List.mem_map_of_mem (f := (·.1)) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkey
    rcases hkey with h | h | h <;> (rw [h]; decide)
  · simp [WalkLocal]


/-! ### The last block before the merge

`if.end473.i` is a lifetime marker and a `br cleanup478.i`: the marker writes nothing
(`walkDenoteCode_lifetimeEnd`), so the step is the state itself at the merge, and it is the
only block on the path to `cleanup478.i` that needs no contract — the four before it are the
number path's. -/

/-- `if.end473.i`: the token record's lifetime marker, then the merge. -/
def walkIf_end473_i : Block :=
  { name := "if.end473.i",
    instrs := [Instr.callVoid "llvm.lifetime.end.p0"
      [(Ty.int 64, Operand.imm (.int 64 (BitVec.ofNat 64 24))),
       (Ty.ptr, Operand.reg "%t352.i")]],
    term := Term.br "cleanup478.i" }

theorem walkIf_end473_i_find : stage2Body.findBlock "if.end473.i" = some walkIf_end473_i := by
  simp [stage2Body, Function.findBlock, findBlockList, walkIf_end473_i]

/-- **`if.end473.i`'s target, named.**  The marker leaves the state, and the `br` moves it
to the merge. -/
theorem walkIfEnd473_at {sub : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "if.end473.i")
    {tok : Nat} (htok : lookupName s.env "%t352.i" = some (.ptr tok)) :
    ∃ (s' : State), WalkLink (stage2Calls sub) G C s { C with block := "cleanup478.i" } s' ∧
      s' = { s with pc := "cleanup478.i", pre := some s.pc } := by
  have hden : denoteCode (stage2Calls sub) walkIf_end473_i.instrs s = some s := by
    rw [show walkIf_end473_i.instrs = [Instr.callVoid "llvm.lifetime.end.p0"
        [(Ty.int 64, Operand.imm (.int 64 (BitVec.ofNat 64 24))),
         (Ty.ptr, Operand.reg "%t352.i")]] from rfl, ← stateAt_self s,
      walkDenoteCode_lifetimeEnd (sub := sub) s.env s htok []]
    rfl
  have hfind : stage2Body.findBlock C.block = some walkIf_end473_i := by
    rw [hblock]; exact walkIf_end473_i_find
  obtain ⟨s', hl⟩ := WalkLink.pureJumpCore (calls := stage2Calls sub) G C s hInv hfind hden
    (by unfold walkCarried; decide) rfl rfl rfl (t := "cleanup478.i") rfl (by simp [WalkLocal])
    (hne := by rw [hblock]; decide)
  refine ⟨s', hl, ?_⟩
  have hstep : step (stage2Calls sub) stage2Body s =
      Ctrl.jump { s with pc := "cleanup478.i", pre := some s.pc } := by
    simp only [LeanLLVM.step, hInv.pc_eq, hfind, hden]
    dsimp only [walkIf_end473_i, execTerm]
    rw [← hInv.pc_eq]
  exact Ctrl.jump.inj ((WalkLink.step hl).symm.trans hstep)


/-! ### The entry stream's lane

`cond.true345.i` reads the entry stream's `%inc.i`-th lane and zero-extends it into
`%conv347.i`: three instructions, and only one non-arithmetic fact — that the stream at
`s.mem` is the geometry's at `G.ep`.  That fact is the frame's, so it is the step's
hypothesis (`hframe`) and not a re-derivation here: **the arithmetic is free, the fact that
the memory is the geometry's is the price**, and a block says what it assumes. -/

/-- **`cond.true345.i`'s target, named.**  The lane's three cells, at `cond.end349.i`.
`hframe` is the frame's entry-stream preservation at the cursor — the one fact whose
producer is elsewhere.

Two details of the chain are worth stating because neither is arithmetic:

* the `zext`'s cell is `ofNat 64 (ofNat 32 q).toNat`, not `ofNat 64 q`: `denoteCode_zext`
  binds the *narrow* value's `toNat`, so a statement with `q` at 64 bits differs from the
  run in exactly that cell and the closing `rfl` fails there and nowhere else;
* `hv` needs `BitVec.toNat_ofNat` before `Nat.mod_eq_of_lt`: the target is
  `(BitVec.ofNat 32 q).toNat`, which is not yet spelled `q % 2 ^ 32`.

The successor is a `let` and both sides go through `dsimp only [e, stateAt, …]`: the
`denoteCode` rewrite leaves `(stateAt (cells …) s).env` on one side and the definition has
`(cells … s.env)` on the other, and reducing the projection is what makes them one term. -/
theorem walkCondTrue345_at {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "cond.true345.i")
    {i q : Nat}
    (h5 : lookupName s.env "%5" = some (.ptr G.ep))
    (hi : lookupName s.env "%inc.i" = some (.int 64 (BitVec.ofNat 64 i)))
    (hi63 : i < 2 ^ 63)
    (hq32 : q < 2 ^ 32)
    (hframe : readBytes s.mem (G.ep + i * 4) 4 = some (natToBytes q 4)) :
    ∃ (s' : State), WalkLink calls G C s { C with block := "cond.end349.i" } s' ∧
      s' = { s with
        env := cells [("%conv347.i", .int 64 (BitVec.ofNat 64 (BitVec.ofNat 32 q).toNat)),
          ("%34", .int 32 (BitVec.ofNat 32 q)),
          ("%arrayidx346.i", .ptr (G.ep + i * 4))] s.env
        pc := "cond.end349.i"
        pre := some s.pc } := by
  have hv : readBytes s.mem (G.ep + i * 4) 4 =
      some (natToBytes (BitVec.ofNat 32 q).toNat 4) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq32]; exact hframe
  have hden : denoteCode calls walkCond_true345_i.instrs s =
      some (stateAt (cells [("%conv347.i", .int 64 (BitVec.ofNat 64 (BitVec.ofNat 32 q).toNat)),
        ("%34", .int 32 (BitVec.ofNat 32 q)),
        ("%arrayidx346.i", .ptr (G.ep + i * 4))] s.env) s) := by
    rw [show walkCond_true345_i.instrs = [
        Instr.gep "%arrayidx346.i" (.int 32) (.reg "%5") (.reg "%inc.i"),
        Instr.load "%34" (.int 32) (.reg "%arrayidx346.i"),
        Instr.zext "%conv347.i" 32 64 (.reg "%34")] from rfl, ← stateAt_self s]
    rw [denoteCode_gep32_ofNat (calls := calls) (env := s.env) (s := s)
      (d := "%arrayidx346.i") (base := "%5") (off := "%inc.i") (a := G.ep) (j := i)
      h5 hi hi63 [Instr.load "%34" (.int 32) (.reg "%arrayidx346.i"),
        Instr.zext "%conv347.i" 32 64 (.reg "%34")]]
    rw [JsonScanLane.denoteCode_load_i32 (calls := calls)
      (env := ("%arrayidx346.i", .ptr (G.ep + i * 4)) :: s.env) (s := s) (d := "%34")
      (p := "%arrayidx346.i") (a := G.ep + i * 4) (v := BitVec.ofNat 32 q)
      (by simp [lookupName]) hv [Instr.zext "%conv347.i" 32 64 (.reg "%34")]]
    rw [denoteCode_zext (calls := calls)
      (env := ("%34", .int 32 (BitVec.ofNat 32 q)) ::
        ("%arrayidx346.i", .ptr (G.ep + i * 4)) :: s.env)
      (s := s) (d := "%conv347.i") (v := "%34") (wIn := 32) (wOut := 64)
      (x := BitVec.ofNat 32 q) (by simp [lookupName])]
    rfl
  have hfind : stage2Body.findBlock C.block = some walkCond_true345_i := by
    rw [hblock]; exact walkCond_true345_i_find
  obtain ⟨s', hl⟩ := WalkLink.pureJumpCore (calls := calls) G C s hInv hfind hden
    (by unfold walkCarried; decide) rfl rfl rfl (t := "cond.end349.i") rfl
    (by simp [WalkLocal]) (hne := by rw [hblock]; decide)
  let e : State :=
    { s with
      env := (cells [("%conv347.i", .int 64 (BitVec.ofNat 64 (BitVec.ofNat 32 q).toNat)),
        ("%34", .int 32 (BitVec.ofNat 32 q)),
        ("%arrayidx346.i", .ptr (G.ep + i * 4))] s.env)
      pc := "cond.end349.i"
      pre := some s.pc }
  refine ⟨s', hl, ?_⟩
  have hstep : step calls stage2Body s = Ctrl.jump e := by
    simp only [LeanLLVM.step, hInv.pc_eq, hfind, hden]
    dsimp only [e, stateAt, walkCond_true345_i, execTerm]
  exact Ctrl.jump.inj ((WalkLink.step hl).symm.trans hstep)


/-! ### Chaining where no successor needs a name

`if.end372.i` is the block that needs no `_at`: its successors read `%8` — which the
invariant carries in its own form — and the `or` bit, which the term consumed.  So the path
composes over `WalkLink`s and each link takes the *previous link's* `inv'`, never a named
state.  This is the first piece of the path to the merge, and it records the criterion: a
named successor is needed exactly where a later block reads a cell the run itself binds.

The `denoteCode` is not re-derived here.  An attempt to state it (with the successor named)
failed at the `denoteCode_phiRun` call: its `specs := [{ dst := … }]` argument could not
elaborate the record literal — *"invalid `{…}` notation, structure type expected"* — under
two spellings, while `cleanup478_denote`'s identical construct works.  The difference is the
`rw`'s context rather than the syntax, and re-deriving is unnecessary: the layer's link
already carries the chain. -/

/-- **`if.end372.i`'s else arm and `if.else387.i`**, as one chain: the block's decision (its
`or` bit clear), then the empty body's `br`. -/
theorem end372_else_chain {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "if.end372.i")
    {p : String} {op : Operand} {e : BitVec 64} {b8 : BitVec 8}
    (hpre : s.pre = some p)
    (hin : phiIncoming p
      [("cond.end349.i", (Operand.reg "%idxprom.i")),
       ("while.body370.i", (Operand.reg "%cond350.i")),
       ("LeafBlock43", (Operand.reg "%ee.0.i238")),
       ("LeafBlock46", (Operand.reg "%ee.0.i238")),
       ("LeafBlock48", (Operand.reg "%ee.0.i238")),
       ("LeafBlock33", (Operand.reg "%cond350.i")),
       ("LeafBlock35", (Operand.reg "%cond350.i")),
       ("LeafBlock37", (Operand.reg "%cond350.i"))] = some op)
    (hv : evalOperand s op = some (.int 64 e))
    (hend : lookupName s.env "%end.i" = some (.ptr (C.stage.tok + 8)))
    (h8 : lookupName s.env "%8" = some (.int 8 b8))
    (hbit : (evalICmp .eq b8 (BitVec.ofNat 8 45) |||
      evalICmp .ult (b8 + BitVec.ofNat 8 208) (BitVec.ofNat 8 10)) = 0) :
    ∃ (s₂ : State), WalkChain calls G C s
      { C with block := "NodeBlock62" } s₂ := by
  obtain ⟨s₁, hl₁⟩ := WalkLink.if_end372_i (calls := calls) G C s hInv hblock hpre hin hv hend
    h8
  have hcarry : { C with block := (if (evalICmp .eq b8 (BitVec.ofNat 8 45) |||
        evalICmp .ult (b8 + BitVec.ofNat 8 208) (BitVec.ofNat 8 10)) = 1 then
        "if.then413.i" else "if.else387.i") } = { C with block := "if.else387.i" } := by
    rw [hbit]; rfl
  rw [hcarry] at hl₁
  obtain ⟨s₂, hl₂⟩ := WalkLink.if_else387_i (calls := calls)
    (C := { C with block := "if.else387.i" }) G s₁ hl₁.inv' rfl
  exact ⟨s₂, WalkChain.tail hl₁ (WalkChain.tail hl₂ (WalkChain.nil hl₂.inv'))⟩

/-! ### The three consumers, and why the chain stops at them

All three call consumers have their links, each already taking its helper's contract as
hypotheses — `WalkLink.if_then413_i` takes `s2ValuePosPre` *and* the result's shape
(`∀ r, stage2Calls … = some r → r.ret = .int 32 x`), `WalkLink.if_then425_i_emit`/`_refuse`
take `od_scalar_value`'s, and `WalkLink.if_then447_i` takes `s2AfterValuePre` plus the two
scan cells.  So route (1) — compose over links, never name a successor — has everything it
needs *except at one junction per consumer*, and the reason is structural:

* `if.then413.i` stores through `%kind404.i` before its call, so the next block's read is
  at `writeBytes s.mem (C.stage.tok + 16) …` — a memory the link names in its *hypothesis*
  but not in its target, which is existential;
* `if.then447.i` reads `%ee.1.i` and `%cond350.i`, and `%ee.1.i` is bound by **the `phi` of
  `if.end372.i`** — a cell no `WalkInv` field carries.

So the last three blocks are the mirror image of `if.end372.i`: there the successors read
`%8` (invariant-carried) and a consumed bit, and a link chain suffices; here they read a
post-store memory and a `phi`-bound cell, and only a named successor serves.  Naming those
successors needs each link's `sFin`, which is where its `denoteCode` chain lives — the
exposure that `stackSelectBr` got, and the criterion for asking is now met: **three
consumers need the same three chains.**  That is `JsonStage2WalkCall`'s and
`JsonStage2WalkFinal`'s work, not this module's. -/


/-- The tail's carry after the value-position call: the scalar call's block. -/
abbrev TailCarry₂ {m0 : Mem} {G : WalkGeom m0} (C : WalkCarry G) : WalkCarry G :=
  { C with block := "if.then425.i" }

/-- The tail's carry after the scalar call's emit arm: the copy's block, with the record
appended to the trace. -/
abbrev TailCarry₃ {m0 : Mem} {G : WalkGeom m0} (C : WalkCarry G) (ev : EventRecord) :
    WalkCarry G :=
  { C with
    block := "if.then447.i"
    evlen := C.evlen + ev.encodedSize
    events := C.events ++ [ev] }

/-- The tail's carry at the scan's entry: `if.then447.i`'s target with `ei < cd`. -/
abbrev TailCarryScan {m0 : Mem} {G : WalkGeom m0} (C : WalkCarry G)
    (ev : EventRecord) : WalkCarry G :=
  { TailCarry₃ C ev with
    block := "land.rhs457.i"
    stMap := walkAfterValueMap (TailCarry₃ C ev) }

/-- The tail's carry at the merge. -/
abbrev TailCarry₄ {m0 : Mem} {G : WalkGeom m0} (C : WalkCarry G) (ev : EventRecord) :
    WalkCarry G :=
  { TailCarry₃ C ev with block := "cleanup478.i" }

/-! ### The tail segment's statement

Two editing facts, both learned the hard way on this declaration:

* a `def` stating a proposition and the theorem that fills it must have **the same parameter
  list** — dropping a parameter from one produced `ConsumerTailSeg … : ℕ → Prop`, and the
  error names the *type* rather than the missing binder;
* a statement's premise list is rewritten **as one whole block**.  An indexed, line-by-line
  patch of this file shifted a region by one line and a later indexed edit landed on a
  docstring 250 lines away, which fails as a syntax error at a site nothing was meant to
  touch.



The four links from `if.then413.i`'s entry to the merge, stated as a proposition before it is
proved — the day's discipline: the statement is the thing to get right, and one elaboration
checks it.

Two premises are the junctions': the log's stream-base word at the memory `s2_value_pos`'s
answer left, and the copy's staging at the memory the scalar call's answer left.  **The
answers are parameters because the junction hypotheses are about the memories they left** —
a consumer names what it consumes. -/
def ConsumerTailSeg {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G) (s : State)
    (r₁ r₂ r₃ : CallOutcome) (ev : EventRecord) (ei cd : Nat) : Prop :=
  ∀ (_hInv : WalkInv G C s) (_hblock : C.block = "if.then413.i")
    (p : String) (_reg : String) (c : BitVec 32) (op : Operand) (rdv : BitVec 32)
    (x : BitVec 32),
    s.pre = some p →
    phiIncoming p
      [("if.else405.i", .imm (.int 32 (BitVec.ofNat 32 0))),
       ("if.then403.i", .imm (.int 32 (BitVec.ofNat 32 10))),
       ("if.then397.i", .imm (.int 32 (BitVec.ofNat 32 9))),
       ("if.end372.i", .imm (.int 32 (BitVec.ofNat 32 7))),
       ("LeafBlock58", .imm (.int 32 (BitVec.ofNat 32 8)))] = some op →
    evalOperand (stateAt s.env s) op = some (.int 32 c) →
    lookupName s.env "%kind404.i" = some (.ptr (C.stage.tok + 16)) →
    lookupName s.env "%root_done.i" = some (.ptr (G.next0 + 8)) →
    readBytes (writeBytes s.mem (C.stage.tok + 16) (natToBytes c.toNat 4))
      (G.next0 + 8) 4 = some (natToBytes rdv.toNat 4) →
    s2ValuePosPre
      [.int 32 (BitVec.ofNat 32 C.sp), .int 32 rdv,
       .ptr C.stage.ctype, .ptr C.stage.cst]
      (writeBytes s.mem (C.stage.tok + 16) (natToBytes c.toNat 4)) s.next →
    stage2Calls stage2SubCalls "s2_value_pos"
      [.int 32 (BitVec.ofNat 32 C.sp), .int 32 rdv,
       .ptr C.stage.ctype, .ptr C.stage.cst]
      (writeBytes s.mem (C.stage.tok + 16) (natToBytes c.toNat 4)) s.next = some r₁ →
    r₁.ret = .int 32 x →
    evalICmp .eq x (BitVec.ofNat 32 0) = 0 →
    readBytes r₁.mem C.stage.z 8 = some (wordBytes 8 G.ev) →
    lookupName s.env "%c.i" = some (.ptr (TailCarry₂ C).stage.c) →
    lookupName s.env "%t352.i" = some (.ptr (TailCarry₂ C).stage.tok) →
    lookupName s.env "%z" = some (.ptr (TailCarry₂ C).stage.z) →
    stage2Calls stage2SubCalls "od_scalar_value"
      [.ptr (TailCarry₂ C).stage.c, .ptr (TailCarry₂ C).stage.tok,
       .ptr (TailCarry₂ C).stage.z] r₁.mem r₁.next = some r₂ →
    s2ScalarValueAppend r₁.mem r₂.mem (TailCarry₂ C).stage.z ev.encodedBytes →
    r₂.ret = .int 32 (BitVec.ofNat 32 1) →
    G.ev < 2 ^ 64 → C.evlen < 2 ^ 64 → C.events.length ≤ C.k → C.k < G.nep →
    s2AfterValuePre
      [.int 32 (BitVec.ofNat 32 C.sp), .ptr (G.next0 + 8),
       .ptr (TailCarry₃ C ev).stage.ctype, .ptr (TailCarry₃ C ev).stage.cst]
      r₂.mem r₂.next →
    stage2Calls stage2SubCalls "s2_after_value"
      [.int 32 (BitVec.ofNat 32 C.sp), .ptr (G.next0 + 8),
       .ptr (TailCarry₃ C ev).stage.ctype, .ptr (TailCarry₃ C ev).stage.cst]
      r₂.mem r₂.next = some r₃ →
    lookupName s.env "%ee.1.i" = some (.int 64 (BitVec.ofNat 64 ei)) →
    lookupName s.env "%cond350.i" = some (.int 64 (BitVec.ofNat 64 cd)) →
    cd - ei ≤ C.inner → ei < cd → cd < 2 ^ 64 →
    ∃ (Cd : WalkCarry G) (sd : State) (n : Nat),
      WalkSegment (stage2Calls stage2SubCalls) G C s Cd sd n ∧
      Cd.block = "land.rhs457.i" ∧ n = 3



/-- **The tail segment, filled.**  Three links — the value-position call, the scalar call's
emit arm, and the copy call — from `if.then413.i`'s entry to the scan's entry
`land.rhs457.i`, composed at their count.

Two sentences, each measured by a failed fill:

* **a junction's premises are stated at the state the previous link left** — its carry, its
  cursor, its memory, and every answer it produced;
* **a state a proof must compare or peel has to be a module-level name, not a local `let`**,
  because a local definition is not reducible on demand through a `with`-nest, and a module
  `abbrev` is.

The tail ends at the *scan*, not at the merge: `if.then447.i`'s link takes `ei < cd` as a
premise, so `%cmp451.i` is one and the successor is `land.rhs457.i`; the merge is reached
only after the scan traverses its remaining bytes, which is `walkScanRounds`' induction and
a separate statement. -/
theorem consumer_tail_seg {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G) (s : State)
    (r₁ r₂ r₃ : CallOutcome) (ev : EventRecord) (ei cd : Nat) :
    ConsumerTailSeg G C s r₁ r₂ r₃ ev ei cd := by
  intro hInv hblock p reg c op rdv x hpre hinc hop hkind hrd hread hpre' hcall₁ hret₁
    hbit0 hzreadJ hc ht ho hcall₂ happ₂ hret₂ hev64 hevlen64 htight hklt hpre447 hcall₃ hei hcd
    hinner hlt2 hcd64
  -- 1. the value-position call
  have hx413 : ∀ r, stage2Calls stage2SubCalls "s2_value_pos"
      [.int 32 (BitVec.ofNat 32 C.sp), .int 32 rdv,
       .ptr C.stage.ctype, .ptr C.stage.cst]
      (writeBytes s.mem (C.stage.tok + 16) (natToBytes c.toNat 4)) s.next = some r →
      r.ret = .int 32 x := by
    intro r hr
    have h : r = r₁ := Option.some.inj (hr.symm.trans hcall₁)
    rw [h]; exact hret₁
  obtain ⟨r₁', s₁', hcall₁', hl₁, hs₁'⟩ := walkIfThen413_at (G := G) (C := C) (s := s)
    (p := p) (reg := reg) (x := x) (op := op) hInv hblock hpre hinc hop hkind hrd hread hpre'
    hx413
  have hr₁ : r₁' = r₁ := Option.some.inj (hcall₁'.symm.trans hcall₁)
  rw [hr₁] at hs₁'
  have hs₁ : s₁' = TailS₁ s r₁ c rdv x := hs₁'
  rw [hs₁] at hl₁
  rw [show { C with block := (if evalICmp .eq x (BitVec.ofNat 32 0) = 1
      then "if.then418.i" else "if.then425.i") } = TailCarry₂ C from by rw [hbit0]; rfl] at hl₁
  -- 2. the scalar call's emit arm
  obtain ⟨s₂', hl₂, hs₂'⟩ := walkIfThen425_emit_at (G := G) (C := TailCarry₂ C)
    (s := TailS₁ s r₁ c rdv x) hl₁.inv' rfl
    (by simpa only [TailS₁, stateAt, cells, State.bind,
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%c.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%c.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%c.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%c.i") _ _ (by decide)] using hc)
    (by simpa only [TailS₁, stateAt, cells, State.bind,
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%t352.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%t352.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%t352.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%t352.i") _ _ (by decide)] using ht)
    (by simpa only [TailS₁, stateAt, cells, State.bind,
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%z") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%z") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%z") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%z") _ _ (by decide)] using ho)
    (by simpa only [TailS₁, stateAt] using hzreadJ)
    (by simpa only [TailS₁, stateAt] using hcall₂) happ₂ hret₂ hev64 hevlen64 htight hklt
  have hs₂ : s₂' = TailS₂ (TailS₁ s r₁ c rdv x) r₂ := hs₂'
  rw [hs₂] at hl₂
  -- 3. the copy call, at the scan's entry
  obtain ⟨r₃', s₃', hcall₃', hl₃, hs₃'⟩ := walkIfThen447_at (G := G) (C := TailCarry₃ C ev)
    (s := TailS₂ (TailS₁ s r₁ c rdv x) r₂) hl₂.inv' rfl
    (by simpa only [TailS₂, TailS₁, stateAt, cells, State.bind,
      lookupName_cons_ne (k := "%tobool428.not.i") (n := "%root_done.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call427.i") (n := "%root_done.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%root_done.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%root_done.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%root_done.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%root_done.i") _ _ (by decide)] using hrd)
    (by simpa only [TailS₂, TailS₁, stateAt] using hpre447)
    (by simpa only [TailS₂, TailS₁, stateAt, cells, State.bind,
      lookupName_cons_ne (k := "%tobool428.not.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call427.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%ee.1.i") _ _ (by decide)] using hei)
    (by simpa only [TailS₂, TailS₁, stateAt, cells, State.bind,
      lookupName_cons_ne (k := "%tobool428.not.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call427.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%cond350.i") _ _ (by decide)] using hcd)
    hinner hlt2 hcd64
  have hr₃ : r₃' = r₃ := Option.some.inj (hcall₃'.symm.trans hcall₃)
  rw [hr₃] at hs₃'
  have hbit1 : evalICmp .ult (BitVec.ofNat 64 ei) (BitVec.ofNat 64 cd) = (1 : BitVec 1) := by
    have h1 : (BitVec.ofNat 64 ei).toNat < (BitVec.ofNat 64 cd).toNat := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show evalICmp .ult (BitVec.ofNat 64 ei) (BitVec.ofNat 64 cd)
        = BitVec.ofBool (BitVec.ult (BitVec.ofNat 64 ei) (BitVec.ofNat 64 cd)) from rfl,
      show BitVec.ult (BitVec.ofNat 64 ei) (BitVec.ofNat 64 cd) = true from
        (BitVec.ult_iff_toNat_lt).2 h1]
    rfl
  rw [show (if evalICmp .ult (BitVec.ofNat 64 ei) (BitVec.ofNat 64 cd) = 1
      then "land.rhs457.i" else "if.end473.i") = "land.rhs457.i" from by rw [hbit1]; rfl] at hl₃
  have hs₃ : s₃' = TailS₃ (TailS₂ (TailS₁ s r₁ c rdv x) r₂) r₃ ei cd := hs₃'
  rw [hs₃] at hl₃
  subst hs₃
  refine ⟨TailCarryScan C ev, TailS₃ (TailS₂ (TailS₁ s r₁ c rdv x) r₂) r₃ ei cd, 3, ?_, rfl, rfl⟩
  exact Seg.measure (Seg.tail hl₁ (Seg.tail hl₂ (Seg.tail hl₃ (Seg.nil hl₃.inv'))))

/-- **The scan's local fact at the tail's target.**  The tail leaves `land.rhs457.i`
entered from `if.then447.i`, and the landing's own `phi` selects `%ee.1.i` on that
edge — the counter register the scan's local fact is written at is `%ee.1.i`, not
`%q.0.i246`, which the `phi` binds only once it has run.  So `ScanEntered` holds
there from the two cells `if.then447.i` already licensed, and it is the fact the
landing's step lemma will start from. -/
theorem tail_scan_entered {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G) (s : State)
    (r₁ r₂ r₃ : CallOutcome) (c rdv x : BitVec 32) (ei cd : Nat)
    (hei : lookupName s.env "%ee.1.i" = some (.int 64 (BitVec.ofNat 64 ei)))
    (hcd : lookupName s.env "%cond350.i" = some (.int 64 (BitVec.ofNat 64 cd)))
    (hinner : cd - ei ≤ C.inner) (hlt : ei < cd) (hcd64 : cd < 2 ^ 64) :
    ScanEntered (TailS₃ (TailS₂ (TailS₁ s r₁ c rdv x) r₂) r₃ ei cd)
      "if.then447.i" "%ee.1.i" "%cond350.i" C.inner := by
  refine ⟨ei, cd, hinner, hlt, hcd64, rfl, ?_, ?_⟩
  · simp only [TailS₃, TailS₂, TailS₁, stateAt, State.bind,
      lookupName_cons_ne (k := "%cmp451.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool428.not.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call427.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%ee.1.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%ee.1.i") _ _ (by decide)]
    exact hei
  · simp only [TailS₃, TailS₂, TailS₁, stateAt, State.bind,
      lookupName_cons_ne (k := "%cmp451.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool428.not.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call427.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%tobool417.not.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%call416.i") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%38") (n := "%cond350.i") _ _ (by decide),
      lookupName_cons_ne (k := "%.sink372") (n := "%cond350.i") _ _ (by decide)]
    exact hcd


/-! ### The instrument -/

#print axioms LeanLLVM.Refinement.WalkScope.walkFinishMerge_at
#print axioms LeanLLVM.Refinement.WalkScope.walkIfEnd473_at
#print axioms LeanLLVM.Refinement.WalkScope.walkCondTrue345_at
#print axioms LeanLLVM.Refinement.WalkScope.end372_else_chain
#check @LeanLLVM.Refinement.WalkScope.ConsumerTailSeg


/-- **The scan's exit as one step.**  From the extra-token scan's latch at its bound to
the merge's entry: `scanStepAt_exit`'s step and invariant, with no `mono` — a segment
carries no price, which is why the merge needs no `WalkLink`. -/
theorem scanExitSeg {calls : Calls} {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G) (s : State)
    (hInv : WalkInv G C s) (hblock : C.block = "while.body462.i")
    {i c : Nat} (hi : lookupName s.env "%q.0.i246" = some (.int 64 (BitVec.ofNat 64 i)))
    (hc : lookupName s.env "%cond350.i" = some (.int 64 (BitVec.ofNat 64 c)))
    (hinner : c - i ≤ C.inner) (hie : i + 1 = c) (hcw : c < 2 ^ 64)
    (hexit : ∀ (e : State), e.pre = some "while.body462.i" →
      lookupName e.env "%inc463.i" = some (.int 64 (BitVec.ofNat 64 (i + 1))) →
      lookupName e.env "%cond350.i" = some (.int 64 (BitVec.ofNat 64 c)) →
      WalkLocal (G := G) { C with block := "if.end473.i" } e) :
    ∃ (s' : State),
      WalkSegment calls G C s { C with block := "if.end473.i" } s' 1 ∧
      s'.pc = "if.end473.i" ∧
      s' = scanLatchOut s "%inc463.i" "%exitcond298.not" i c "if.end473.i" ∧
      WalkInv G { C with block := "if.end473.i" } s' := by
  obtain ⟨s', hs', hstep, hpc', hinv'⟩ :=
    scanStepAt_exit (calls := calls) G C s i c "while.body462.i" "land.rhs457.i"
      "%q.0.i246" "%inc463.i" "%exitcond298.not" "%cond350.i" "if.end473.i"
      hInv hblock scanExtraToken_find (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (hincN := by decide) (htestN := by decide)
      (hincS := by decide) (htestS := by decide)
      (hincI7 := by decide) (hincI8 := by decide)
      (htestI7 := by decide) (htestI8 := by decide)
      hi hc hinner hie hcw hexit
  refine ⟨s', ?_, hpc', hs', hinv'⟩
  exact { run := fun n => by
            rw [show 1 + n = n + 1 from by omega]
            simp only [runFuel, hstep]
          inv' := hinv'
          stage_eq := rfl }



/-- **The scan's arrival at the merge's entry, and the merge in two steps.**  The latch
is at its last visit — `i = c - 1` — so the traversal is the zero-visit case and the
state is the initial one; the exit is one step and the merge's entry block the second.

Stated at the dispatch's own `calls`: a segment's `calls` is the **program's**, not a
variable — `WalkSegment calls …` reads `runFuel calls` at `stage2Body`, and the only
`calls` that runs the body is `stage2Calls stage2SubCalls`. -/
theorem walkScanToMerge {m0 : Mem} (G : WalkGeom m0) (C : WalkCarry G)
    (s : State) (hInv : WalkInv G C s) (hblock : C.block = "while.body462.i")
    {c : Nat} (hc : lookupName s.env "%cond350.i" = some (.int 64 (BitVec.ofNat 64 c)))
    (hi : lookupName s.env "%q.0.i246" = some (.int 64 (BitVec.ofNat 64 (c - 1))))
    (hc0 : 1 ≤ c) (hinn : 1 ≤ C.inner) (hcw : c < 2 ^ 64)
    (hexit : ∀ (e : State), e.pre = some "while.body462.i" →
      lookupName e.env "%inc463.i" = some (.int 64 (BitVec.ofNat 64 ((c - 1) + 1))) →
      lookupName e.env "%cond350.i" = some (.int 64 (BitVec.ofNat 64 c)) →
      WalkLocal (G := G) (ScanCMerge C) e)
    {tok : Nat}
    (htok : lookupName (scanLatchOut s "%inc463.i" "%exitcond298.not" (c - 1) c
      "if.end473.i").env "%t352.i" = some (.ptr tok)) :
    ∃ (C' : WalkCarry G) (s' : State),
      WalkSegment (stage2Calls stage2SubCalls) G C s C' s' 2 ∧ C'.block = "cleanup478.i" := by
  have hie : (c - 1) + 1 = c := by omega
  obtain ⟨s₁, hseg₁, -, hs₁, hInv₁⟩ :=
    scanExitSeg (calls := stage2Calls stage2SubCalls) (G := G) (C := C) (s := s)
      hInv hblock hi hc (by show c - (c - 1) ≤ C.inner; omega) hie hcw
      (by intro e hpre hinc hcond; exact hexit e hpre hinc hcond)
  rw [hs₁] at hseg₁
  rw [hs₁] at hInv₁
  obtain ⟨s₂, hl₂, hs₂⟩ :=
    walkIfEnd473_at (sub := stage2SubCalls) (G := G) (C := ScanCMerge C)
      (s := scanLatchOut s "%inc463.i" "%exitcond298.not" (c - 1) c "if.end473.i")
      hInv₁ rfl htok
  exact ⟨_, s₂, hseg₁.trans (WalkSegment.of_link hl₂), by simp⟩

end WalkScope
end LeanLLVM.Refinement

/-! ### The instrument -/

#print axioms LeanLLVM.Refinement.WalkScope.walkIfElse387_at
#print axioms LeanLLVM.Refinement.WalkScope.walkIfThen403_at
#print axioms LeanLLVM.Refinement.WalkScope.walkIfThen403_seg
#print axioms LeanLLVM.Refinement.WalkScope.cleanup478_denote_finish
#print axioms LeanLLVM.Refinement.WalkInv.reblock
#print axioms LeanLLVM.Refinement.WalkInv.reblock_true
#print axioms LeanLLVM.Refinement.WalkInv.bind
#print axioms LeanLLVM.Refinement.WalkInv.bindAt
