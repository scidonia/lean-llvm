/-
The staging slice's call-environment bridge: `stageCalls` to `stageCallsUtf8`.

The gate and the block loop are proved over `stageCalls`, which answers the
UTF-8 unit with `none`; the post-loop rows are proved over `stageCallsUtf8`,
which resolves it.  A `Path` is indexed by its call environment, so a path
proved over one cannot be used at the other without a transport.  This module
supplies that transport, generically:

* `evalInstr_congr` / `denoteRun_congr` / `denoteCode_congr`: a straight-line
  run depends on the call environment only at the callees its instruction list
  names;
* `stageCallsUtf8_of_ne`: the two environments are the same function at every
  callee other than the unit;
* `stageCalls_utf8_none`: the plain environment answers the unit with `none`,
  so a call to it is undefined there;
* `tapeStaging_block_safe`: a finite check of the pinned body — every block is
  `117`, `120`, or names no call to the unit;
* `step_utf8_eq_of_jump`: a jump of the pinned body under the plain environment
  is a jump under the resolving one (at `117`/`120` the premise is impossible);
* `Path.transferCalls` / `Path.transferStageCalls`: the path recast;
* `Path.length_transferCalls` / `Path.length_transferStageCalls`: the recast
  preserves `Path.length`, so a budgeted row's `p.length ≤ B` survives it.

The per-block fact is data about the pinned body, not an assumption: it is
`decide`-checked against `tapeStagingFunction`.  The bridge adds no axiomatic
content; every delivered theorem's observed pin is `[propext, Quot.sound]`,
`findBlock_117` and `tapeStaging_blocks_safe` being `[propext]` alone.

**Reuse.**  A consumer holding a path over `stageCalls` — the gate, the loop,
the walk supply — applies `Path.transferStageCalls`, and recovers its budget
with `Path.length_transferStageCalls` (the recast has the same length); a
consumer proving one step at the same environment applies
`step_utf8_eq_of_jump`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Base
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Post

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-! ### Call targets of an instruction list

`denoteCode` consults the call environment exactly at a call instruction's
callee.  The two lists below name those callees, so two environments that agree
there denote the same block. -/

/-- The callee a call instruction names; nothing for the other instructions. -/
def instrCalls : Instr → List String
  | .call _ _ callee _ => [callee]
  | .callVoid callee _ => [callee]
  | _ => []

/-- The callees a straight-line instruction list names, in order. -/
def instrsCalls (is : List Instr) : List String := is.flatMap instrCalls

theorem instrsCalls_cons (i : Instr) (is : List Instr) :
    instrsCalls (i :: is) = instrCalls i ++ instrsCalls is := rfl

theorem mem_instrsCalls_head {i : Instr} {is : List Instr} {c : String}
    (h : c ∈ instrCalls i) : c ∈ instrsCalls (i :: is) := by
  rw [instrsCalls_cons]; exact List.mem_append_left _ h

theorem mem_instrsCalls_tail {i : Instr} {is : List Instr} {c : String}
    (h : c ∈ instrsCalls is) : c ∈ instrsCalls (i :: is) := by
  rw [instrsCalls_cons]; exact List.mem_append_right _ h

/-- **One instruction's effect depends on the call environment only at its own
callee.**  Every other constructor's reading mentions no call at all, and a
call's reading is the environment's answer at the one symbol it names. -/
theorem evalInstr_congr {c1 c2 : Calls} {s : State} {i : Instr}
    (h : ∀ callee ∈ instrCalls i, c1 callee = c2 callee) :
    evalInstr c1 s i = evalInstr c2 s i := by
  cases i <;> simp only [instrCalls] at h ⊢
  all_goals first
    | rfl
    | (simp only [evalInstr]; rw [h _ (by simp)])

/-- **A straight-line run depends on the call environment only at the callees
its instruction list names.**  The `.phi` run installs its selected bindings and
continues, so the pending list is carried through the induction. -/
theorem denoteRun_congr {c1 c2 : Calls} {pend : List (String × Value)}
    {is : List Instr} {s : State}
    (h : ∀ callee ∈ instrsCalls is, c1 callee = c2 callee) :
    denoteRun c1 pend is s = denoteRun c2 pend is s := by
  induction is generalizing pend s with
  | nil => rfl
  | cons i is ih =>
    by_cases hphi : i.isPhi = false
    · rw [denoteRun_cons_of hphi, denoteRun_cons_of hphi]
      rw [evalInstr_congr (h := fun callee hm => h callee (mem_instrsCalls_head hm))]
      split
      · exact ih (fun callee hm => h callee (mem_instrsCalls_tail hm))
      · rfl
    · cases i with
      | phi d ty inc =>
          simp only [denoteRun]
          split
          · rename_i v _
            exact ih (pend := pend ++ [(d, v)]) (fun callee hm => h callee (by
              rw [instrsCalls_cons]
              simpa only [instrCalls, List.nil_append] using hm))
          · rfl
      | _ => exact absurd rfl hphi

/-- **A block's denotation depends on the call environment only at the callees
the block's instruction list names.** -/
theorem denoteCode_congr {c1 c2 : Calls} {is : List Instr} {s : State}
    (h : ∀ callee ∈ instrsCalls is, c1 callee = c2 callee) :
    denoteCode c1 is s = denoteCode c2 is s :=
  denoteRun_congr h

/-! ### The two environments agree away from the unit -/

/-- `stageCallsUtf8` is `stageCalls` at every callee other than the unit. -/
theorem stageCallsUtf8_of_ne (arena win : Nat) {callee : String}
    (h : callee ≠ utf8Symbol) :
    stageCallsUtf8 arena win callee = stageCalls arena win callee := by
  funext args mem next
  simp only [stageCallsUtf8]
  rw [if_neg h]

/-- The plain environment answers the unit with `none`: its call cannot step. -/
theorem stageCalls_utf8_none (arena win : Nat) (args : List Value) (mem : Mem)
    (next : Nat) :
    stageCalls arena win "leanllvm_json_utf8" args mem next = none := by
  simp only [stageCalls, masksSymbol, entryB8Symbol, escapeListSymbol]
  rfl

/-- A call to the unit is undefined under the plain environment. -/
theorem evalInstr_utf8_call_none (arena win : Nat) (s : State) (d : String)
    (ty : Ty) (args : List (Ty × Operand)) :
    evalInstr (stageCalls arena win) s (.call d ty "leanllvm_json_utf8" args) = none := by
  simp only [evalInstr]
  split
  · rw [stageCalls_utf8_none]
  · rfl

/-! ### Block 117 and the two unit callers

Block `117` is the empty document's caller.  Under the plain environment its
call is undefined, so neither caller steps there; that is what makes the
environment transfer uniform over the whole body. -/

/-- Block `117`, the empty document's UTF-8 caller. -/
def p117 : Block :=
  { name := "117",
    instrs :=
      [Instr.call "%118" (Ty.int 64) "leanllvm_json_utf8"
         [(Ty.ptr, Operand.reg "%70"), (Ty.int 64, Operand.reg "%1"),
          (Ty.int 32, lit 32 0)],
       Instr.icmp "%119" .eq 64 (Operand.reg "%118") (lit 64 0)],
    term := Term.condbr (Operand.reg "%119") "168" "167" }

theorem findBlock_117 : tapeStagingFunction.findBlock "117" = some p117 := by
  decide

/-- Block `117`'s denotation is undefined under the plain environment. -/
theorem denoteCode_p117_none (arena win : Nat) (s : State) :
    denoteCode (stageCalls arena win) p117.instrs s = none := by
  show denoteCode (stageCalls arena win)
    [Instr.call "%118" (Ty.int 64) "leanllvm_json_utf8"
       [(Ty.ptr, Operand.reg "%70"), (Ty.int 64, Operand.reg "%1"),
        (Ty.int 32, lit 32 0)],
     Instr.icmp "%119" .eq 64 (Operand.reg "%118") (lit 64 0)] s = none
  rw [denoteCode_cons_none _ _ _ _ (evalInstr_utf8_call_none arena win s _ _ _)]

/-- Block `120`'s denotation is undefined under the plain environment. -/
theorem denoteCode_p120_none (arena win : Nat) (s : State) :
    denoteCode (stageCalls arena win) p120.instrs s = none := by
  show denoteCode (stageCalls arena win)
    [Instr.icmp "%121" .eq 64 (Operand.reg "%88") (lit 64 0),
     Instr.call "%122" (Ty.int 64) "leanllvm_json_utf8"
       [(Ty.ptr, Operand.reg "%70"), (Ty.int 64, Operand.reg "%1"),
        (Ty.int 32, lit 32 0)],
     Instr.icmp "%123" .eq 64 (Operand.reg "%122") (lit 64 0)] s = none
  cases h1 : evalInstr (stageCalls arena win) s
      (Instr.icmp "%121" .eq 64 (Operand.reg "%88") (lit 64 0)) with
  | none => rw [denoteCode_cons_none _ _ _ _ h1]
  | some s1 =>
      rw [denoteCode_cons_of _ _ _ _ _ h1]
      rw [denoteCode_cons_none _ _ _ _ (evalInstr_utf8_call_none arena win s1 _ _ _)]

/-- **The pinned body's blocks are either utf8-free or one of the two unit
callers.**  A finite check of the fixture: the only blocks naming the unit are
`117` and `120`. -/
theorem tapeStaging_blocks_safe :
    tapeStagingFunction.blocks.all (fun b =>
      decide (b = p117 ∨ b = p120 ∨ utf8Symbol ∉ instrsCalls b.instrs)) = true := by
  decide

/-- Every block of the pinned body is `117`, `120`, or names no call to the
unit. -/
theorem tapeStaging_block_safe (b : Block) (hb : b ∈ tapeStagingFunction.blocks) :
    b = p117 ∨ b = p120 ∨ utf8Symbol ∉ instrsCalls b.instrs :=
  of_decide_eq_true (List.all_eq_true.mp tapeStaging_blocks_safe b hb)

/-! ### The environment transfer for the pinned body -/

/-- **A jump under the plain environment is a jump under the resolving one.**
At every block other than the two unit callers the two environments agree at
each callee the block names; at `117` and `120` the plain environment's call is
undefined, so no jump is possible there. -/
theorem step_utf8_eq_of_jump {arena win : Nat} {s s' : State}
    (h : LeanLLVM.step (stageCalls arena win) tapeStagingFunction s = .jump s') :
    LeanLLVM.step (stageCallsUtf8 arena win) tapeStagingFunction s = .jump s' := by
  unfold LeanLLVM.step at h ⊢
  generalize hf : tapeStagingFunction.findBlock s.pc = fb at h ⊢
  cases fb with
  | none => exact h
  | some b =>
    rcases tapeStaging_block_safe b (findBlockList_mem hf) with rfl | rfl | hfree
    · dsimp only at h
      simp only [denoteCode_p117_none] at h
      cases h
    · dsimp only at h
      simp only [denoteCode_p120_none] at h
      cases h
    · dsimp only at h ⊢
      have hcode : denoteCode (stageCallsUtf8 arena win) b.instrs s
            = denoteCode (stageCalls arena win) b.instrs s :=
        denoteCode_congr (fun callee hm =>
          stageCallsUtf8_of_ne arena win (fun he => hfree (he ▸ hm)))
      rw [hcode]
      exact h

/-- **A `Path` transfers between the two environments.**  A path is a chain of
admitted jumps; each is the environment transfer above. -/
def Path.transferCalls {c1 c2 : Calls} {f : Function} {ok : String → Prop}
    {s e : State} (h : Path c1 f ok s e)
    (hs : ∀ (s s' : State), LeanLLVM.step c1 f s = .jump s' →
      LeanLLVM.step c2 f s = .jump s') :
    Path c2 f ok s e :=
  match h with
  | .nil s => .nil s
  | .step hok hstep rest => .step hok (hs _ _ hstep) (Path.transferCalls rest hs)

/-- **The staging rows' paths are paths over the resolving environment.** -/
def Path.transferStageCalls {arena win : Nat} {ok : String → Prop} {s e : State}
    (h : Path (stageCalls arena win) tapeStagingFunction ok s e) :
    Path (stageCallsUtf8 arena win) tapeStagingFunction ok s e :=
  Path.transferCalls h (fun _ _ hstep => step_utf8_eq_of_jump hstep)

/-- **The transfer preserves the path's count.**  A consumer's `p.length ≤ B`
survives the recast: the transferred path has exactly the original length. -/
theorem Path.length_transferCalls {c1 c2 : Calls} {f : Function} {ok : String → Prop}
    {s e : State} (h : Path c1 f ok s e)
    (hs : ∀ (s s' : State), LeanLLVM.step c1 f s = .jump s' →
      LeanLLVM.step c2 f s = .jump s') :
    (Path.transferCalls h hs).length = h.length := by
  induction h with
  | nil s => rfl
  | step hok hstep rest ih =>
      simp only [Path.transferCalls, Path.length, ih]

/-- **The staging transfer preserves the path's count.** -/
theorem Path.length_transferStageCalls {arena win : Nat} {ok : String → Prop}
    {s e : State} (h : Path (stageCalls arena win) tapeStagingFunction ok s e) :
    (Path.transferStageCalls h (arena := arena) (win := win)).length = h.length :=
  Path.length_transferCalls h _


/-! ### Axiom pins -/

#print axioms evalInstr_congr -- expected: [propext, Quot.sound]
#print axioms denoteRun_congr -- expected: [propext, Quot.sound]
#print axioms denoteCode_congr -- expected: [propext, Quot.sound]
#print axioms stageCallsUtf8_of_ne -- expected: [propext, Quot.sound]
#print axioms stageCalls_utf8_none -- expected: [propext, Quot.sound]
#print axioms findBlock_117 -- expected: [propext]
#print axioms denoteCode_p117_none -- expected: [propext, Quot.sound]
#print axioms denoteCode_p120_none -- expected: [propext, Quot.sound]
#print axioms tapeStaging_blocks_safe -- expected: [propext]
#print axioms step_utf8_eq_of_jump -- expected: [propext, Quot.sound]
#print axioms Path.length_transferCalls -- expected: [propext, Quot.sound]
#print axioms Path.length_transferStageCalls -- expected: [propext, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
