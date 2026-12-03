/-
An interaction-tree interpretation of the fuel semantics.

Instructions become events; the deterministic parts are delegated to
`evalInstr`, so the tree and `runFuel` make the same decisions.  `Exec` is the
canonical resolution of a tree: following the responses the machine itself
gives, the tree ends in an outcome, `none` for an exhausted budget and
`some .ub` for undefined behaviour.

`ub` and `timeout` are distinct events with the empty response type: `ub` is a
completed semantic outcome, while `timeout` is a finite-budget artifact that no
run observed by `Beh` produces.

The call event carries a symbol and an argument list, and its response is a
value: the tree has no place to put a callee's memory or its allocator.  So the
tree is the fuel semantics only for the environments `PureEnv` describes — those
whose returned value depends on neither the caller's memory nor its allocator,
and which leave both exactly as they found them.  `noCalls` qualifies; a
memory-backed body does not, and this layer does not model one.
-/
import ITree.Core
import LeanLLVM.Semantics

namespace LeanLLVM.ITree

open LeanLLVM
open _root_.ITree

/-! ### The event signature -/

/-- The events the interpretation can observe. -/
inductive Ev : Type → Type where
  /-- A load of `ty` at `addr`; the response is the value, or `none` when the
  bytes are not present (the semantics' undefined load). -/
  | load (addr : Nat) (ty : Ty) : Ev (Option Value)
  /-- A store; the response acknowledges the write. -/
  | store (addr : Nat) (ty : Ty) (v : Value) : Ev Unit
  /-- A call; the response is the value the environment returns at `retAt`, and
  `none` when the symbol is unresolved.  Only a `PureEnv` environment can be
  described this way: the event carries no memory and no allocator. -/
  | call (callee : String) (args : List Value) : Ev (Option Value)
  /-- Undefined behaviour as a stuck node. -/
  | ub : Ev Empty
  /-- An exhausted budget as a node with no continuation. -/
  | timeout : Ev Empty

/-- Undefined behaviour, as a tree with no continuation. -/
def ubT : Tree Ev Outcome := vis Ev.ub Empty.elim

/-- Exhausted fuel, as a tree with no continuation. -/
def timeoutT : Tree Ev Outcome := vis Ev.timeout Empty.elim

/-! ### The environments the tree layer can describe -/

/-- The value a call environment returns, read at the reserved state (empty
memory, allocator base `1`): the tree layer's call event carries a value and
nothing else. -/
def retAt (calls : Calls) (callee : String) (args : List Value) : Option Value :=
  (calls callee args [] 1).map fun r => r.ret

/-- The call environments the tree layer can describe.  Its call event carries a
value, no memory and no allocator, so the tree is the fuel semantics only for
environments whose returned value depends on neither the caller's memory nor its
allocator and which leave both exactly as they found them.  `noCalls` qualifies;
a memory-backed body does not, and the tree layer does not model one. -/
def PureEnv (calls : Calls) : Prop :=
  (∀ callee args mem next mem' next',
      (calls callee args mem next).map (fun r => r.ret) =
        (calls callee args mem' next').map (fun r => r.ret)) ∧
    (∀ callee args mem next r, calls callee args mem next = some r →
      r.mem = mem ∧ r.next = next)

theorem noCalls_pureEnv : PureEnv noCalls := by
  constructor
  · intro callee args mem next mem' next'
    rfl
  · intro callee args mem next r h
    simp only [noCalls] at h
    cases h

/-! ### The interpretation -/

/-- The memory an event `store addr ty v` leaves behind.  It agrees with
`storeValue` on every case that is not undefined behaviour, the vector store
included: the lanes are packed little-endian exactly as `storeValue` packs them.
-/
def storeMem (m : Mem) (ty : Ty) (v : Value) (addr : Nat) : Mem :=
  match ty, v with
  | .int w, .int w' x =>
      if w' = w then writeBytes m addr (natToBytes x.toNat ((w + 7) / 8)) else m
  | .ptr, .ptr a => writeBytes m addr (natToBytes a 8)
  | .vec n (.int w), .vec n' w' lanes =>
      if n' = n ∧ w' = w ∧ lanes.length = n ∧ n * w % 8 = 0 then
        writeBytes m addr (natToBytes (packLanes lanes) (n * w / 8))
      else m
  | .double, .float b => writeBytes m addr (natToBytes b.toNat 8)
  | _, _ => m

/-- Instructions with no event: the semantics' own decision, lifted. -/
def pureInstrT (calls : Calls) (s : State) (i : Instr)
    (k : State → Tree Ev Outcome) : Tree Ev Outcome :=
  match evalInstr calls s i with
  | some s' => k s'
  | none => ubT

/-- One instruction, as a tree whose leaf is the state after it. -/
def instrT (calls : Calls) (s : State) :
    Instr → (State → Tree Ev Outcome) → Tree Ev Outcome
  | .load d ty p, k =>
      match evalOperand s p with
      | some (.ptr addr) =>
          vis (Ev.load addr ty) fun r =>
            match r with
            | some v => k (s.bind d v)
            | none => ubT
      | _ => ubT
  | .store ty v p, k =>
      match evalOperand s v, evalOperand s p with
      | some vv, some (.ptr addr) =>
          vis (Ev.store addr ty vv) fun _ =>
            match storeValue s ty vv addr with
            | some s' => k s'
            | none => ubT
      | _, _ => ubT
  | .call d _ callee args, k =>
      match evalOperands s args with
      | some vs =>
          vis (Ev.call callee vs) fun r =>
            match r with
            | some v => k (s.bind d v)
            | none => ubT
      | none => ubT
  | .callVoid callee args, k =>
      -- The same event as a call, with the callee's answer discarded: it has no
      -- name in the caller, so the continuation is entered with the environment
      -- unchanged.
      match evalOperands s args with
      | some vs =>
          vis (Ev.call callee vs) fun r =>
            match r with
            | some _ => k s
            | none => ubT
      | none => ubT
  | i, k => pureInstrT calls s i k

/-- The terminator's effect, read off `execTerm` itself so that the tree and the
semantics make the same decision.  A jump continues with `next s'.pc`. -/
def termT (s : State) (next : State → Tree Ev Outcome) (t : Term) : Tree Ev Outcome :=
  match execTerm s t with
  | .ub => ubT
  | .ret v s' => ret (.ret v s'.mem)
  | .jump s' => next s'

/-- A block's instructions as a tree, with the leading `phi` run's pending
bindings; `k` receives the block's final state.  While the run is being read the
state is untouched, so every member's selection is read at the snapshot. -/
def codeTFrom (calls : Calls) :
    List (String × Value) → List Instr → State → (State → Tree Ev Outcome) →
      Tree Ev Outcome
  | pend, [], s, k => k (s.bindAll pend)
  | pend, .phi d _ inc :: is, s, k =>
      match phiSelect s inc with
      | some v => codeTFrom calls (pend ++ [(d, v)]) is s k
      | none => ubT
  | pend, i :: is, s, k =>
      instrT calls (s.bindAll pend) i (fun s' => codeTFrom calls [] is s' k)

/-- A block's instructions as a tree; `k` receives the block's final state. -/
def codeT (calls : Calls) (is : List Instr) (s : State) (k : State → Tree Ev Outcome) :
    Tree Ev Outcome :=
  codeTFrom calls [] is s k

/-- `codeTFrom` at an instruction that is not a `phi`. -/
theorem codeTFrom_cons_of {calls : Calls} {pend : List (String × Value)} {i : Instr}
    {is : List Instr} {s : State} {k : State → Tree Ev Outcome}
    (hi : i.isPhi = false) :
    codeTFrom calls pend (i :: is) s k =
      instrT calls (s.bindAll pend) i (fun s' => codeTFrom calls [] is s' k) := by
  cases i <;> simp_all [codeTFrom, Instr.isPhi]

/-- The fuel-indexed interpretation: the recursion of `runFuel`, with the
block's instructions turned into events and each jump into a silent step. -/
def runT (calls : Calls) : Nat → Function → State → Tree Ev Outcome
  | 0, _, _ => timeoutT
  | n + 1, f, s =>
      match f.findBlock s.pc with
      | none => ubT
      | some b =>
          codeT calls b.instrs s fun s' =>
            termT s' (fun s'' => tau (runT calls n f s'')) b.term

/-! ### Unfolding lemmas -/

theorem runT_zero (calls : Calls) (f : Function) (s : State) :
    runT calls 0 f s = timeoutT := rfl

theorem runT_succ (calls : Calls) (n : Nat) (f : Function) (s : State) :
    runT calls (Nat.succ n) f s =
      (match f.findBlock s.pc with
       | none => ubT
       | some b =>
           codeT calls b.instrs s fun s' =>
             termT s' (fun s'' => tau (runT calls n f s'')) b.term) := rfl

theorem step_unfold (calls : Calls) (f : Function) (s : State) :
    step calls f s =
      (match f.findBlock s.pc with
       | none => Ctrl.ub
       | some b =>
           match denoteCode calls b.instrs s with
           | none => Ctrl.ub
           | some s' => execTerm s' b.term) := rfl

theorem runFuel_succ (calls : Calls) (n : Nat) (f : Function) (s : State) :
    runFuel calls (Nat.succ n) f s =
      (match step calls f s with
       | .ub => some Outcome.ub
       | .ret v s' => some (.ret v s'.mem)
       | .jump s' => runFuel calls n f s') := rfl

/-! ### The canonical resolution relation

`Exec calls t m r` says: following the responses the machine itself gives
(loads from the replay memory, stores into it, calls from the linker), the tree
`t` started with memory `m` ends in `r`.  `r = none` is `timeout`;
`r = some .ub` is undefined behaviour.
-/

inductive Exec (calls : Calls) : Tree Ev Outcome → Mem → Option Outcome → Prop where
  | ret {o : Outcome} {m : Mem} :
      Exec calls (ret o) m (some o)
  | tau {t : Tree Ev Outcome} {m : Mem} {r : Option Outcome} :
      Exec calls t m r → Exec calls (tau t) m r
  | load {addr : Nat} {ty : Ty} {k : Option Value → Tree Ev Outcome} {m : Mem}
      {r : Option Outcome} :
      Exec calls (k (loadValue m ty addr)) m r →
      Exec calls (vis (Ev.load addr ty) k) m r
  | store {addr : Nat} {ty : Ty} {v : Value} {k : Unit → Tree Ev Outcome}
      {m : Mem} {r : Option Outcome} :
      Exec calls (k ()) (storeMem m ty v addr) r →
      Exec calls (vis (Ev.store addr ty v) k) m r
  | call {callee : String} {args : List Value}
      {k : Option Value → Tree Ev Outcome} {m : Mem} {r : Option Outcome}
      (hpure : PureEnv calls) :
      Exec calls (k (retAt calls callee args)) m r →
      Exec calls (vis (Ev.call callee args) k) m r
  | ub {k : Empty → Tree Ev Outcome} {m : Mem} :
      Exec calls (vis Ev.ub k) m (some Outcome.ub)
  | timeout {k : Empty → Tree Ev Outcome} {m : Mem} :
      Exec calls (vis Ev.timeout k) m none

/-! ### Correspondence with `runFuel`

The proof is constructive: every `runFuel` outcome is a leaf of the tree under
the canonical resolution.
-/

/-- Every instruction that is neither a `store`, a `call` nor a `void` call
leaves the memory untouched.  Those three are the instructions that can write: a
store writes the bytes it is given, and a call adopts the memory its callee
leaves, whether or not it binds a destination register. -/
theorem evalInstr_mem_of_not_store_or_call (calls : Calls) (s : State) (i : Instr)
    (s' : State)
    (hns : ∀ (ty : Ty) (v p : Operand), i ≠ .store ty v p)
    (hnc : ∀ (d : String) (rt : Ty) (c : String) (args : List (Ty × Operand)),
      i ≠ .call d rt c args)
    (hnv : ∀ (c : String) (args : List (Ty × Operand)), i ≠ .callVoid c args)
    (h : evalInstr calls s i = some s') : s'.mem = s.mem := by
  cases i with
  | store ty v p => exact absurd rfl (hns ty v p)
  | callVoid c args => exact absurd rfl (hnv c args)
  | gep d elemTy base off => (simp only [evalInstr] at h); (repeat' split at h); (all_goals (cases h <;> rfl))
  | call d rt c args => exact absurd rfl (hnc d rt c args)
  | binop d op w a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | icmp d pr w a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | icmpPtr d pr a b => exact evalInstr_icmpPtr_mem h
  | select d ty c a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | trunc d wi wo v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | zext d wi wo v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | sext d wi wo v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | alloca d ty al =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | load d ty p =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | icmpVec d pr n w a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | binopVec d op n w a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | bitcastMask d n v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | extractelement d n w v idx =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | insertelement d n w v elt idx =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | shuffleVec d n w a b mask =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | vecBitcast d n w m jw v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | ptrtoint d v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | inttoptr d v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | uitofp d wIn v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | fmul d a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | fdiv d a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | fneg d v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | fcmp d pred a b =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | bitcastToInt d v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | bitcastToDouble d v =>
      simp only [evalInstr] at h
      repeat' split at h
      all_goals (cases h <;> rfl)
  | phi d ty inc =>
      exact evalInstr_phi_mem h

/-- `storeValue` updates the memory exactly as `storeMem` does. -/
theorem storeValue_mem (s : State) (ty : Ty) (v : Value) (addr : Nat) (s' : State)
    (h : storeValue s ty v addr = some s') : s'.mem = storeMem s.mem ty v addr := by
  cases ty with
  | int w =>
      cases v with
      | int w' x =>
          simp only [storeValue] at h
          split at h
          · rename_i hw
            simp only [Option.some.injEq] at h
            subst h
            simp only [storeMem]
            rw [if_pos hw]
          · exact absurd h (by simp)
      | ptr a => simp [storeValue] at h
      | vec n' w' lanes => simp [storeValue] at h
      | vecPoison n' w' lanes => simp [storeValue] at h
      | float b => simp [storeValue] at h
      | poison => simp [storeValue] at h
  | ptr =>
      cases v with
      | int w x => simp [storeValue] at h
      | ptr a =>
          simp only [storeValue, Option.some.injEq] at h
          subst h
          simp only [storeMem]
      | vec n' w' lanes => simp [storeValue] at h
      | vecPoison n' w' lanes => simp [storeValue] at h
      | float b => simp [storeValue] at h
      | poison => simp [storeValue] at h
  | vec n elem =>
      cases elem with
      | int w =>
          cases v with
          | vec n' w' lanes =>
              simp only [storeValue] at h
              repeat' split at h
              · rename_i hcond
                simp only [Option.some.injEq] at h
                subst h
                simp only [storeMem]
                rw [ite_eq_left hcond]
              · exact absurd h (by simp)
          | vecPoison n' w' lanes => simp [storeValue] at h
          | int w' x => simp [storeValue] at h
          | ptr a => simp [storeValue] at h
          | float b => simp [storeValue] at h
          | poison => simp [storeValue] at h
      | ptr => cases v <;> simp [storeValue] at h
      | void => cases v <;> simp [storeValue] at h
      | vec m e => cases v <;> simp [storeValue] at h
      | array m e => cases v <;> simp [storeValue] at h
      | struct name bytes => cases v <;> simp [storeValue] at h
      | double => cases v <;> simp [storeValue] at h
  | void => cases v <;> simp [storeValue] at h
  | array n e => cases v <;> simp [storeValue] at h
  | struct name bytes => cases v <;> simp [storeValue] at h
  | double =>
      cases v with
      | float b =>
          simp only [storeValue, Option.some.injEq] at h
          subst h
          simp only [storeMem]
      | int w x => simp [storeValue] at h
      | ptr a => simp [storeValue] at h
      | vec n' w' lanes => simp [storeValue] at h
      | vecPoison n' w' lanes => simp [storeValue] at h
      | poison => simp [storeValue] at h

theorem exec_pureInstrT (calls : Calls) (s : State) (i : Instr)
    (k : State → Tree Ev Outcome) (r : Option Outcome)
    (hmem : ∀ s', evalInstr calls s i = some s' → s'.mem = s.mem)
    (hok : ∀ s', evalInstr calls s i = some s' → Exec calls (k s') s'.mem r)
    (hub : evalInstr calls s i = none → r = some Outcome.ub) :
    Exec calls (pureInstrT calls s i k) s.mem r := by
  cases hE : evalInstr calls s i with
  | none =>
      rw [hub hE]
      simp only [pureInstrT, hE]
      exact Exec.ub
  | some s' =>
      simp only [pureInstrT, hE]
      have h := hok s' hE
      rw [hmem s' hE] at h
      exact h

theorem exec_instrT_load (calls : Calls) (s : State) (d : String) (ty : Ty) (p : Operand)
    (k : State → Tree Ev Outcome) (r : Option Outcome)
    (hok : ∀ s', evalInstr calls s (.load d ty p) = some s' →
      Exec calls (k s') s'.mem r)
    (hub : evalInstr calls s (.load d ty p) = none → r = some Outcome.ub) :
    Exec calls (instrT calls s (.load d ty p) k) s.mem r := by
  cases hOp : evalOperand s p with
  | none =>
      have hE : evalInstr calls s (.load d ty p) = none := by simp [evalInstr, hOp]
      rw [hub hE]
      simp only [instrT, hOp]
      exact Exec.ub
  | some v =>
      cases v with
      | poison => simp [evalOperand_ne_poison] at hOp
      | int w x =>
          have hE : evalInstr calls s (.load d ty p) = none := by simp [evalInstr, hOp]
          rw [hub hE]
          simp only [instrT, hOp]
          exact Exec.ub
      | float b =>
          have hE : evalInstr calls s (.load d ty p) = none := by simp [evalInstr, hOp]
          rw [hub hE]
          simp only [instrT, hOp]
          exact Exec.ub
      | vec n' w' lanes =>
          have hE : evalInstr calls s (.load d ty p) = none := by simp [evalInstr, hOp]
          rw [hub hE]
          simp only [instrT, hOp]
          exact Exec.ub
      | vecPoison n' w' lanes =>
          have hE : evalInstr calls s (.load d ty p) = none := by simp [evalInstr, hOp]
          rw [hub hE]
          simp only [instrT, hOp]
          exact Exec.ub
      | ptr addr =>
          cases hL : loadValue s.mem ty addr with
          | none =>
              have hE : evalInstr calls s (.load d ty p) = none := by
                simp [evalInstr, hOp, hL]
              rw [hub hE]
              simp only [instrT, hOp]
              refine Exec.load ?_
              simp only [hL]
              exact Exec.ub
          | some val =>
              have hE : evalInstr calls s (.load d ty p) = some (s.bind d val) := by
                simp [evalInstr, hOp, hL]
              simp only [instrT, hOp]
              refine Exec.load ?_
              simp only [hL]
              simpa [State.bind] using hok (s.bind d val) hE

theorem exec_instrT_store (calls : Calls) (s : State) (ty : Ty) (v p : Operand)
    (k : State → Tree Ev Outcome) (r : Option Outcome)
    (hok : ∀ s', evalInstr calls s (.store ty v p) = some s' →
      Exec calls (k s') s'.mem r)
    (hub : evalInstr calls s (.store ty v p) = none → r = some Outcome.ub) :
    Exec calls (instrT calls s (.store ty v p) k) s.mem r := by
  cases hv : evalOperand s v with
  | none =>
      have hE : evalInstr calls s (.store ty v p) = none := by simp [evalInstr, hv]
      rw [hub hE]
      simp only [instrT, hv]
      exact Exec.ub
  | some vv =>
      cases hp : evalOperand s p with
      | none =>
          have hE : evalInstr calls s (.store ty v p) = none := by
            simp [evalInstr, hv, hp]
          rw [hub hE]
          simp only [instrT, hv, hp]
          exact Exec.ub
      | some pv =>
          cases pv with
          | poison => simp [evalOperand_ne_poison] at hp
          | float b =>
              have hE : evalInstr calls s (.store ty v p) = none := by
                simp [evalInstr, hv, hp]
              rw [hub hE]
              simp only [instrT, hv, hp]
              exact Exec.ub
          | int w x =>
              have hE : evalInstr calls s (.store ty v p) = none := by
                simp [evalInstr, hv, hp]
              rw [hub hE]
              simp only [instrT, hv, hp]
              exact Exec.ub
          | vec n w x =>
              have hE : evalInstr calls s (.store ty v p) = none := by
                simp [evalInstr, hv, hp]
              rw [hub hE]
              simp only [instrT, hv, hp]
              exact Exec.ub
          | vecPoison n w x =>
              have hE : evalInstr calls s (.store ty v p) = none := by
                simp [evalInstr, hv, hp]
              rw [hub hE]
              simp only [instrT, hv, hp]
              exact Exec.ub
          | ptr addr =>
              cases hS : storeValue s ty vv addr with
              | none =>
                  have hE : evalInstr calls s (.store ty v p) = none := by
                    simp [evalInstr, hv, hp, hS]
                  rw [hub hE]
                  simp only [instrT, hv, hp]
                  refine Exec.store ?_
                  simp only [hS]
                  exact Exec.ub
              | some s' =>
                  have hE : evalInstr calls s (.store ty v p) = some s' := by
                    simp [evalInstr, hv, hp, hS]
                  simp only [instrT, hv, hp]
                  refine Exec.store ?_
                  simp only [hS]
                  have h := hok s' hE
                  rw [storeValue_mem s ty vv addr s' hS] at h
                  exact h

theorem exec_instrT_call (calls : Calls) (hpure : PureEnv calls) (s : State)
    (d : String) (retTy : Ty) (callee : String) (args : List (Ty × Operand))
    (k : State → Tree Ev Outcome) (r : Option Outcome)
    (hok : ∀ s', evalInstr calls s (.call d retTy callee args) = some s' →
      Exec calls (k s') s'.mem r)
    (hub : evalInstr calls s (.call d retTy callee args) = none →
      r = some Outcome.ub) :
    Exec calls (instrT calls s (.call d retTy callee args) k) s.mem r := by
  cases ha : evalOperands s args with
  | none =>
      have hE : evalInstr calls s (.call d retTy callee args) = none := by
        simp [evalInstr, ha]
      rw [hub hE]
      simp only [instrT, ha]
      exact Exec.ub
  | some vs =>
      cases hC : calls callee vs s.mem s.next with
      | none =>
          have hret : retAt calls callee vs = none := by
            simp only [retAt, ← hpure.1 callee vs s.mem s.next [] 1, hC]
            rfl
          have hE : evalInstr calls s (.call d retTy callee args) = none := by
            simp [evalInstr, ha, hC]
          rw [hub hE]
          simp only [instrT, ha]
          refine Exec.call hpure ?_
          simp only [hret]
          exact Exec.ub
      | some out =>
          have hret : retAt calls callee vs = some out.ret := by
            simp only [retAt, ← hpure.1 callee vs s.mem s.next [] 1, hC]
            rfl
          obtain ⟨hm, hn⟩ := hpure.2 callee vs s.mem s.next out hC
          have hE : evalInstr calls s (.call d retTy callee args) =
              some (s.bind d out.ret) := by
            simp only [evalInstr, ha, hC, hm, hn, State.bind]
          simp only [instrT, ha]
          refine Exec.call hpure ?_
          simp only [hret]
          exact hok (s.bind d out.ret) hE

/-- A void call is the same event with the answer discarded: under a `PureEnv`
environment the caller's state is unchanged, so the continuation is entered where
it was. -/
theorem exec_instrT_callVoid (calls : Calls) (hpure : PureEnv calls) (s : State)
    (callee : String) (args : List (Ty × Operand))
    (k : State → Tree Ev Outcome) (r : Option Outcome)
    (hok : ∀ s', evalInstr calls s (.callVoid callee args) = some s' →
      Exec calls (k s') s'.mem r)
    (hub : evalInstr calls s (.callVoid callee args) = none →
      r = some Outcome.ub) :
    Exec calls (instrT calls s (.callVoid callee args) k) s.mem r := by
  cases ha : evalOperands s args with
  | none =>
      have hE : evalInstr calls s (.callVoid callee args) = none := by
        simp [evalInstr, ha]
      rw [hub hE]
      simp only [instrT, ha]
      exact Exec.ub
  | some vs =>
      cases hC : calls callee vs s.mem s.next with
      | none =>
          have hret : retAt calls callee vs = none := by
            simp only [retAt, ← hpure.1 callee vs s.mem s.next [] 1, hC]
            rfl
          have hE : evalInstr calls s (.callVoid callee args) = none := by
            simp [evalInstr, ha, hC]
          rw [hub hE]
          simp only [instrT, ha]
          refine Exec.call hpure ?_
          simp only [hret]
          exact Exec.ub
      | some out =>
          have hret : retAt calls callee vs = some out.ret := by
            simp only [retAt, ← hpure.1 callee vs s.mem s.next [] 1, hC]
            rfl
          obtain ⟨hm, hn⟩ := hpure.2 callee vs s.mem s.next out hC
          have hE : evalInstr calls s (.callVoid callee args) = some s := by
            simp only [evalInstr, ha, hC, hm, hn]
          simp only [instrT, ha]
          refine Exec.call hpure ?_
          simp only [hret]
          exact hok s hE

/-! ### Straight-line code -/

/-- Straight-line code: the tree's handler follows the state the run reaches.
The leading `phi` run is silent — it selects and installs bindings, with no
event and no memory effect — so it is one step of the induction. -/
theorem exec_codeTFrom (calls : Calls) (hpure : PureEnv calls) :
    ∀ (is : List Instr) (pend : List (String × Value)) (s : State)
      (k : State → Tree Ev Outcome) (r : Option Outcome),
      (∀ s', denoteRun calls pend is s = some s' → Exec calls (k s') s'.mem r) →
      (denoteRun calls pend is s = none → r = some Outcome.ub) →
      Exec calls (codeTFrom calls pend is s k) s.mem r
  | [], pend, s, k, r, hok, _ => by
      simp only [codeTFrom]
      have h := hok (s.bindAll pend) rfl
      rwa [show (s.bindAll pend).mem = s.mem from State.bindAll_mem s pend] at h
  | i :: is, pend, s, k, r, hok, hub => by
      by_cases hphi : i.isPhi = true
      · obtain ⟨d, ty, inc, rfl⟩ : ∃ d ty inc, i = .phi d ty inc := by
          cases i with
          | phi d ty inc => exact ⟨d, ty, inc, rfl⟩
          | _ => simp_all [Instr.isPhi]
        have hcodeT : codeTFrom calls pend (.phi d ty inc :: is) s k
            = (match phiSelect s inc with
               | some v => codeTFrom calls (pend ++ [(d, v)]) is s k
               | none => ubT) := rfl
        have hrun : denoteRun calls pend (.phi d ty inc :: is) s
            = (match phiSelect s inc with
               | some v => denoteRun calls (pend ++ [(d, v)]) is s
               | none => none) := rfl
        rw [hcodeT]
        cases hsel : phiSelect s inc with
        | none =>
            rw [hub (by rw [hrun]; simp only [hsel])]
            exact Exec.ub
        | some v =>
            exact exec_codeTFrom calls hpure is (pend ++ [(d, v)]) s k r
              (fun s' h' => hok s' (by rw [hrun]; simp only [hsel]; exact h'))
              (fun h' => hub (by rw [hrun]; simp only [hsel]; exact h'))
      · have hi : i.isPhi = false := by
          cases i <;> simp_all [Instr.isPhi]
        rw [codeTFrom_cons_of hi]
        rw [← show (s.bindAll pend).mem = s.mem from State.bindAll_mem s pend]
        have hokK : ∀ s1, evalInstr calls (s.bindAll pend) i = some s1 →
            Exec calls (codeTFrom calls [] is s1 k) s1.mem r := by
          intro s1 h1
          exact exec_codeTFrom calls hpure is [] s1 k r
            (fun s' h2 => hok s' (by rw [denoteRun_cons_of hi, h1]; dsimp only; exact h2))
            (fun h2 => hub (by rw [denoteRun_cons_of hi, h1]; dsimp only; exact h2))
        have hubK : evalInstr calls (s.bindAll pend) i = none → r = some Outcome.ub := by
          intro h1
          exact hub (by rw [denoteRun_cons_of hi, h1])
        show Exec calls
          (instrT calls (s.bindAll pend) i (fun s' => codeTFrom calls [] is s' k))
          (s.bindAll pend).mem r
        cases i with
      | ptrtoint d v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.ptrtoint d v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.ptrtoint d v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | inttoptr d v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.inttoptr d v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.inttoptr d v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | uitofp d wIn v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.uitofp d wIn v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.uitofp d wIn v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | fmul d a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.fmul d a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.fmul d a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | fdiv d a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.fdiv d a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.fdiv d a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | fneg d v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.fneg d v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.fneg d v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | fcmp d pred a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.fcmp d pred a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.fcmp d pred a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | bitcastToInt d v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.bitcastToInt d v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.bitcastToInt d v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | bitcastToDouble d v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.bitcastToDouble d v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.bitcastToDouble d v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh)
              (by intro c a hh; cases hh) h) hokK hubK
      | phi d ty inc => simp only [Instr.isPhi] at hi; cases hi
      | load d ty p => exact exec_instrT_load calls (s.bindAll pend) d ty p _ r hokK hubK
      | store ty v p => exact exec_instrT_store calls (s.bindAll pend) ty v p _ r hokK hubK
      | gep d elemTy base off => exact exec_pureInstrT calls (s.bindAll pend) (.gep d elemTy base off) _ r (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.gep d elemTy base off) s' (by intro ty v p hh; cases hh) (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | call d rt c args => exact exec_instrT_call calls hpure (s.bindAll pend) d rt c args _ r hokK hubK
      | callVoid c args => exact exec_instrT_callVoid calls hpure (s.bindAll pend) c args _ r hokK hubK
      | binop d op w a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.binop d op w a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.binop d op w a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | icmp d pr w a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.icmp d pr w a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.icmp d pr w a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | icmpPtr d pr a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.icmpPtr d pr a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.icmpPtr d pr a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | icmpVec d pr n w a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.icmpVec d pr n w a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.icmpVec d pr n w a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | binopVec d op n w a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.binopVec d op n w a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.binopVec d op n w a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | bitcastMask d n v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.bitcastMask d n v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.bitcastMask d n v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | extractelement d n w v idx =>
          exact exec_pureInstrT calls (s.bindAll pend) (.extractelement d n w v idx) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.extractelement d n w v idx) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | insertelement d n w v elt idx =>
          exact exec_pureInstrT calls (s.bindAll pend) (.insertelement d n w v elt idx) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.insertelement d n w v elt idx) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | shuffleVec d n w a b mask =>
          exact exec_pureInstrT calls (s.bindAll pend) (.shuffleVec d n w a b mask) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.shuffleVec d n w a b mask) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | vecBitcast d n w m jw v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.vecBitcast d n w m jw v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.vecBitcast d n w m jw v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | select d ty c a b =>
          exact exec_pureInstrT calls (s.bindAll pend) (.select d ty c a b) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.select d ty c a b) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | trunc d wi wo v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.trunc d wi wo v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.trunc d wi wo v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | zext d wi wo v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.zext d wi wo v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.zext d wi wo v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | sext d wi wo v =>
          exact exec_pureInstrT calls (s.bindAll pend) (.sext d wi wo v) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.sext d wi wo v) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK
      | alloca d ty al =>
          exact exec_pureInstrT calls (s.bindAll pend) (.alloca d ty al) _ r
            (fun s' h => evalInstr_mem_of_not_store_or_call calls (s.bindAll pend) (.alloca d ty al) s'
              (by intro ty v p hh; cases hh)
              (by intro d rt c a hh; cases hh) (by intro c a hh; cases hh) h) hokK hubK


/-- Straight-line code: the tree's handler follows the state the run reaches. -/
theorem exec_codeT (calls : Calls) (hpure : PureEnv calls) :
    ∀ (is : List Instr) (s : State) (k : State → Tree Ev Outcome)
      (r : Option Outcome),
      (∀ s', denoteCode calls is s = some s' → Exec calls (k s') s'.mem r) →
      (denoteCode calls is s = none → r = some Outcome.ub) →
      Exec calls (codeT calls is s k) s.mem r := by
  intro is s k r hok hub
  exact exec_codeTFrom calls hpure is [] s k r hok hub

/-! ### Terminators -/

/-- A jump from `execTerm` keeps the memory. -/
theorem execTerm_jump_mem (s : State) (t : Term) (s' : State)
    (h : execTerm s t = .jump s') : s'.mem = s.mem := by
  cases t with
  | ret ty v =>
      cases ty <;> cases v <;>
        (simp only [execTerm] at h
         try split at h
         all_goals simp_all)
  | br dest => simp only [execTerm] at h; cases h; rfl
  | condbr c tb fb =>
      cases hOp : evalOperand s c with
      | none => simp [execTerm, hOp] at h
      | some v =>
          cases v with
          | poison => simp [evalOperand_ne_poison] at hOp
          | ptr a => simp [execTerm, hOp] at h
          | float b => simp [execTerm, hOp] at h
          | vec n w x => simp [execTerm, hOp] at h
          | vecPoison n w x => simp [execTerm, hOp] at h
          | int w b =>
              cases w with
              | zero => simp [execTerm, hOp] at h
              | succ w' =>
                  cases w' with
                  | zero =>
                      by_cases h1 : b = (1 : BitVec 1)
                      · simp only [execTerm, hOp, if_pos h1] at h
                        cases h
                        rfl
                      · by_cases h0 : b = (0 : BitVec 1)
                        · simp only [execTerm, hOp, if_neg h1, if_pos h0] at h
                          cases h
                          rfl
                        · simp only [execTerm, hOp, if_neg h1, if_neg h0] at h
                          exact absurd h (by simp)
                  | succ w'' => simp [execTerm, hOp] at h
  | switch ty v d cs =>
      simp only [execTerm] at h
      repeat' split at h
      all_goals (cases h <;> try rfl)
  | unreachable => simp [execTerm] at h

theorem exec_termT (calls : Calls) (n : Nat) (f : Function) (s : State) (t : Term)
    (hIH : ∀ (f : Function) (s : State),
      Exec calls (runT calls n f s) s.mem (runFuel calls n f s)) :
    Exec calls (termT s (fun s' => tau (runT calls n f s')) t) s.mem
      (match execTerm s t with
       | .ub => some Outcome.ub
       | .ret v s' => some (.ret v s'.mem)
       | .jump s' => runFuel calls n f s') := by
  cases h : execTerm s t with
  | ub => simp only [termT, h]; exact Exec.ub
  | ret v s' => simp only [termT, h]; exact Exec.ret
  | jump s' =>
      simp only [termT, h]
      have hm : s'.mem = s.mem := execTerm_jump_mem s t s' h
      have h2 := hIH f s'
      rw [hm] at h2
      exact Exec.tau h2

/-! ### The whole run -/

theorem exec_runT (calls : Calls) (hpure : PureEnv calls) :
    ∀ (n : Nat) (f : Function) (s : State),
      Exec calls (runT calls n f s) s.mem (runFuel calls n f s) := by
  intro n
  induction n with
  | zero =>
      intro f s
      rw [runT_zero]
      exact Exec.timeout
  | succ n ih =>
      intro f s
      rw [runT_succ, runFuel_succ, step_unfold]
      cases hfind : f.findBlock s.pc with
      | none =>
          simp only [hfind]
          exact Exec.ub
      | some b =>
          simp only [hfind]
          have hcont : ∀ (s0 : State), Exec calls
              (termT s0 (fun s'' => tau (runT calls n f s'')) b.term) s0.mem
              (match execTerm s0 b.term with
               | .ub => some Outcome.ub
               | .ret v s'' => some (.ret v s''.mem)
               | .jump s'' => runFuel calls n f s'') :=
            fun s0 => exec_termT calls n f s0 b.term ih
          cases hD : denoteCode calls b.instrs s with
          | none =>
              simp only [hD]
              exact exec_codeT calls hpure b.instrs s _ (some Outcome.ub)
                (fun s0 h0 => by rw [hD] at h0; exact absurd h0 (by simp))
                (fun _ => rfl)
          | some s' =>
              cases hT : execTerm s' b.term with
              | ub =>
                  simp only [hD, hT]
                  exact exec_codeT calls hpure b.instrs s _ (some Outcome.ub)
                    (fun s0 h0 => by
                      rw [hD] at h0
                      simp only [Option.some.injEq] at h0
                      subst s0
                      simpa only [hT] using hcont s')
                    (fun _ => rfl)
              | ret v s'' =>
                  simp only [hD, hT]
                  exact exec_codeT calls hpure b.instrs s _ (some (.ret v s''.mem))
                    (fun s0 h0 => by
                      rw [hD] at h0
                      simp only [Option.some.injEq] at h0
                      subst s0
                      simpa only [hT] using hcont s')
                    (fun h0 => by rw [hD] at h0; exact absurd h0 (by simp))
              | jump s'' =>
                  simp only [hD, hT]
                  exact exec_codeT calls hpure b.instrs s _ (runFuel calls n f s'')
                    (fun s0 h0 => by
                      rw [hD] at h0
                      simp only [Option.some.injEq] at h0
                      subst s0
                      simpa only [hT] using hcont s')
                    (fun h0 => by rw [hD] at h0; exact absurd h0 (by simp))

end LeanLLVM.ITree
