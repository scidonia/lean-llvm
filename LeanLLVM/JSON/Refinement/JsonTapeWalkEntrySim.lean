/-
The walk's simulation relation at its real entry, and the phase algebra that
composes the cutpoint surface into a returning summary with a fuel bound.

`probes/install/ir/tape-flat-walk.ll` is the pinned nopol walk.  Its unlabelled
entry block is named by the parser's own free-label rule
(`LeanLLVM/Parser.lean`), and the entry's prologue is computed symbolically from
the parsed text's instruction list: the eight allocations, the two `memset`s,
the stores that initialise the container frame and the error record, and the
guard `icmp ugt i64 %2, zext %36`.  The guard-true edge enters block 39, whose
`umin` lowering leaves the window bound in `%40`; block 45's `39`-arm `phi` run
then binds the dispatch registers, and the cutpoint surface's relation holds at
the resulting state.

Two entry variants are stated: the guard-true path that reaches block 45, and
the guard-false path into block 43, whose `phi` lists only the removed original
label and the loop label, so the edge selects no incoming and the step is
undefined.

The phase algebra is stated over the cutpoint surface's own theorems rather than
re-deriving them: a `WalkPhase` is a prefix segment that reaches a state where
`WalkFrame` holds, and a `WalkSummary` is a completed run that returns a status
word.  The cutpoint chains are transported from `walkCutFunction` to the real
function by the one place `step` consults, `Function.findBlock`, and the fuel
bound composes through `runFuel_mono_le`.

The module is deliberately one file: the prologue literal, the parse
correspondence guards and the summary algebra share one 55,919-byte fixture
correspondence, and a second module would duplicate the literal and re-parse the
fixture.  The correspondence between the literal AST and the parsed text is an
elaboration-time `#guard` set, not a kernel parse: a kernel-time `parseModule`
over the whole fixture is not viable (see `JsonTapeEntryIR.lean`).
-/
import LeanLLVM.JSON.Refinement.JsonTapeWalkIR
import LeanLLVM.Refinement.BlockEval
import LeanLLVM.Parser

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace LeanLLVM.Refinement.JsonTapeWalkEntrySim

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.JsonTapeWalkIR

/-! ### The real entry's AST -/

/-- The unlabelled entry block's synthesized name: the smallest decimal that
appears neither as a token nor as a `%`-register anywhere in the function body.
The fixture's lines 130, 137 and 138 carry `%14`, the removed original label,
so `14` is not free; `581` is. -/
def walkEntryLabel : String := "581"

/-- The entry block, transcribed from the fixture's `define` body. -/
def blockEntry : Block :=
  { name := walkEntryLabel,
    instrs :=
      [ .alloca "%15" (.int 32) 4, .alloca "%16" (.int 64) 8,
        .alloca "%17" (.int 32) 4, .alloca "%18" (.int 64) 8,
        .alloca "%19" (.int 64) 8, .alloca "%20" (.array 520 (.int 8)) 16,
        .alloca "%21" (.struct "OdCur" 1192) 8,
        .alloca "%22" (.struct "Err" 24) 8,
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 8#64)), (.ptr, .reg "%19")],
        .store (.int 64) (.imm (.int 64 0#64)) (.reg "%19"),
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 520#64)), (.ptr, .reg "%20")],
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 1192#64)), (.ptr, .reg "%21")],
        .callVoid "llvm.lifetime.start.p0"
          [(.int 64, .imm (.int 64 24#64)), (.ptr, .reg "%22")],
        .gep "%23" (.int 8) (.reg "%13") (.imm (.int 64 4#64)),
        .gep "%24" (.int 8) (.reg "%13") (.imm (.int 64 8#64)),
        .gep "%25" (.int 8) (.reg "%8") (.imm (.int 64 8#64)),
        .callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 0#8)),
           (.int 64, .imm (.int 64 16#64)), (.int 1, .imm (.int 1 0#1))],
        .load "%26" (.int 64) (.reg "%25"),
        .store (.int 32) (.imm (.int 32 1#32)) (.reg "%22"),
        .gep "%27" (.int 8) (.reg "%22") (.imm (.int 64 8#64)),
        .store (.int 64) (.imm (.int 64 0#64)) (.reg "%27"),
        .gep "%28" (.int 8) (.reg "%22") (.imm (.int 64 16#64)),
        .store .ptr (.global "@.str") (.reg "%28"),
        .callVoid "llvm.memset.p0.i64"
          [(.ptr, .reg "%21"), (.int 8, .imm (.int 8 0#8)),
           (.int 64, .imm (.int 64 1192#64)), (.int 1, .imm (.int 1 0#1))],
        .gep "%29" (.int 8) (.reg "%21") (.imm (.int 64 8#64)),
        .store (.int 64) (.reg "%2") (.reg "%29"),
        .gep "%30" (.int 8) (.reg "%21") (.imm (.int 64 16#64)),
        .store .ptr (.reg "%3") (.reg "%30"),
        .gep "%31" (.int 8) (.reg "%21") (.imm (.int 64 24#64)),
        .store (.int 64) (.imm (.int 64 0xffffffffffffffff#64)) (.reg "%31"),
        .gep "%32" (.int 8) (.reg "%21") (.imm (.int 64 1112#64)),
        .store .ptr (.reg "%22") (.reg "%32"),
        .gep "%33" (.int 8) (.reg "%1") (.imm (.int 64 0xffffffffffffffff#64)),
        .gep "%34" (.int 8) (.reg "%1") (.imm (.int 64 1#64)),
        .gep "%35" (.int 8) (.reg "%9") (.imm (.int 64 8#64)),
        .load "%36" (.int 32) (.reg "%3"),
        .zext "%37" 32 64 (.reg "%36"),
        .icmp "%38" .ugt 64 (.reg "%2") (.reg "%37") ],
    term := .condbr (.reg "%38") "39" "43" }

/-- The guard-true successor, transcribed from the fixture. -/
def block39 : Block :=
  { name := "39",
    instrs :=
      [ .icmp "%40c" .ult 64 (.reg "%26") (.imm (.int 64 520#64)),
        .select "%40" (.int 64) (.reg "%40c") (.reg "%26")
          (.imm (.int 64 520#64)),
        .gep "%41" (.int 8) (.reg "%21") (.imm (.int 64 32#64)),
        .trunc "%42" 64 32 (.reg "%40") ],
    term := .br "45" }

/-- The real function's block list: the entry and the guard block ahead of the
retained cutpoint blocks. -/
def walkRealBlocks : List Block := blockEntry :: block39 :: walkCutBlocks

/-- The real function, as the entry theorems state it. -/
def walkRealFunction : Function :=
  { walkCutFunction with blocks := walkRealBlocks }


/-- The first definition of a parsed module with this name. -/
def functionNamedOf (m : Module) (name : String) : Option Function :=
  m.functions.find? (fun f => f.name = name)

/-- The pinned text's own parse, read through the first function. -/
def parsedWalkFunction : Option Function :=
  (parseModule walkCutSrc).toOption.bind
    (functionNamedOf · "leanllvm_json_walk_flat_nopol")

/-! ### The parse correspondence

The literal AST above and the parsed 55,919-byte fixture are tied at
elaboration time: the parsed function has 134 blocks, its entry block is the
literal `blockEntry`, and every block the literal list names parses to that same
block.  The mutation changes the entry's guard-false successor and checks the
equality notices, so the correspondence is not vacuous. -/

#guard decide (parsedWalkFunction.map (fun f => f.blocks.length) = some 134)
#guard decide (parsedWalkFunction.map
  (fun f => (f.name, f.retTy, f.params)) =
  some (walkCutFunction.name, walkCutFunction.retTy, walkCutFunction.params))
#guard decide (parsedWalkFunction.map
  (fun f => (f.blocks.head?).map (·.name)) = some (some walkEntryLabel))
#guard decide (parsedWalkFunction.map
  (fun f => walkRealBlocks.all (fun b => decide (f.findBlock b.name = some b)))
  = some true)
#guard decide (parsedWalkFunction.map
  (fun f => (f.findBlock "39").isSome) = some true)
#guard decide (parsedWalkFunction.map
  (fun f => (f.findBlock "45").isSome) = some true)
#guard decide (block45.instrs.take 7 |>.all (fun i => i.isPhi))
#guard decide (block45.instrs.length = 9)

/-- The fixture with the entry's guard-false edge redirected to block 45: the
parse-correspondence control. -/
def walkEntrySrcMutated : String :=
  walkCutSrc.replace "br i1 %38, label %39, label %43"
                   "br i1 %38, label %39, label %45"

#guard decide (((parseModule walkEntrySrcMutated).toOption.bind
  (functionNamedOf · "leanllvm_json_walk_flat_nopol") |>.map
    (fun f => decide ((f.findBlock walkEntryLabel) = some blockEntry))) ≠ some true)

/-! ### Postcondition structures -/

/-- The entry prologue's postcondition: the eight allocation cells, the loaded
window, the guard's three registers, the cursor slot's initialised word, and the
entry array's bytes. -/
structure EntryRun (ep : List Nat) (n : Nat) (epA : Nat)
    (errA a8 : Nat) (w8 : BitVec 64) (next0 : Nat) (s0 s' : State) : Prop where
  hpc : s'.pc = s0.pc
  hpre : s'.pre = s0.pre
  hnext : s'.next = next0 + 1768
  h15 : lookupName s'.env "%15" = some (.ptr next0)
  h16 : lookupName s'.env "%16" = some (.ptr (next0 + 4))
  h17 : lookupName s'.env "%17" = some (.ptr (next0 + 12))
  h18 : lookupName s'.env "%18" = some (.ptr (next0 + 16))
  h19 : lookupName s'.env "%19" = some (.ptr (next0 + 24))
  h20 : lookupName s'.env "%20" = some (.ptr (next0 + 32))
  h21 : lookupName s'.env "%21" = some (.ptr (next0 + 552))
  h22 : lookupName s'.env "%22" = some (.ptr (next0 + 1744))
  h23 : lookupName s'.env "%23" = some (.ptr (errA + 4))
  h24 : lookupName s'.env "%24" = some (.ptr (errA + 8))
  h25 : lookupName s'.env "%25" = some (.ptr (a8 + 8))
  h26 : lookupName s'.env "%26" = some (.int 64 w8)
  h36 : lookupName s'.env "%36" =
    some (.int 32 (BitVec.ofNat 32 (epAt ep n 0)))
  h37 : lookupName s'.env "%37" =
    some (.int 64 (BitVec.ofNat 64 (epAt ep n 0)))
  h38 : lookupName s'.env "%38" =
    some (.int 1 (if epAt ep n 0 < n then 1 else 0))
  hmem19 : readBytes s'.mem (next0 + 24) 8 = some (natToBytes 0 8)
  hepMem : ∀ j, j ≤ ep.length →
    readBytes s'.mem (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4)

/-- The memory half of `WalkSim`: the entry array, the escape cursor slot, the
record buffer and the container stack. -/
structure WalkFrame (m : Mem) (n : Nat) (ep : List Nat) (epA : Nat)
    (xslot xj o stkA : Nat) (w : WSt) : Prop where
  hepMem : ∀ j, j ≤ ep.length →
    readBytes m (epA + j * 4) 4 = some (natToBytes (epAt ep n j) 4)
  hxjMem : readBytes m xslot 8 = some (natToBytes xj 8)
  hbuf : RecordsAt m o w.out.reverse
  hstk : ∀ j, j + 1 < w.sp →
    readBytes m (stkA + (w.sp - 2 - j)) 1 = some (natToBytes (w.stk.getD j 0) 1)

/-- A prefix segment: `blocks` control steps from `s` reach a state where the
frame holds, with the continuation carried through untouched. -/
structure WalkPhase (calls : Calls) (f : Function) (s : State)
    (n : Nat) (ep : List Nat) (epA xslot xj o stkA : Nat)
    (blocks phases : Nat) where
  s' : State
  w' : WSt
  hrun : ∀ k, runFuel calls (blocks + k) f s = runFuel calls k f s'
  hframe : WalkFrame s'.mem n ep epA xslot xj o stkA w'
  hbound : blocks ≤ 16 * phases

/-- A completed run: a status word, a frame and a block count bounded by the
phase count. -/
structure WalkSummary (calls : Calls) (f : Function) (s : State)
    (n : Nat) (ep : List Nat) (epA xslot xj o stkA : Nat)
    (status : Nat) (w' : WSt) (blocks phases : Nat) where
  s' : State
  hrun : runFuel calls blocks f s =
    some (.ret (some (.int 32 (BitVec.ofNat 32 status))) s'.mem)
  hstatus : status = statusOk ∨ status = statusInvalid
  hframe : WalkFrame s'.mem n ep epA xslot xj o stkA w'
  hbound : blocks ≤ 16 * phases + 8

/-! ### The prologue run -/

/-- A `gep` at index `k` over a base pointer register: the offset is the
sign-extended index, and the destination is bound in a fresh environment. -/
theorem denoteCode_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} {k : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (hpos : (k.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 k)) :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + (k.signExtend 64).toNat)) :: env) s) := by
  have hb' : evalOperand (stateAt env s) (.reg base) = some (.ptr a) :=
    evalOperand_reg_of env s base (.ptr a) hb
  have ho' : evalOperand (stateAt env s) (.imm (.int 64 k)) = some (.int 64 k) := rfl
  refine denoteCode_cons_of calls _ is _ _ ?_
  simp only [evalInstr, hb', ho']
  rw [if_pos hpos]
  simp [State.bind, stateAt, Ty.sizeBytes]

/-! ### Preservation vocabulary

The environment half of a block's footprint is `BlockSemantics`'s
`denoteCode_lookupName`; the memory half is the classification below, read at
`denoteRun`'s three equations.  The close's returning tail then needs only the
addresses and byte counts of its writes, never a stored value. -/

/-- The registers a straight-line list does not define, from the list's own
`dst?` test. -/
theorem all_dst_ne {l : List Instr} {r : String}
    (h : l.all (fun i => i.dst? != some r) = true) : ∀ i ∈ l, i.dst? ≠ some r := by
  intro i hi
  simpa only [bne_iff_ne] using (List.all_eq_true.mp h i hi)

/-- Installing a group of bindings whose names are distinct: an installed name
reads back the value the group bound. -/
theorem lookupName_bindAll_nodup (s : State) :
    ∀ (bs : List (String × Value)) (r : String) (v : Value),
      (bs.map (·.1)).Nodup → (r, v) ∈ bs →
        lookupName (s.bindAll bs).env r = some v
  | [], r, v, _, hmem => by simp at hmem
  | (n, v') :: rest, r, v, hd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hd
      obtain ⟨hnot, hd'⟩ := hd
      have hnot' : ∀ p ∈ rest, p.1 ≠ n := by
        intro p hp hpn
        exact hnot (hpn ▸ List.mem_map_of_mem hp)
      rw [State.bindAll]
      rcases List.mem_cons.mp hmem with h | h
      · have hr : r = n := congrArg Prod.fst h
        have hv : v = v' := congrArg Prod.snd h
        rw [hr, hv]
        rw [lookupName_bindAll_of_ne (s.bind n v') rest hnot']
        simp [State.bind, lookupName]
      · exact lookupName_bindAll_nodup (s.bind n v') rest r v hd' h

/-- Installing a group of bindings none of which names `r` leaves `r` where it
was.  Stated on the group's key list, which is what a concrete call can decide. -/
theorem lookupName_bindAll_fresh (s : State) :
    ∀ (bs : List (String × Value)) (r : String), r ∉ bs.map (·.1) →
      lookupName (s.bindAll bs).env r = lookupName s.env r
  | [], r, _ => rfl
  | (n, v) :: rest, r, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      obtain ⟨h1, h2⟩ := h
      rw [State.bindAll, lookupName_bindAll_fresh (s.bind n v) rest r h2]
      simp only [State.bind, lookupName, if_neg (fun hh : n = r => h1 hh.symm)]

/-- The head binding of a group whose tail does not name `r` reads back. -/
theorem lookupName_bindAll_cons_self (s : State) (r : String) (v : Value)
    (rest : List (String × Value)) (h : r ∉ rest.map (·.1)) :
    lookupName ((s.bind r v).bindAll rest).env r = some v := by
  rw [lookupName_bindAll_fresh (s.bind r v) rest r h]
  simp only [State.bind, lookupName_cons_self]

/-- A register read of a non-marker value is the environment's lookup. -/
theorem lookupName_of_evalOperand_reg {s : State} {n : String} {v : Value}
    (h : evalOperand s (.reg n) = some v) (hv : v ≠ .poison := by intro hh; cases hh) :
    lookupName s.env n = some v := by
  cases hh : lookupName s.env n with
  | none => simp [evalOperand, hh] at h
  | some w =>
      cases w with
      | poison => simp [evalOperand, hh] at h
      | int w' x => simpa [evalOperand, hh] using h
      | ptr a => simpa [evalOperand, hh] using h
      | vec n' w' l => simpa [evalOperand, hh] using h
      | vecPoison n' w' l => simpa [evalOperand, hh] using h
      | float b => simpa [evalOperand, hh] using h

/-- Installing a group of bindings leaves the predecessor where it was. -/
theorem State.bindAll_pre (s : State) (bs : List (String × Value)) :
    (s.bindAll bs).pre = s.pre := by
  induction bs generalizing s with
  | nil => rfl
  | cons b rest ih => exact ih (s.bind b.1 b.2)

/-- An instruction that writes no memory.  Conservative: an unnamed
constructor is a write. -/
def memNeutral : Instr → Bool
  | .phi .. => true
  | .binop .. => true
  | .icmp .. => true
  | .icmpPtr .. => true
  | .select .. => true
  | .trunc .. => true
  | .zext .. => true
  | .sext .. => true
  | .ptrtoint .. => true
  | .inttoptr .. => true
  | .uitofp .. => true
  | .fmul .. => true
  | .fdiv .. => true
  | .fneg .. => true
  | .fcmp .. => true
  | .bitcastToInt .. => true
  | .bitcastToDouble .. => true
  | .load .. => true
  | .gep .. => true
  | .icmpVec .. => true
  | .binopVec .. => true
  | .bitcastMask .. => true
  | .extractelement .. => true
  | .insertelement .. => true
  | .shuffleVec .. => true
  | .vecBitcast .. => true
  | .callVoid c _ =>
      c == "llvm.lifetime.start.p0" || c == "llvm.lifetime.end.p0"
  | _ => false

theorem all_neutral_of_all {l : List Instr}
    (h : l.all memNeutral = true) : ∀ i ∈ l, memNeutral i = true :=
  fun i hi => List.all_eq_true.mp h i hi

/-- `Option.map` at a `some` result names a source whose image is that result. -/
theorem option_map_eq_some {α β : Type} {f : α → β} {o : Option α} {b : β}
    (h : Option.map f o = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- A neutral instruction leaves the memory where it was.  The two lifetime
markers are the only call this classification admits. -/
theorem evalInstr_mem_of_neutral (sub : Calls) (i : Instr) (s s' : State)
    (hm : memNeutral i = true) (h : evalInstr (walkCalls sub) s i = some s') :
    s'.mem = s.mem := by
  cases i <;> simp only [memNeutral] at hm <;> simp only [evalInstr] at h
  case callVoid c args =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | rfl
    · simp only [walkCalls] at h
      cases he : evalOperands s args with
      | none => rw [he] at h; exact absurd h (by simp)
      | some vs => simp only [he] at h; rw [← Option.some.inj h]
    · simp only [walkCalls] at h
      cases he : evalOperands s args with
      | none => rw [he] at h; exact absurd h (by simp)
      | some vs => simp only [he] at h; rw [← Option.some.inj h]
  case store ty v p => exact absurd hm (by decide)
  case call d ty c args => exact absurd hm (by decide)
  case alloca d ty al => exact absurd hm (by decide)
  case phi dst ty incoming =>
    obtain ⟨a, _, hb⟩ := option_map_eq_some h
    rw [← hb]
    rfl
  case icmpPtr dst pred lhs rhs =>
    repeat' (first | split at h | cases h)
    obtain ⟨a, _, hb⟩ := option_map_eq_some h
    rw [← hb]
    rfl
  all_goals
    ((repeat' (first | split at h | cases h)) <;> rfl)

/-- A neutral run leaves the memory where it was.  The leading `phi` run reads
one snapshot and installs bindings; the pending list is not memory. -/
theorem denoteRun_mem_of_neutral (sub : Calls) :
    ∀ (is : List Instr) (pend : List (String × Value)) (s s' : State),
      (∀ i ∈ is, memNeutral i = true) →
      denoteRun (walkCalls sub) pend is s = some s' → s'.mem = s.mem
  | [], pend, s, s', _, h => by
      simp only [denoteRun, Option.some.injEq] at h
      cases h
      exact State.bindAll_mem s pend
  | i :: is, pend, s, s', hm, h => by
      by_cases hphi : i.isPhi = true
      · obtain ⟨d, ty, inc, rfl⟩ : ∃ d ty inc, i = .phi d ty inc := by
          cases i with
          | phi d ty inc => exact ⟨d, ty, inc, rfl⟩
          | _ => simp_all [Instr.isPhi]
        simp only [denoteRun] at h
        cases hs : phiSelect s inc with
        | none => simp only [hs] at h; cases h
        | some v =>
            simp only [hs] at h
            exact denoteRun_mem_of_neutral sub is (pend ++ [(d, v)]) s s'
              (fun j hj => hm j (List.mem_cons_of_mem _ hj)) h
      · have hi : i.isPhi = false := by cases i <;> simp_all [Instr.isPhi]
        rw [denoteRun_cons_of hi] at h
        cases he : evalInstr (walkCalls sub) (s.bindAll pend) i with
        | none => simp only [he] at h; cases h
        | some s1 =>
            simp only [he] at h
            have h1 : s1.mem = (s.bindAll pend).mem :=
              evalInstr_mem_of_neutral sub i (s.bindAll pend) s1
                (hm i (List.mem_cons_self ..)) he
            have h2 : s'.mem = s1.mem :=
              denoteRun_mem_of_neutral sub is [] s1 s'
                (fun j hj => hm j (List.mem_cons_of_mem _ hj)) h
            rw [h2, h1, State.bindAll_mem]

/-- A neutral straight-line run leaves the memory where it was. -/
theorem denoteCode_mem_of_neutral (sub : Calls) (is : List Instr) (s s' : State)
    (hm : ∀ i ∈ is, memNeutral i = true)
    (h : denoteCode (walkCalls sub) is s = some s') : s'.mem = s.mem :=
  denoteRun_mem_of_neutral sub is [] s s' hm h

/-- Splitting a successful straight-line run at its first instruction. -/
theorem denoteCode_cons_some {calls : Calls} {i : Instr} {is : List Instr}
    {s sT : State} (hi : i.isPhi = false)
    (h : denoteCode calls (i :: is) s = some sT) :
    ∃ s', evalInstr calls s i = some s' ∧ denoteCode calls is s' = some sT := by
  have h' := h
  simp only [denoteCode] at h'
  rw [denoteRun_cons_of hi] at h'
  rw [show s.bindAll ([] : List (String × Value)) = s from rfl] at h'
  cases he : evalInstr calls s i with
  | none => simp only [he] at h'; cases h'
  | some s' =>
      simp only [he] at h'
      exact ⟨s', rfl, by simpa only [denoteCode] using h'⟩

/-- A terminator's jump moves neither the environment nor the memory. -/
theorem execTerm_jump_keeps {s s' : State} {t : Term}
    (h : execTerm s t = .jump s') : s'.env = s.env ∧ s'.mem = s.mem := by
  cases t <;> simp only [execTerm] at h <;>
    (repeat' (first | split at h | cases h)) <;>
    exact ⟨rfl, rfl⟩

/-- A terminator's return moves neither the environment nor the memory. -/
theorem execTerm_ret_keeps {s s' : State} {t : Term} {v : Option Value}
    (h : execTerm s t = .ret v s') : s'.env = s.env ∧ s'.mem = s.mem := by
  cases t <;> simp only [execTerm] at h <;>
    (repeat' (first | split at h | cases h)) <;>
    exact ⟨rfl, rfl⟩

/-- A block's step, read back as its body run and its terminator. -/
theorem step_jump_body {calls : Calls} {f : Function} {s s' : State} {b : Block}
    (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (h : LeanLLVM.step calls f s = .jump s') :
    ∃ sb, denoteCode calls b.instrs s = some sb ∧ execTerm sb b.term = .jump s' := by
  simp only [LeanLLVM.step, hpc, hfind] at h
  cases hc : denoteCode calls b.instrs s with
  | none => simp only [hc] at h; cases h
  | some sb =>
      simp only [hc] at h
      exact ⟨sb, rfl, h⟩

/-- The same, for a returning step. -/
theorem step_ret_body {calls : Calls} {f : Function} {s s' : State} {b : Block}
    {v : Option Value}
    (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (h : LeanLLVM.step calls f s = .ret v s') :
    ∃ sb, denoteCode calls b.instrs s = some sb ∧ execTerm sb b.term = .ret v s' := by
  simp only [LeanLLVM.step, hpc, hfind] at h
  cases hc : denoteCode calls b.instrs s with
  | none => simp only [hc] at h; cases h
  | some sb =>
      simp only [hc] at h
      exact ⟨sb, rfl, h⟩

/-- A jump at a block that does not define `r` leaves `r` where it was. -/
theorem step_jump_lookupName (sub : Calls) {f : Function} {s s' : State} {b : Block}
    {r : String} (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (hb : ∀ i ∈ b.instrs, i.dst? ≠ some r)
    (h : LeanLLVM.step (walkCalls sub) f s = .jump s') :
    lookupName s'.env r = lookupName s.env r := by
  obtain ⟨sb, hbody, hterm⟩ := step_jump_body hpc hfind h
  rw [(execTerm_jump_keeps hterm).1]
  exact LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub) b.instrs r
    hb s sb hbody

/-- A jump at a neutral block leaves the memory where it was. -/
theorem step_jump_mem_neutral (sub : Calls) {f : Function} {s s' : State} {b : Block}
    (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (hm : ∀ i ∈ b.instrs, memNeutral i = true)
    (h : LeanLLVM.step (walkCalls sub) f s = .jump s') :
    s'.mem = s.mem := by
  obtain ⟨sb, hbody, hterm⟩ := step_jump_body hpc hfind h
  rw [(execTerm_jump_keeps hterm).2]
  exact denoteCode_mem_of_neutral sub b.instrs s sb hm hbody

/-- A return at a neutral block leaves the memory where it was. -/
theorem step_ret_mem_neutral (sub : Calls) {f : Function} {s s' : State} {b : Block}
    {v : Option Value}
    (hpc : s.pc = b.name) (hfind : f.findBlock b.name = some b)
    (hm : ∀ i ∈ b.instrs, memNeutral i = true)
    (h : LeanLLVM.step (walkCalls sub) f s = .ret v s') :
    s'.mem = s.mem := by
  obtain ⟨sb, hbody, hterm⟩ := step_ret_body hpc hfind h
  rw [(execTerm_ret_keeps hterm).2]
  exact denoteCode_mem_of_neutral sub b.instrs s sb hm hbody

/-- `stateAt` at the state's own environment is the state. -/
theorem stateAt_self (s : State) : stateAt s.env s = s := by
  cases s
  rfl

/-- Block 39's four instructions: the lowered window minimum and the container
frame's stack pointer. -/
theorem block39_run
    (sub : Calls) (env : Env) (s : State) (n : Nat) (next0 : Nat) (o : Nat)
    (a21 : Nat) (w26 : BitVec 64) (hpc : s.pc = "39")
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h26 : lookupName env "%26" = some (.int 64 w26)) :
    ∃ s', denoteCode (walkCalls sub) block39.instrs (stateAt env s) = some s' ∧
      s'.mem = s.mem ∧ s'.pc = s.pc ∧ s'.pre = s.pre ∧
      lookupName s'.env "%40c" =
        some (.int 1 (if w26.toNat < 520 then 1 else 0)) ∧
      lookupName s'.env "%40" = some (.int 64 (if w26.toNat < 520 then w26 else 520#64)) ∧
      lookupName s'.env "%41" = some (.ptr (a21 + 32)) ∧
      lookupName s'.env "%42" =
        some (.int 32 (BitVec.ofNat 32 (if w26.toNat < 520 then w26.toNat else 520))) ∧
      (∀ r, r ≠ "%40c" → r ≠ "%40" → r ≠ "%41" → r ≠ "%42" →
        lookupName s'.env r = lookupName env r) := by
  let env1 : Env := ("%40c", .int 1 (if w26.toNat < 520 then (1 : BitVec 1) else 0)) :: env
  let env2 : Env :=
    ("%40", .int 64 (if w26.toNat < 520 then w26 else 520#64)) :: env1
  let env3 : Env := ("%41", .ptr (a21 + 32)) :: env2
  let env4 : Env :=
    ("%42", .int 32 (BitVec.ofNat 32
      ((if w26.toNat < 520 then w26 else 520#64).toNat % 2 ^ 32))) :: env3
  have hbit : evalICmp .ult w26 520#64 =
      (if w26.toNat < 520 then (1 : BitVec 1) else 0) := by
    by_cases h : w26.toNat < 520 <;>
      simp [evalICmp, BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : (520 : Nat) < 2 ^ 64), h]
  refine ⟨stateAt env4 s, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [block39]
    rw [denoteCode_icmp_ult_imm (c := 520#64) (x := w26) (ha := h26)]
    rw [denoteCode_select_bit_imm (c := "%40c") (a := "%26") (y := 520#64)
      (bb := evalICmp .ult w26 520#64) (x := w26)
      (hc := by simp [lookupName]) (ha := by simp [lookupName, h26])]
    rw [denoteCode_gep8_imm (k := 32#64) (a := a21) (base := "%21")
      (hb := by simp [lookupName, h21]) (hpos := by decide)]
    rw [denoteCode_trunc (wIn := 64) (wOut := 32) (v := "%40")
      (x := (if evalICmp .ult w26 520#64 = 1 then w26 else 520#64))
      (hv := by simp [lookupName])]
    simp only [denoteCode_nil, env1, env2, env3, env4, hbit]
    by_cases h : w26.toNat < 520 <;> simp [h]
  · show lookupName env4 "%40c" = _
    simp only [env1, env2, env3, env4, lookupName]
    by_cases h : w26.toNat < 520 <;> simp [h]
  · show lookupName env4 "%40" = _
    simp only [env1, env2, env3, env4, lookupName]
    by_cases h : w26.toNat < 520 <;> simp [h]
  · show lookupName env4 "%41" = _
    simp only [env1, env2, env3, env4, lookupName]
    simp
  · show lookupName env4 "%42" = _
    simp only [env1, env2, env3, env4, lookupName]
    by_cases h : w26.toNat < 520
    · simp only [h, if_pos]
      congr 1
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.mod_mod]
    · simp [h]
  · intro r h40c h40 h41 h42
    show lookupName env4 r = lookupName env r
    simp only [env4, env3, env2, env1, lookupName]
    rw [if_neg (fun hh => h42 hh.symm), if_neg (fun hh => h41 hh.symm),
        if_neg (fun hh => h40 hh.symm), if_neg (fun hh => h40c hh.symm)]

/-! ### The summary algebra -/

/-- The cutpoint surface gives `WalkSim`; the frame is its memory half. -/
theorem WalkFrame.of_walkSim {s : State} {n : Nat} {ep : List Nat}
    {epA xslot xj nxp o : Nat} {countReg : String} {winA stkA : Nat} {w : WSt}
    (h : WalkSim s n ep epA xslot xj nxp w o countReg winA stkA) :
    WalkFrame s.mem n ep epA xslot xj o stkA w :=
  ⟨h.hepMem, h.hxjMem, h.hbuf, h.hstk⟩

/-- `step` consults the function only through `findBlock`. -/
theorem step_walkCut_eq_walkReal
    (sub : Calls) (s : State)
    (h : walkCutFunction.findBlock s.pc = walkRealFunction.findBlock s.pc) :
    LeanLLVM.step (walkCalls sub) walkCutFunction s =
      LeanLLVM.step (walkCalls sub) walkRealFunction s := by
  simp only [LeanLLVM.step, h]

/-- The same, at a pc both functions carry identically: every cutpoint pc is a
literal of `walkCutBlocks`. -/
theorem step_walkCut_eq_walkReal_of_pc
    (sub : Calls) (s : State) (pc : String) (hpc : s.pc = pc)
    (h1 : pc ≠ walkEntryLabel) (h2 : pc ≠ "39") (h3 : pc ≠ "entry") :
    LeanLLVM.step (walkCalls sub) walkCutFunction s =
      LeanLLVM.step (walkCalls sub) walkRealFunction s := by
  have hs1 : s.pc ≠ walkEntryLabel := by rw [hpc]; exact h1
  have hs2 : s.pc ≠ "39" := by rw [hpc]; exact h2
  have hs3 : s.pc ≠ "entry" := by rw [hpc]; exact h3
  refine step_walkCut_eq_walkReal sub s ?_
  have h1' : ¬ (walkEntryLabel = s.pc) := fun h => hs1 h.symm
  have h2' : ¬ (("39" : String) = s.pc) := fun h => hs2 h.symm
  have h3' : ¬ (("entry" : String) = s.pc) := fun h => hs3 h.symm
  simp only [walkRealFunction, walkCutFunction, walkRealBlocks, Function.findBlock,
    findBlockList, blockEntry, block39, h1', h2', h3', ite_false]

/-- A phase followed by a tail summary is a summary. -/
def WalkSummary.cons_phase
    {calls : Calls} {f : Function} {s : State}
    {n : Nat} {ep : List Nat} {epA xslot xj o stkA : Nat}
    {w' : WSt} {status : Nat} {pb pp tb tp : Nat}
    (p : WalkPhase calls f s n ep epA xslot xj o stkA pb pp)
    (t : WalkSummary calls f p.s' n ep epA xslot xj o stkA status w' tb tp) :
    WalkSummary calls f s n ep epA xslot xj o stkA status w' (pb + tb) (pp + tp) where
  s' := t.s'
  hrun := (p.hrun tb).trans t.hrun
  hstatus := t.hstatus
  hframe := t.hframe
  hbound := by
    have hp := p.hbound
    have ht := t.hbound
    omega

/-! ### The real entry -/

/-- The guard-true entry, from block 39: the guard block's own run, then block
45's `39`-arm `phi` prefix, reaches the dispatch with the cutpoint relation. -/
theorem walk_entry_guarded_from_39
    (sub : Calls) (env : Env) (s0 : State)
    (ep : List Nat) (n nxp o winA : Nat) (epA : Nat) (errA a8 : Nat)
    (w8 : BitVec 64) (next0 : Nat)
    (hpc : s0.pc = "39") (hpre : s0.pre = some walkEntryLabel)
    (hrun : EntryRun ep n epA errA a8 w8 next0 s0 s0)
    (henv : env = s0.env)
    (h1 : lookupName env "%1" = some (.ptr winA))
    (h2 : lookupName env "%2" = some (.int 64 (BitVec.ofNat 64 n)))
    (h3 : lookupName env "%3" = some (.ptr epA))
    (h5 : lookupName env "%5" = some (.int 64 (BitVec.ofNat 64 nxp)))
    (h9 : lookupName env "%9" = some (.ptr o)) :
    ∃ s1 s2,
      LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .jump s1 ∧
      denoteCode (walkCalls sub) (block45.instrs.take 7) s1 = some s2 ∧
      s1.pc = "45" ∧ s1.pre = some "39" ∧
      s2.pc = "45" ∧ s2.pre = some "39" ∧
      WalkSim s2 n ep epA (next0 + 24) 0 nxp
        ⟨0, 0, 0, [], 0, []⟩ o "%52" winA (next0 + 32) ∧
      lookupName s2.env "%46" =
        some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))) ∧
      lookupName s2.env "%47" =
        some (.int 32 (BitVec.ofNat 32 (epAt ep n 0))) ∧
      lookupName s2.env "%48" = some (.int 64 1#64) ∧
      lookupName s2.env "%49" = some (.int 64 0#64) ∧
      lookupName s2.env "%52" = some (.int 64 0#64) := by
  obtain ⟨s', hbody39, hmem39, hpc39, hpre39, h40c, h40, h41, h42, hkeep⟩ :=
    block39_run sub env s0 n next0 o (next0 + 552) w8 hpc
      (by rw [henv]; exact hrun.h21) (by rw [henv]; exact hrun.h26)
  let s1 : State := { s' with pc := "45", pre := some s'.pc }
  have hfind39 : walkRealFunction.findBlock "39" = some block39 := by decide
  have hstep : LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .jump s1 := by
    have hh := step_at (calls := walkCalls sub) (f := walkRealFunction)
      (s := stateAt env s0) (s' := s') (b := block39)
      (by simpa [stateAt, block39] using hpc) hfind39 hbody39
    simpa only [block39, execTerm, s1] using hh
  have hpre1 : s1.pre = some "39" := by
    simp only [s1, hpc39, hpc]
  let spec46 : PhiSpec :=
    { dst := "%46", ty := LeanLLVM.Ty.int 64,
      incoming := [("39", .reg "%37"), ("233", .reg "%241")] }
  let spec47 : PhiSpec :=
    { dst := "%47", ty := LeanLLVM.Ty.int 32,
      incoming := [("39", .reg "%36"), ("233", .reg "%240")] }
  let spec48 : PhiSpec :=
    { dst := "%48", ty := LeanLLVM.Ty.int 64,
      incoming := [("39", .imm (.int 64 0x1#64)), ("233", .reg "%238")] }
  let spec49 : PhiSpec :=
    { dst := "%49", ty := LeanLLVM.Ty.int 64,
      incoming := [("39", .imm (.int 64 0x0#64)), ("233", .reg "%237")] }
  let spec50 : PhiSpec :=
    { dst := "%50", ty := LeanLLVM.Ty.int 32,
      incoming := [("39", .imm (.int 32 0x0#32)), ("233", .reg "%236")] }
  let spec51 : PhiSpec :=
    { dst := "%51", ty := LeanLLVM.Ty.int 8,
      incoming := [("39", .imm (.int 8 0x0#8)), ("233", .reg "%235")] }
  let spec52 : PhiSpec :=
    { dst := "%52", ty := LeanLLVM.Ty.int 64,
      incoming := [("39", .imm (.int 64 0x0#64)), ("233", .reg "%234")] }
  let vs : List (String × Value) :=
    [("%46", .int 64 (BitVec.ofNat 64 (epAt ep n 0))),
     ("%47", .int 32 (BitVec.ofNat 32 (epAt ep n 0))),
     ("%48", .int 64 0x1#64), ("%49", .int 64 0x0#64),
     ("%50", .int 32 0x0#32), ("%51", .int 8 0x0#8), ("%52", .int 64 0x0#64)]
  have h37 : lookupName s1.env "%37" =
      some (.int 64 (BitVec.ofNat 64 (epAt ep n 0))) :=
    (hkeep "%37" (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [henv]; exact hrun.h37)
  have h36 : lookupName s1.env "%36" =
      some (.int 32 (BitVec.ofNat 32 (epAt ep n 0))) :=
    (hkeep "%36" (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [henv]; exact hrun.h36)
  have hsel : PhiSelects s1 "39"
      [spec46, spec47, spec48, spec49, spec50, spec51, spec52] vs := by
    refine PhiSelects.cons (p := "39") (sp := spec46) (op := .reg "%37")
      (v := .int 64 (BitVec.ofNat 64 (epAt ep n 0))) (by decide)
      (LeanLLVM.evalOperand_reg_of h37) ?_
    refine PhiSelects.cons (p := "39") (sp := spec47) (op := .reg "%36")
      (v := .int 32 (BitVec.ofNat 32 (epAt ep n 0))) (by decide)
      (LeanLLVM.evalOperand_reg_of h36) ?_
    refine PhiSelects.cons (p := "39") (sp := spec48)
      (op := .imm (.int 64 0x1#64)) (v := .int 64 0x1#64) (by decide)
      (evalOperand_lit_of s1 64 0x1#64) ?_
    refine PhiSelects.cons (p := "39") (sp := spec49)
      (op := .imm (.int 64 0x0#64)) (v := .int 64 0x0#64) (by decide)
      (evalOperand_lit_of s1 64 0x0#64) ?_
    refine PhiSelects.cons (p := "39") (sp := spec50)
      (op := .imm (.int 32 0x0#32)) (v := .int 32 0x0#32) (by decide)
      (evalOperand_lit_of s1 32 0x0#32) ?_
    refine PhiSelects.cons (p := "39") (sp := spec51)
      (op := .imm (.int 8 0x0#8)) (v := .int 8 0x0#8) (by decide)
      (evalOperand_lit_of s1 8 0x0#8) ?_
    refine PhiSelects.cons (p := "39") (sp := spec52)
      (op := .imm (.int 64 0x0#64)) (v := .int 64 0x0#64) (by decide)
      (evalOperand_lit_of s1 64 0x0#64) ?_
    exact PhiSelects.nil
  have hphi : denoteCode (walkCalls sub) (block45.instrs.take 7) s1 =
      some (s1.bindAll vs) := by
    have hrest : startsWithPhi ([] : List Instr) = false := rfl
    have h45 := denoteCode_phiRun (calls := walkCalls sub) (s := s1) (p := "39")
      (specs := [spec46, spec47, spec48, spec49, spec50, spec51, spec52]) (vs := vs)
      (rest := []) hpre1 hsel hrest
    have heq : block45.instrs.take 7 =
        [spec46, spec47, spec48, spec49, spec50, spec51, spec52].map PhiSpec.instr := by
      rfl
    rw [heq]
    simpa using h45
  have hkeys : vs.map (·.1) = ["%46", "%47", "%48", "%49", "%50", "%51", "%52"] := by
    simp [vs]
  refine ⟨s1, s1.bindAll vs, hstep, hphi, rfl, hpre1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [State.bindAll_pc]
  · rw [State.bindAll_pre]
    exact hpre1
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lookupName_bindAll_fresh s1 vs "%2" (by rw [hkeys]; decide)]
      exact (hkeep "%2" (by decide) (by decide) (by decide) (by decide)).trans
        h2
    · rw [lookupName_bindAll_fresh s1 vs "%3" (by rw [hkeys]; decide)]
      exact (hkeep "%3" (by decide) (by decide) (by decide) (by decide)).trans
        h3
    · intro j hj
      show readBytes (s1.bindAll vs).mem (epA + j * 4) 4 =
        some (natToBytes (epAt ep n j) 4)
      rw [State.bindAll_mem]
      rw [show s1.mem = s0.mem from hmem39]
      exact hrun.hepMem j hj
    · rw [lookupName_bindAll_fresh s1 vs "%19" (by rw [hkeys]; decide)]
      exact (hkeep "%19" (by decide) (by decide) (by decide) (by decide)).trans
        (by rw [henv]; exact hrun.h19)
    · rw [lookupName_bindAll_fresh s1 vs "%5" (by rw [hkeys]; decide)]
      exact (hkeep "%5" (by decide) (by decide) (by decide) (by decide)).trans
        h5
    · show readBytes (s1.bindAll vs).mem (next0 + 24) 8 = some (natToBytes 0 8)
      rw [State.bindAll_mem]
      rw [show s1.mem = s0.mem from hmem39]
      exact hrun.hmem19
    · rw [lookupName_bindAll_fresh s1 vs "%9" (by rw [hkeys]; decide)]
      exact (hkeep "%9" (by decide) (by decide) (by decide) (by decide)).trans
        h9
    · exact lookupName_bindAll_nodup s1 vs "%52" (.int 64 0x0#64) (by rw [hkeys]; decide)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self ..)))))))
    · intro j hj
      exact absurd hj (by simp)
    · rw [lookupName_bindAll_fresh s1 vs "%1" (by rw [hkeys]; decide)]
      exact (hkeep "%1" (by decide) (by decide) (by decide) (by decide)).trans
        h1
    · rw [lookupName_bindAll_fresh s1 vs "%20" (by rw [hkeys]; decide)]
      exact (hkeep "%20" (by decide) (by decide) (by decide) (by decide)).trans
        (by rw [henv]; exact hrun.h20)
    · intro j hj
      exact absurd hj (by simp)
  · exact lookupName_bindAll_nodup s1 vs "%46"
      (.int 64 (BitVec.ofNat 64 (epAt ep n 0))) (by rw [hkeys]; decide) (List.mem_cons_self ..)
  · exact lookupName_bindAll_nodup s1 vs "%47"
      (.int 32 (BitVec.ofNat 32 (epAt ep n 0))) (by rw [hkeys]; decide)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact lookupName_bindAll_nodup s1 vs "%48" (.int 64 0x1#64) (by rw [hkeys]; decide)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact lookupName_bindAll_nodup s1 vs "%49" (.int 64 0x0#64) (by rw [hkeys]; decide)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
  · exact lookupName_bindAll_nodup s1 vs "%52" (.int 64 0x0#64) (by rw [hkeys]; decide)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..)))))))

/-- The concrete guarded-entry witness's register file: the prologue's output at
`next0 = 0`, read at block 39. -/
def entryWitnessEnv : Env :=
  [("%38", .int 1 1#1), ("%37", .int 64 0#64), ("%36", .int 32 0#32),
   ("%26", .int 64 0#64), ("%25", .ptr 108), ("%24", .ptr 208), ("%23", .ptr 204),
   ("%22", .ptr 1744), ("%21", .ptr 552), ("%20", .ptr 32), ("%19", .ptr 24),
   ("%18", .ptr 16), ("%17", .ptr 12), ("%16", .ptr 4), ("%15", .ptr 0),
   ("%13", .ptr 200), ("%9", .ptr 32), ("%8", .ptr 100), ("%5", .int 64 0#64),
   ("%3", .ptr 8), ("%2", .int 64 3#64), ("%1", .ptr 0), ("@.str", .ptr 0)]

/-- The concrete guarded-entry witness's memory: the entry array `[0, 2]` and the
zeroed guard word. -/
def entryWitnessMem : Mem :=
  [(8, 0), (9, 0), (10, 0), (11, 0), (12, 2), (13, 0), (14, 0), (15, 0),
   (16, 3), (17, 0), (18, 0), (19, 0),
   (24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0)]

/-- The concrete guarded-entry witness's state: the guard is true, so the edge
enters block 39. -/
def entryWitnessState : State :=
  { env := entryWitnessEnv, mem := entryWitnessMem, next := 1768,
    pc := "39", pre := some walkEntryLabel }

example :
    ∃ s1 s2,
      LeanLLVM.step (walkCalls noCalls) walkRealFunction
        (stateAt entryWitnessEnv entryWitnessState) = .jump s1 ∧
      denoteCode (walkCalls noCalls) (block45.instrs.take 7) s1 = some s2 ∧
      s1.pc = "45" ∧ s1.pre = some "39" ∧ s2.pc = "45" ∧ s2.pre = some "39" ∧
      WalkSim s2 3 [0, 2] 8 24 0 0 ⟨0, 0, 0, [], 0, []⟩ 32 "%52" 0 32 ∧
      lookupName s2.env "%46" = some (.int 64 0#64) ∧
      lookupName s2.env "%47" = some (.int 32 0#32) ∧
      lookupName s2.env "%48" = some (.int 64 1#64) ∧
      lookupName s2.env "%49" = some (.int 64 0#64) ∧
      lookupName s2.env "%52" = some (.int 64 0#64) :=
  walk_entry_guarded_from_39 noCalls entryWitnessEnv entryWitnessState
    [0, 2] 3 0 32 0 8 200 100 0 0 rfl rfl
    { hpc := rfl
      hpre := rfl
      hnext := by decide
      h15 := by decide
      h16 := by decide
      h17 := by decide
      h18 := by decide
      h19 := by decide
      h20 := by decide
      h21 := by decide
      h22 := by decide
      h23 := by decide
      h24 := by decide
      h25 := by decide
      h26 := by decide
      h36 := by decide
      h37 := by decide
      h38 := by decide
      hmem19 := by decide
      hepMem := by
        intro j hj
        rcases j with _ | _ | _ | j
        · decide
        · decide
        · decide
        · exfalso
          simp at hj }
    rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The guard-false entry, from block 43: the edge's predecessor is the entry
label, which block 43's `phi` list does not name, so the block is undefined. -/
theorem walk_entry_unguarded_from_43
    (sub : Calls) (env : Env) (s0 : State)
    (hpc : s0.pc = "43") (hpre : s0.pre = some walkEntryLabel) :
    LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .ub := by
  have hpc' : (stateAt env s0).pc = "43" := by simpa [stateAt] using hpc
  have hpre' : (stateAt env s0).pre = some walkEntryLabel := by
    simpa [stateAt] using hpre
  have hsel : phiSelect (stateAt env s0)
      [("14", LeanLLVM.Operand.reg "%37"),
       ("233", LeanLLVM.Operand.reg "%241")] = none := by
    simp [phiSelect, hpre', walkEntryLabel, phiIncoming]
  have hnone : denoteCode (walkCalls sub) block43.instrs (stateAt env s0) = none := by
    change denoteRun (walkCalls sub) [] block43.instrs (stateAt env s0) = none
    simp only [block43]
    exact denoteRun_phi_none hsel
  have hfind : walkRealFunction.findBlock "43" = some block43 := by decide
  simp only [LeanLLVM.step, hpc', hfind, hnone]

/-- The unguarded entry witness's register file: the empty document length makes
the guard `%2 > zext %36` false. -/
def entryWitnessEnvEmpty : Env :=
  [("%13", .ptr 200), ("%9", .ptr 32), ("%8", .ptr 100), ("%5", .int 64 0#64),
   ("%3", .ptr 8), ("%2", .int 64 0#64), ("%1", .ptr 0), ("@.str", .ptr 0)]

/-- The concrete unguarded-entry witness: the empty document's guard is false. -/
def entryWitnessMemEmpty : Mem :=
  [(8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0),
   (16, 0), (17, 0), (18, 0), (19, 0),
   (108, 0), (109, 0), (110, 0), (111, 0),
   (112, 0), (113, 0), (114, 0), (115, 0)]

/-- The concrete unguarded-entry state: block 43, entered from the entry label. -/
def entryWitnessState43 : State :=
  { env := entryWitnessEnvEmpty, mem := entryWitnessMemEmpty, next := 0,
    pc := "43", pre := some walkEntryLabel }

example :
    LeanLLVM.step (walkCalls noCalls) walkRealFunction
      (stateAt entryWitnessEnvEmpty entryWitnessState43) = .ub :=
  walk_entry_unguarded_from_43 noCalls entryWitnessEnvEmpty entryWitnessState43 rfl rfl

/-! ### The returning tail's writes

The re-entry's conclusion exposes the bytes it read, not the memory outside
them, and the close state's environment does not carry `%10`-`%13`.  The
returning tail's writes are therefore re-derived from the step equations: an
integer store writes one word at the pointer its `%p` names, and the memset
writes its own count.  No stored value is compared; only addresses and byte
counts are needed to place the frame. -/

/-- An integer store through a register pointer writes one word of the store's
own width at the address the pointer names. -/
theorem evalInstr_store_int_mem (sub : Calls) {s s' : State} {w : Nat}
    {v : Operand} {p : String}
    (h : evalInstr (walkCalls sub) s (.store (.int w) v (.reg p)) = some s') :
    s'.env = s.env ∧ ∃ (a : Nat) (n : Nat), lookupName s.env p = some (.ptr a) ∧
      s'.mem = writeBytes s.mem a (natToBytes n ((w + 7) / 8)) := by
  simp only [evalInstr] at h
  cases hv : evalOperand s v with
  | none => simp [hv] at h
  | some vv =>
    cases hp : evalOperand s (.reg p) with
    | none => simp [hv, hp] at h
    | some pv =>
      cases pv with
      | ptr a =>
        have hs : storeValue s (.int w) vv a = some s' := by
          simpa only [hv, hp] using h
        have hlk : lookupName s.env p = some (.ptr a) := lookupName_of_evalOperand_reg hp
        cases vv with
        | int w' x =>
          simp only [storeValue] at hs
          split at hs
          · cases hs
            exact ⟨rfl, a, x.toNat, hlk, rfl⟩
          · cases hs
        | ptr q => simp [storeValue] at hs
        | vec n' w' l => simp [storeValue] at hs
        | vecPoison n' w' l => simp [storeValue] at hs
        | float b => simp [storeValue] at hs
        | poison => simp [storeValue] at hs
      | int w' x => simp [hv, hp] at h
      | vec n' w' l => simp [hv, hp] at h
      | vecPoison n' w' l => simp [hv, hp] at h
      | float b => simp [hv, hp] at h
      | poison => simp [hv, hp] at h

/-- The `memset` block 578 issues writes its own count of zero bytes at the
address its pointer names. -/
theorem evalInstr_memset_mem (sub : Calls) {s s' : State} {p : String} {n : BitVec 64}
    (h : evalInstr (walkCalls sub) s
      (.callVoid "llvm.memset.p0.i64"
        [(.ptr, .reg p), (.int 8, .imm (.int 8 (0x00#8))),
         (.int 64, .imm (.int 64 n)), (.int 1, .imm (.int 1 (0x0#1)))]) = some s') :
    s'.env = s.env ∧ ∃ a, lookupName s.env p = some (.ptr a) ∧
      s'.mem = writeBytes s.mem a (List.replicate n.toNat (0 : UInt8)) := by
  simp only [evalInstr, walkCalls] at h
  cases hp : evalOperand s (.reg p) with
  | none => simp [evalOperands, hp] at h
  | some pv =>
    cases pv with
    | ptr a =>
      have hargs : evalOperands s
          [(.ptr, .reg p), (.int 8, .imm (.int 8 (0x00#8))),
           (.int 64, .imm (.int 64 n)), (.int 1, .imm (.int 1 (0x0#1)))] =
          some [.ptr a, .int 8 (0x00#8), .int 64 n, .int 1 (0x0#1)] := by
        simp [evalOperands, hp, LeanLLVM.Refinement.BlockEval.evalOperand_lit_of]
      have hs : some { s with mem := writeBytes s.mem a (List.replicate n.toNat (0 : UInt8)) } =
          some s' := by
        simpa only [hargs] using h
      cases hs
      exact ⟨rfl, a, lookupName_of_evalOperand_reg hp, rfl⟩
    | int w' x => simp [evalOperands, hp, evalOperand_lit_of] at h
    | vec n' w' l => simp [evalOperands, hp, evalOperand_lit_of] at h
    | vecPoison n' w' l => simp [evalOperands, hp, evalOperand_lit_of] at h
    | float b => simp [evalOperands, hp, evalOperand_lit_of] at h
    | poison => simp [evalOperands, hp, evalOperand_lit_of] at h

/-- Block 578's memory: the three counted words and the zeroed error slot,
written at the pointer registers the block names. -/
theorem block578_mem (sub : Calls) (s sT : State)
    (cslot rslot oslot errA : Nat)
    (h10 : lookupName s.env "%10" = some (.ptr cslot))
    (h11 : lookupName s.env "%11" = some (.ptr rslot))
    (h12 : lookupName s.env "%12" = some (.ptr oslot))
    (h13 : lookupName s.env "%13" = some (.ptr errA))
    (h : denoteCode (walkCalls sub) block578.instrs s = some sT) :
    ∃ C R O Z, C.length = 8 ∧ R.length = 8 ∧ O.length = 8 ∧ Z.length = 16 ∧
      sT.mem = writeBytes (writeBytes (writeBytes (writeBytes s.mem cslot C) rslot R)
        oslot O) errA Z := by
  obtain ⟨s1, h1, h2⟩ :=
    denoteCode_cons_some (i := .store (.int 64) (.reg "%281") (.reg "%10")) (by decide) h
  obtain ⟨e1, a1, x1, hp1, hm1⟩ := evalInstr_store_int_mem sub h1
  have ha1 : a1 = cslot := by
    have hh := hp1.symm.trans h10
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha1, show (64 + 7) / 8 = 8 from by decide] at hm1
  obtain ⟨s2, h3, h4⟩ :=
    denoteCode_cons_some (i := .store (.int 64) (.imm (.int 64 0x0#64)) (.reg "%11"))
      (by decide) h2
  obtain ⟨e2, a2, x2, hp2, hm2⟩ := evalInstr_store_int_mem sub h3
  have h11' : lookupName s1.env "%11" = some (.ptr rslot) := by rw [e1]; exact h11
  have ha2 : a2 = rslot := by
    have hh := hp2.symm.trans h11'
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha2, show (64 + 7) / 8 = 8 from by decide] at hm2
  obtain ⟨s3, h5, h6⟩ :=
    denoteCode_cons_some (i := .store (.int 64) (.imm (.int 64 0x0#64)) (.reg "%12"))
      (by decide) h4
  obtain ⟨e3, a3, x3, hp3, hm3⟩ := evalInstr_store_int_mem sub h5
  have h12' : lookupName s2.env "%12" = some (.ptr oslot) := by rw [e2, e1]; exact h12
  have ha3 : a3 = oslot := by
    have hh := hp3.symm.trans h12'
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha3, show (64 + 7) / 8 = 8 from by decide] at hm3
  obtain ⟨s4, h7, h8⟩ :=
    denoteCode_cons_some (i := .callVoid "llvm.memset.p0.i64"
      [(.ptr, .reg "%13"), (.int 8, .imm (.int 8 (0x00#8))),
       (.int 64, .imm (.int 64 (0x10#64))), (.int 1, .imm (.int 1 (0x0#1)))])
      (by decide) h6
  obtain ⟨e4, a4, hp4, hm4⟩ := evalInstr_memset_mem sub h7
  have h13' : lookupName s3.env "%13" = some (.ptr errA) := by rw [e3, e2, e1]; exact h13
  have ha4 : a4 = errA := by
    have hh := hp4.symm.trans h13'
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha4] at hm4
  rw [show (0x10#64).toNat = 16 from by decide] at hm4
  have hT : sT = s4 := by
    have hh := h8
    rw [denoteCode_nil] at hh
    exact (Option.some.inj hh).symm
  refine ⟨natToBytes x1 8, natToBytes x2 8, natToBytes x3 8,
    List.replicate 16 (0 : UInt8), ?_, ?_, ?_, ?_, ?_⟩
  · simp [natToBytes_length]
  · simp [natToBytes_length]
  · simp [natToBytes_length]
  · simp
  · rw [hT, hm4, hm3, hm2, hm1]

/-- Block 291's memory: the refusal's status, reason and offending offset, at
`errA` and its two successors. -/
theorem block291_mem (sub : Calls) (s sT : State) (errA : Nat)
    (h13 : lookupName s.env "%13" = some (.ptr errA))
    (h23 : lookupName s.env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName s.env "%24" = some (.ptr (errA + 8)))
    (h : denoteCode (walkCalls sub) block291.instrs s = some sT) :
    ∃ E1 E2 E3, E1.length = 4 ∧ E2.length = 4 ∧ E3.length = 8 ∧
      sT.mem = writeBytes (writeBytes (writeBytes s.mem errA E1) (errA + 4) E2) (errA + 8) E3 := by
  obtain ⟨s1, h1, h2⟩ :=
    denoteCode_cons_some
      (i := .store (.int 32) (.imm (.int 32 0x1#32)) (.reg "%13")) (by decide) h
  obtain ⟨e1, a1, x1, hp1, hm1⟩ := evalInstr_store_int_mem sub h1
  have ha1 : a1 = errA := by
    have hh := hp1.symm.trans h13
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha1, show (32 + 7) / 8 = 4 from by decide] at hm1
  obtain ⟨s2, h3, h4⟩ :=
    denoteCode_cons_some
      (i := .store (.int 32) (.imm (.int 32 0xe#32)) (.reg "%23")) (by decide) h2
  obtain ⟨e2, a2, x2, hp2, hm2⟩ := evalInstr_store_int_mem sub h3
  have h23' : lookupName s1.env "%23" = some (.ptr (errA + 4)) := by rw [e1]; exact h23
  have ha2 : a2 = errA + 4 := by
    have hh := hp2.symm.trans h23'
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha2, show (32 + 7) / 8 = 4 from by decide] at hm2
  obtain ⟨s3, h5, h6⟩ :=
    denoteCode_cons_some
      (i := .store (.int 64) (.reg "%289") (.reg "%24")) (by decide) h4
  obtain ⟨e3, a3, x3, hp3, hm3⟩ := evalInstr_store_int_mem sub h5
  have h24' : lookupName s2.env "%24" = some (.ptr (errA + 8)) := by rw [e2, e1]; exact h24
  have ha3 : a3 = errA + 8 := by
    have hh := hp3.symm.trans h24'
    simp only [Option.some.injEq, Value.ptr.injEq] at hh
    exact hh
  rw [ha3, show (64 + 7) / 8 = 8 from by decide] at hm3
  have hT : sT = s3 := by
    have hh := h6
    rw [denoteCode_nil] at hh
    exact (Option.some.inj hh).symm
  refine ⟨natToBytes x1 4, natToBytes x2 4, natToBytes x3 8, ?_, ?_, ?_, ?_⟩
  · simp [natToBytes_length]
  · simp [natToBytes_length]
  · simp [natToBytes_length]
  · rw [hT, hm3, hm2, hm1]

/-- A read outside four consecutive writes is unchanged. -/
theorem readBytes_writes4_outside (m : Mem) (C R O Z : List UInt8)
    (hC : C.length = 8) (hR : R.length = 8) (hO : O.length = 8) (hZ : Z.length = 16)
    (cslot rslot oslot errA a n : Nat)
    (h1 : a + n ≤ cslot ∨ cslot + 8 ≤ a)
    (h2 : a + n ≤ rslot ∨ rslot + 8 ≤ a)
    (h3 : a + n ≤ oslot ∨ oslot + 8 ≤ a)
    (h4 : a + n ≤ errA ∨ errA + 16 ≤ a) :
    readBytes (writeBytes (writeBytes (writeBytes (writeBytes m cslot C) rslot R)
      oslot O) errA Z) a n = readBytes m a n := by
  rw [readBytes_writeBytes_outside (m := writeBytes (writeBytes (writeBytes m cslot C) rslot R) oslot O)
    (bs := Z) (n := n) (addr := a) (start := errA) (by
      rcases h4 with h | h
      · left; omega
      · right; rw [hZ]; omega)]
  rw [readBytes_writeBytes_outside (m := writeBytes (writeBytes m cslot C) rslot R)
    (bs := O) (n := n) (addr := a) (start := oslot) (by
      rcases h3 with h | h
      · left; omega
      · right; rw [hO]; omega)]
  rw [readBytes_writeBytes_outside (m := writeBytes m cslot C)
    (bs := R) (n := n) (addr := a) (start := rslot) (by
      rcases h2 with h | h
      · left; omega
      · right; rw [hR]; omega)]
  rw [readBytes_writeBytes_outside (m := m)
    (bs := C) (n := n) (addr := a) (start := cslot) (by
      rcases h1 with h | h
      · left; omega
      · right; rw [hC]; omega)]

/-- A read outside the three-slot error record is unchanged. -/
theorem readBytes_writes291_outside (m : Mem) (E1 E2 E3 : List UInt8)
    (h1 : E1.length = 4) (h2 : E2.length = 4) (h3 : E3.length = 8)
    (errA a n : Nat) (h : a + n ≤ errA ∨ errA + 16 ≤ a) :
    readBytes (writeBytes (writeBytes (writeBytes m errA E1) (errA + 4) E2)
      (errA + 8) E3) a n = readBytes m a n := by
  rw [readBytes_writeBytes_outside (m := writeBytes (writeBytes m errA E1) (errA + 4) E2)
    (bs := E3) (n := n) (addr := a) (start := errA + 8) (by
      rcases h with h | h
      · left; omega
      · right; rw [h3]; omega)]
  rw [readBytes_writeBytes_outside (m := writeBytes m errA E1)
    (bs := E2) (n := n) (addr := a) (start := errA + 4) (by
      rcases h with h | h
      · left; omega
      · right; rw [h2]; omega)]
  rw [readBytes_writeBytes_outside (m := m)
    (bs := E1) (n := n) (addr := a) (start := errA) (by
      rcases h with h | h
      · left; omega
      · right; rw [h1]; omega)]

/-- The accepting tail's returned memory, from the four step equations alone. -/
theorem accept_ret_mem (sub : Calls) (s0 s1 s2 s3 s4 : State)
    (cslot rslot oslot errA : Nat)
    (hpc : s0.pc = "280") (hpre : s0.pre = some "258")
    (h10 : lookupName s0.env "%10" = some (.ptr cslot))
    (h11 : lookupName s0.env "%11" = some (.ptr rslot))
    (h12 : lookupName s0.env "%12" = some (.ptr oslot))
    (h13 : lookupName s0.env "%13" = some (.ptr errA))
    (h1pc : s1.pc = "286") (h2pc : s2.pc = "578") (h3pc : s3.pc = "579")
    (h280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt s0.env s0) = .jump s1)
    (h286 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (h578 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3)
    (h579 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
      .ret (some (.int 32 (BitVec.ofNat 32 0))) s4) :
    ∃ C R O Z, C.length = 8 ∧ R.length = 8 ∧ O.length = 8 ∧ Z.length = 16 ∧
      s4.mem = writeBytes (writeBytes (writeBytes (writeBytes s0.mem cslot C) rslot R)
        oslot O) errA Z := by
  have h280' : LeanLLVM.step (walkCalls sub) walkCutFunction s0 = .jump s1 := by
    rw [← stateAt_self s0]
    exact h280
  obtain ⟨b0, hbody0, hterm0⟩ := step_jump_body (b := block280) hpc (by decide) h280'
  have e1e : s1.env = b0.env := (execTerm_jump_keeps hterm0).1
  have e1m : s1.mem = b0.mem := (execTerm_jump_keeps hterm0).2
  have m0 : b0.mem = s0.mem :=
    denoteCode_mem_of_neutral sub block280.instrs s0 b0
      (all_neutral_of_all (by decide)) hbody0
  have l10 : lookupName b0.env "%10" = some (.ptr cslot) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%10" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h10
  have l11 : lookupName b0.env "%11" = some (.ptr rslot) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%11" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h11
  have l12 : lookupName b0.env "%12" = some (.ptr oslot) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%12" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h12
  have l13 : lookupName b0.env "%13" = some (.ptr errA) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%13" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h13
  obtain ⟨b1, hbody1, hterm1⟩ := step_jump_body (b := block286) h1pc (by decide) h286
  have e2e : s2.env = b1.env := (execTerm_jump_keeps hterm1).1
  have e2m : s2.mem = b1.mem := (execTerm_jump_keeps hterm1).2
  have m1 : b1.mem = s1.mem :=
    denoteCode_mem_of_neutral sub block286.instrs s1 b1
      (all_neutral_of_all (by decide)) hbody1
  have n10 : lookupName b1.env "%10" = lookupName s1.env "%10" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%10" (all_dst_ne (by decide)) s1 b1 hbody1
  have n11 : lookupName b1.env "%11" = lookupName s1.env "%11" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%11" (all_dst_ne (by decide)) s1 b1 hbody1
  have n12 : lookupName b1.env "%12" = lookupName s1.env "%12" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%12" (all_dst_ne (by decide)) s1 b1 hbody1
  have n13 : lookupName b1.env "%13" = lookupName s1.env "%13" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%13" (all_dst_ne (by decide)) s1 b1 hbody1
  have s1_10 : lookupName s1.env "%10" = some (.ptr cslot) := by rw [e1e]; exact l10
  have s1_11 : lookupName s1.env "%11" = some (.ptr rslot) := by rw [e1e]; exact l11
  have s1_12 : lookupName s1.env "%12" = some (.ptr oslot) := by rw [e1e]; exact l12
  have s1_13 : lookupName s1.env "%13" = some (.ptr errA) := by rw [e1e]; exact l13
  have s2_10 : lookupName s2.env "%10" = some (.ptr cslot) := by rw [e2e, n10]; exact s1_10
  have s2_11 : lookupName s2.env "%11" = some (.ptr rslot) := by rw [e2e, n11]; exact s1_11
  have s2_12 : lookupName s2.env "%12" = some (.ptr oslot) := by rw [e2e, n12]; exact s1_12
  have s2_13 : lookupName s2.env "%13" = some (.ptr errA) := by rw [e2e, n13]; exact s1_13
  have hm12 : s2.mem = s0.mem := e2m.trans (m1.trans (e1m.trans m0))
  obtain ⟨b2, hbody2, hterm2⟩ := step_jump_body (b := block578) h2pc (by decide) h578
  have e3m : s3.mem = b2.mem := (execTerm_jump_keeps hterm2).2
  obtain ⟨C, R, O, Z, hC, hR, hO, hZ, hmem⟩ :=
    block578_mem sub s2 b2 cslot rslot oslot errA s2_10 s2_11 s2_12 s2_13 hbody2
  obtain ⟨b3, hbody3, hterm3⟩ := step_ret_body (b := block579) h3pc (by decide) h579
  have e4m : s4.mem = b3.mem := (execTerm_ret_keeps hterm3).2
  have m3 : b3.mem = s3.mem :=
    denoteCode_mem_of_neutral sub block579.instrs s3 b3
      (all_neutral_of_all (by decide)) hbody3
  refine ⟨C, R, O, Z, hC, hR, hO, hZ, ?_⟩
  rw [e4m, m3, e3m, hmem, hm12]

/-- The refusing tail's returned memory, from the four step equations alone. -/
theorem refuse_ret_mem (sub : Calls) (s0 s1 s2 s3 s4 : State) (errA : Nat)
    (hpc : s0.pc = "280") (hpre : s0.pre = some "258")
    (h13 : lookupName s0.env "%13" = some (.ptr errA))
    (h23 : lookupName s0.env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName s0.env "%24" = some (.ptr (errA + 8)))
    (h1pc : s1.pc = "286") (h2pc : s2.pc = "291") (h3pc : s3.pc = "579")
    (h280 : LeanLLVM.step (walkCalls sub) walkCutFunction (stateAt s0.env s0) = .jump s1)
    (h286 : LeanLLVM.step (walkCalls sub) walkCutFunction s1 = .jump s2)
    (h291 : LeanLLVM.step (walkCalls sub) walkCutFunction s2 = .jump s3)
    (h579 : LeanLLVM.step (walkCalls sub) walkCutFunction s3 =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) s4) :
    ∃ E1 E2 E3, E1.length = 4 ∧ E2.length = 4 ∧ E3.length = 8 ∧
      s4.mem = writeBytes (writeBytes (writeBytes s0.mem errA E1) (errA + 4) E2) (errA + 8) E3 := by
  have h280' : LeanLLVM.step (walkCalls sub) walkCutFunction s0 = .jump s1 := by
    rw [← stateAt_self s0]
    exact h280
  obtain ⟨b0, hbody0, hterm0⟩ := step_jump_body (b := block280) hpc (by decide) h280'
  have e1e : s1.env = b0.env := (execTerm_jump_keeps hterm0).1
  have e1m : s1.mem = b0.mem := (execTerm_jump_keeps hterm0).2
  have m0 : b0.mem = s0.mem :=
    denoteCode_mem_of_neutral sub block280.instrs s0 b0
      (all_neutral_of_all (by decide)) hbody0
  have l13 : lookupName b0.env "%13" = some (.ptr errA) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%13" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h13
  have l23 : lookupName b0.env "%23" = some (.ptr (errA + 4)) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%23" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h23
  have l24 : lookupName b0.env "%24" = some (.ptr (errA + 8)) := by
    rw [LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block280.instrs "%24" (all_dst_ne (by decide)) s0 b0 hbody0]
    exact h24
  obtain ⟨b1, hbody1, hterm1⟩ := step_jump_body (b := block286) h1pc (by decide) h286
  have e2e : s2.env = b1.env := (execTerm_jump_keeps hterm1).1
  have e2m : s2.mem = b1.mem := (execTerm_jump_keeps hterm1).2
  have m1 : b1.mem = s1.mem :=
    denoteCode_mem_of_neutral sub block286.instrs s1 b1
      (all_neutral_of_all (by decide)) hbody1
  have n13 : lookupName b1.env "%13" = lookupName s1.env "%13" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%13" (all_dst_ne (by decide)) s1 b1 hbody1
  have n23 : lookupName b1.env "%23" = lookupName s1.env "%23" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%23" (all_dst_ne (by decide)) s1 b1 hbody1
  have n24 : lookupName b1.env "%24" = lookupName s1.env "%24" :=
    LeanLLVM.Refinement.BlockSemantics.denoteCode_lookupName (walkCalls sub)
      block286.instrs "%24" (all_dst_ne (by decide)) s1 b1 hbody1
  have s1_13 : lookupName s1.env "%13" = some (.ptr errA) := by rw [e1e]; exact l13
  have s1_23 : lookupName s1.env "%23" = some (.ptr (errA + 4)) := by rw [e1e]; exact l23
  have s1_24 : lookupName s1.env "%24" = some (.ptr (errA + 8)) := by rw [e1e]; exact l24
  have s2_13 : lookupName s2.env "%13" = some (.ptr errA) := by rw [e2e, n13]; exact s1_13
  have s2_23 : lookupName s2.env "%23" = some (.ptr (errA + 4)) := by rw [e2e, n23]; exact s1_23
  have s2_24 : lookupName s2.env "%24" = some (.ptr (errA + 8)) := by rw [e2e, n24]; exact s1_24
  have hm12 : s2.mem = s0.mem := e2m.trans (m1.trans (e1m.trans m0))
  obtain ⟨b2, hbody2, hterm2⟩ := step_jump_body (b := block291) h2pc (by decide) h291
  have e3m : s3.mem = b2.mem := (execTerm_jump_keeps hterm2).2
  obtain ⟨E1, E2, E3, hE1, hE2, hE3, hmem⟩ :=
    block291_mem sub s2 b2 errA s2_13 s2_23 s2_24 hbody2
  obtain ⟨b3, hbody3, hterm3⟩ := step_ret_body (b := block579) h3pc (by decide) h579
  have e4m : s4.mem = b3.mem := (execTerm_ret_keeps hterm3).2
  have m3 : b3.mem = s3.mem :=
    denoteCode_mem_of_neutral sub block579.instrs s3 b3
      (all_neutral_of_all (by decide)) hbody3
  refine ⟨E1, E2, E3, hE1, hE2, hE3, ?_⟩
  rw [e4m, m3, e3m, hmem, hm12]

/-! ### The cutpoint-surface phase lemmas -/

/-- The object close's accepting return: the direct depth-one branch and the
accept re-entry compose into a completed run with status zero. -/
noncomputable def walkSummary_close_accept
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (cslot rslot oslot errA a21 a22 : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hsp1 : sp = 1)
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (h50 : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h51 : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hframe : frame = 0)
    (hnlt : n < 2 ^ 30)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hclose : epAt ep n k < n)
    (hclose32 : epAt ep n k < 2 ^ 32)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7D])
    (hatB : atB bs (epAt ep n k) = 0x7D)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA)
    (hkleA : k + 1 ≤ ep.length)
    (hnextA : n ≤ epAt ep n (k + 1))
    (hnext32A : epAt ep n (k + 1) < 2 ^ 32)
    (h10 : lookupName env "%10" = some (.ptr cslot))
    (h11 : lookupName env "%11" = some (.ptr rslot))
    (h12 : lookupName env "%12" = some (.ptr oslot))
    (h13 : lookupName env "%13" = some (.ptr errA))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hdisjC : o + 8 * (out.length + 1) ≤ cslot ∨ cslot + 8 ≤ o)
    (hdisjR : o + 8 * (out.length + 1) ≤ rslot ∨ rslot + 8 ≤ o)
    (hdisjO : o + 8 * (out.length + 1) ≤ oslot ∨ oslot + 8 ≤ o)
    (hdisjE : o + 8 * (out.length + 1) ≤ errA ∨ errA + 16 ≤ o)
    (hdisjCR : cslot + 8 ≤ rslot ∨ rslot + 8 ≤ cslot)
    (hdisjCO : cslot + 8 ≤ oslot ∨ oslot + 8 ≤ cslot)
    (hdisjCE : cslot + 8 ≤ errA ∨ errA + 16 ≤ cslot)
    (hdisjRO : rslot + 8 ≤ oslot ∨ oslot + 8 ≤ rslot)
    (hdisjRE : rslot + 8 ≤ errA ∨ errA + 16 ≤ rslot)
    (hdisjOE : oslot + 8 ≤ errA ∨ errA + 16 ≤ oslot)
    (hframeCEp : epA + (ep.length + 1) * 4 ≤ cslot ∨ cslot + 8 ≤ epA)
    (hframeCX : xslot + 8 ≤ cslot ∨ cslot + 8 ≤ xslot)
    (hframeREp : epA + (ep.length + 1) * 4 ≤ rslot ∨ rslot + 8 ≤ epA)
    (hframeRX : xslot + 8 ≤ rslot ∨ rslot + 8 ≤ xslot)
    (hframeOEp : epA + (ep.length + 1) * 4 ≤ oslot ∨ oslot + 8 ≤ epA)
    (hframeOX : xslot + 8 ≤ oslot ∨ oslot + 8 ≤ xslot)
    (hframeEEp : epA + (ep.length + 1) * 4 ≤ errA ∨ errA + 16 ≤ epA)
    (hframeEX : xslot + 8 ≤ errA ∨ errA + 16 ≤ xslot) :
    WalkSummary (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA xslot xj o stkA statusOk
      ⟨k + 1, 0, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ 10 3 := by
  classical
  have hC0 := afterValue_closeObj sub env s0 l bs ep xp hi k sp frame stk p n out epA xslot
    xj nxp o winA stkA hpc hpre hk h50 h51 (by omega) (by omega) hframe hnlt (by omega) hcountlt
    hclose hclose32 hbyte hatB hdisjEp hdisjX hdisjStk hsim
  let s1 : State := Classical.choose hC0
  have hC1 := Classical.choose_spec hC0
  have hs1 : s1 = Classical.choose hC0 := rfl
  rw [← hs1] at hC1
  let s2 : State := Classical.choose hC1
  have hC2 := Classical.choose_spec hC1
  have hs2 : s2 = Classical.choose hC1 := rfl
  rw [← hs2] at hC2
  let s3 : State := Classical.choose hC2
  have hC3 := Classical.choose_spec hC2
  have hs3 : s3 = Classical.choose hC2 := rfl
  rw [← hs3] at hC3
  let s4 : State := Classical.choose hC3
  have hC4 := Classical.choose_spec hC3
  have hs4 : s4 = Classical.choose hC3 := rfl
  rw [← hs4] at hC4
  let s5 : State := Classical.choose hC4
  have hC5 := Classical.choose_spec hC4
  have hs5 : s5 = Classical.choose hC4 := rfl
  rw [← hs5] at hC5
  let s6 : State := Classical.choose hC5
  have hC6 := Classical.choose_spec hC5
  have hs6 : s6 = Classical.choose hC5 := rfl
  rw [← hs6] at hC6
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6,
    hs1pc, hs2pc, hs3pc, hs4pc, hs5pc, _, _, hbranch⟩ := hC6
  obtain ⟨_, hs6pc, hs6pre, hsim6, h261, h262⟩ :=
    hbranch.resolve_right (fun h => h.1 hsp1)
  have e280 : ∀ r, (∀ i ∈ block280.instrs, i.dst? ≠ some r) →
      lookupName s1.env r = lookupName env r :=
    fun r hr => step_jump_lookupName (s := stateAt env s0) (f := walkCutFunction) sub
      (b := block280) (by simpa [stateAt, block280] using hpc) (by decide) hr hc1
  have e292 : ∀ r, (∀ i ∈ block292.instrs, i.dst? ≠ some r) →
      lookupName s2.env r = lookupName s1.env r :=
    fun r hr => step_jump_lookupName sub (b := block292) hs1pc (by decide) hr hc2
  have e299 : ∀ r, (∀ i ∈ block299.instrs, i.dst? ≠ some r) →
      lookupName s3.env r = lookupName s2.env r :=
    fun r hr => step_jump_lookupName sub (b := block299) hs2pc (by decide) hr hc3
  have e303 : ∀ r, (∀ i ∈ block303.instrs, i.dst? ≠ some r) →
      lookupName s4.env r = lookupName s3.env r :=
    fun r hr => step_jump_lookupName sub (b := block303) hs3pc (by decide) hr hc4
  have e304 : ∀ r, (∀ i ∈ block304.instrs, i.dst? ≠ some r) →
      lookupName s5.env r = lookupName s4.env r :=
    fun r hr => step_jump_lookupName sub (b := block304) hs4pc (by decide) hr hc5
  have e258 : ∀ r, (∀ i ∈ block258.instrs, i.dst? ≠ some r) →
      lookupName s6.env r = lookupName s5.env r :=
    fun r hr => step_jump_lookupName sub (b := block258) hs5pc (by decide) hr hc6
  have c6 : lookupName s6.env "%10" = some (.ptr cslot) := by
    rw [e258 "%10" (all_dst_ne (by decide)), e304 "%10" (all_dst_ne (by decide)),
        e303 "%10" (all_dst_ne (by decide)), e299 "%10" (all_dst_ne (by decide)),
        e292 "%10" (all_dst_ne (by decide)), e280 "%10" (all_dst_ne (by decide))]
    exact h10
  have r6 : lookupName s6.env "%11" = some (.ptr rslot) := by
    rw [e258 "%11" (all_dst_ne (by decide)), e304 "%11" (all_dst_ne (by decide)),
        e303 "%11" (all_dst_ne (by decide)), e299 "%11" (all_dst_ne (by decide)),
        e292 "%11" (all_dst_ne (by decide)), e280 "%11" (all_dst_ne (by decide))]
    exact h11
  have o6 : lookupName s6.env "%12" = some (.ptr oslot) := by
    rw [e258 "%12" (all_dst_ne (by decide)), e304 "%12" (all_dst_ne (by decide)),
        e303 "%12" (all_dst_ne (by decide)), e299 "%12" (all_dst_ne (by decide)),
        e292 "%12" (all_dst_ne (by decide)), e280 "%12" (all_dst_ne (by decide))]
    exact h12
  have f6 : lookupName s6.env "%13" = some (.ptr errA) := by
    rw [e258 "%13" (all_dst_ne (by decide)), e304 "%13" (all_dst_ne (by decide)),
        e303 "%13" (all_dst_ne (by decide)), e299 "%13" (all_dst_ne (by decide)),
        e292 "%13" (all_dst_ne (by decide)), e280 "%13" (all_dst_ne (by decide))]
    exact h13
  have g6 : lookupName s6.env "%21" = some (.ptr a21) := by
    rw [e258 "%21" (all_dst_ne (by decide)), e304 "%21" (all_dst_ne (by decide)),
        e303 "%21" (all_dst_ne (by decide)), e299 "%21" (all_dst_ne (by decide)),
        e292 "%21" (all_dst_ne (by decide)), e280 "%21" (all_dst_ne (by decide))]
    exact h21
  have i6 : lookupName s6.env "%22" = some (.ptr a22) := by
    rw [e258 "%22" (all_dst_ne (by decide)), e304 "%22" (all_dst_ne (by decide)),
        e303 "%22" (all_dst_ne (by decide)), e299 "%22" (all_dst_ne (by decide)),
        e292 "%22" (all_dst_ne (by decide)), e280 "%22" (all_dst_ne (by decide))]
    exact h22
  have hR0 := afterValue_accept_reentry sub s6.env s6 l bs ep xp hi (k + 1) 0 (stk.headD 0)
    stk.tail (epAt ep n k) n (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out)
    epA xslot xj nxp o winA stkA cslot rslot oslot errA a21 a22
    (by simpa [stateAt] using hs6pc) (by simpa [stateAt] using hs6pre) h261
    (by simpa [hsp1] using h262) rfl hkleA hnlt hklt hnextA hnext32A c6 r6 o6 f6 g6 i6
    (by simpa using hdisjC) (by simpa using hdisjR) (by simpa using hdisjO)
    (by simpa using hdisjE) (by simpa using hdisjCR) (by simpa using hdisjCO)
    (by simpa using hdisjCE) (by simpa using hdisjRO) (by simpa using hdisjRE)
    (by simpa using hdisjOE) (by simpa [hsp1] using hsim6)
  let t1 : State := Classical.choose hR0
  have hR1 := Classical.choose_spec hR0
  have ht1 : t1 = Classical.choose hR0 := rfl
  rw [← ht1] at hR1
  let t2 : State := Classical.choose hR1
  have hR2 := Classical.choose_spec hR1
  have ht2 : t2 = Classical.choose hR1 := rfl
  rw [← ht2] at hR2
  let t3 : State := Classical.choose hR2
  have hR3 := Classical.choose_spec hR2
  have ht3 : t3 = Classical.choose hR2 := rfl
  rw [← ht3] at hR3
  let t4 : State := Classical.choose hR3
  have hR4 := Classical.choose_spec hR3
  have ht4 : t4 = Classical.choose hR3 := rfl
  rw [← ht4] at hR4
  obtain ⟨ht1, ht2, ht3, ht4, ht1pc, ht2pc, ht3pc, _, _, _, _, _, hrecs⟩ := hR4
  have hM0 := accept_ret_mem sub s6 t1 t2 t3 t4 cslot rslot oslot errA hs6pc hs6pre c6 r6 o6
    f6 ht1pc ht2pc ht3pc ht1 ht2 ht3 ht4
  let C : List UInt8 := Classical.choose hM0
  have hM1 := Classical.choose_spec hM0
  have hsC : C = Classical.choose hM0 := rfl
  rw [← hsC] at hM1
  let R : List UInt8 := Classical.choose hM1
  have hM2 := Classical.choose_spec hM1
  have hsR : R = Classical.choose hM1 := rfl
  rw [← hsR] at hM2
  let O : List UInt8 := Classical.choose hM2
  have hM3 := Classical.choose_spec hM2
  have hsO : O = Classical.choose hM2 := rfl
  rw [← hsO] at hM3
  let Z : List UInt8 := Classical.choose hM3
  have hM4 := Classical.choose_spec hM3
  have hsZ : Z = Classical.choose hM3 := rfl
  rw [← hsZ] at hM4
  obtain ⟨hC, hR, hO, hZ, hmem⟩ := hM4
  have k1 : LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .jump s1 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub (stateAt env s0) "280"
      (by simpa [stateAt] using hpc) (by decide) (by decide) (by decide)]
    exact hc1
  have k2 : LeanLLVM.step (walkCalls sub) walkRealFunction s1 = .jump s2 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s1 "292" hs1pc (by decide) (by decide) (by decide)]
    exact hc2
  have k3 : LeanLLVM.step (walkCalls sub) walkRealFunction s2 = .jump s3 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s2 "299" hs2pc (by decide) (by decide) (by decide)]
    exact hc3
  have k4 : LeanLLVM.step (walkCalls sub) walkRealFunction s3 = .jump s4 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s3 "303" hs3pc (by decide) (by decide) (by decide)]
    exact hc4
  have k5 : LeanLLVM.step (walkCalls sub) walkRealFunction s4 = .jump s5 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s4 "304" hs4pc (by decide) (by decide) (by decide)]
    exact hc5
  have k6 : LeanLLVM.step (walkCalls sub) walkRealFunction s5 = .jump s6 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s5 "258" hs5pc (by decide) (by decide) (by decide)]
    exact hc6
  have k7 : LeanLLVM.step (walkCalls sub) walkRealFunction s6 = .jump t1 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s6 "280" hs6pc (by decide) (by decide) (by decide)]
    exact ht1
  have k8 : LeanLLVM.step (walkCalls sub) walkRealFunction t1 = .jump t2 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub t1 "286" ht1pc (by decide) (by decide) (by decide)]
    exact ht2
  have k9 : LeanLLVM.step (walkCalls sub) walkRealFunction t2 = .jump t3 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub t2 "578" ht2pc (by decide) (by decide) (by decide)]
    exact ht3
  have k10 : LeanLLVM.step (walkCalls sub) walkRealFunction t3 =
      .ret (some (.int 32 (BitVec.ofNat 32 0))) t4 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub t3 "579" ht3pc (by decide) (by decide) (by decide)]
    exact ht4
  have hrun : runFuel (walkCalls sub) 10 walkRealFunction (stateAt env s0) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) t4.mem) := by
    simp only [runFuel, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]
    rfl
  refine ⟨t4, hrun, Or.inl rfl, ⟨?_, ?_, ?_, ?_⟩, by decide⟩
  · intro j hj
    rw [hmem]
    rw [readBytes_writes4_outside s6.mem C R O Z hC hR hO hZ cslot rslot oslot errA
      (epA + j * 4) 4
      (by rcases hframeCEp with h | h <;> [left; right] <;> omega)
      (by rcases hframeREp with h | h <;> [left; right] <;> omega)
      (by rcases hframeOEp with h | h <;> [left; right] <;> omega)
      (by rcases hframeEEp with h | h <;> [left; right] <;> omega)]
    exact hsim6.hepMem j hj
  · rw [hmem]
    rw [readBytes_writes4_outside s6.mem C R O Z hC hR hO hZ cslot rslot oslot errA
      xslot 8
      (by rcases hframeCX with h | h <;> [left; right] <;> omega)
      (by rcases hframeRX with h | h <;> [left; right] <;> omega)
      (by rcases hframeOX with h | h <;> [left; right] <;> omega)
      (by rcases hframeEX with h | h <;> [left; right] <;> omega)]
    exact hsim6.hxjMem
  · exact hrecs
  · intro j hj
    have hsp0 : (⟨k + 1, 0, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ : WSt).sp = 0 := rfl
    omega

/-- The object close's refusing return: the direct depth-one branch and the
refusal re-entry compose into a completed run with status one. -/
noncomputable def walkSummary_close_refuse
    (sub : Calls) (env : Env) (s0 : State)
    (l : Limits) (bs : List UInt8) (ep xp : List Nat) (hi : Bool)
    (k sp frame : Nat) (stk : List Nat) (p n : Nat) (out : List UInt64)
    (epA xslot xj nxp o winA stkA : Nat)
    (errA a21 a22 : Nat)
    (hpc : s0.pc = "280")
    (hpre : s0.pre = some "198")
    (hsp1 : sp = 1)
    (hk : lookupName env "%161" = some (.int 64 (BitVec.ofNat 64 k)))
    (h50 : lookupName env "%50" = some (.int 32 (BitVec.ofNat 32 sp)))
    (h51 : lookupName env "%51" = some (.int 8 (BitVec.ofNat 8 frame)))
    (hframe : frame = 0)
    (hnlt : n < 2 ^ 30)
    (hklt : k + 1 < 2 ^ 63)
    (hcountlt : out.length < 2 ^ 63)
    (hclose : epAt ep n k < n)
    (hclose32 : epAt ep n k < 2 ^ 32)
    (hbyte : readBytes (stateAt env s0).mem (winA + epAt ep n k) 1 = some [0x7D])
    (hatB : atB bs (epAt ep n k) = 0x7D)
    (hdisjEp : epA + (ep.length + 1) * 4 ≤ o + 8 * out.length ∨
      o + 8 * out.length + 8 ≤ epA)
    (hdisjX : xslot + 8 ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ xslot)
    (hdisjStk : stkA + sp ≤ o + 8 * out.length ∨ o + 8 * out.length + 8 ≤ stkA)
    (hsim : WalkSim (stateAt env s0) n ep epA xslot xj nxp
      ⟨k, sp, frame, stk, p, out⟩ o "%205" winA stkA)
    (hkleA : k + 1 ≤ ep.length)
    (htrail : epAt ep n (k + 1) < n)
    (htrail32 : epAt ep n (k + 1) < 2 ^ 32)
    (h13 : lookupName env "%13" = some (.ptr errA))
    (h23 : lookupName env "%23" = some (.ptr (errA + 4)))
    (h24 : lookupName env "%24" = some (.ptr (errA + 8)))
    (h21 : lookupName env "%21" = some (.ptr a21))
    (h22 : lookupName env "%22" = some (.ptr a22))
    (hdisjE : o + 8 * (out.length + 1) ≤ errA ∨ errA + 16 ≤ o)
    (hframeEEp : epA + (ep.length + 1) * 4 ≤ errA ∨ errA + 16 ≤ epA)
    (hframeEX : xslot + 8 ≤ errA ∨ errA + 16 ≤ xslot) :
    WalkSummary (walkCalls sub) walkRealFunction (stateAt env s0)
      n ep epA xslot xj o stkA statusInvalid
      ⟨k + 1, 0, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ 10 3 := by
  classical
  have hC0 := afterValue_closeObj sub env s0 l bs ep xp hi k sp frame stk p n out epA xslot
    xj nxp o winA stkA hpc hpre hk h50 h51 (by omega) (by omega) hframe hnlt (by omega) hcountlt
    hclose hclose32 hbyte hatB hdisjEp hdisjX hdisjStk hsim
  let s1 : State := Classical.choose hC0
  have hC1 := Classical.choose_spec hC0
  have hs1 : s1 = Classical.choose hC0 := rfl
  rw [← hs1] at hC1
  let s2 : State := Classical.choose hC1
  have hC2 := Classical.choose_spec hC1
  have hs2 : s2 = Classical.choose hC1 := rfl
  rw [← hs2] at hC2
  let s3 : State := Classical.choose hC2
  have hC3 := Classical.choose_spec hC2
  have hs3 : s3 = Classical.choose hC2 := rfl
  rw [← hs3] at hC3
  let s4 : State := Classical.choose hC3
  have hC4 := Classical.choose_spec hC3
  have hs4 : s4 = Classical.choose hC3 := rfl
  rw [← hs4] at hC4
  let s5 : State := Classical.choose hC4
  have hC5 := Classical.choose_spec hC4
  have hs5 : s5 = Classical.choose hC4 := rfl
  rw [← hs5] at hC5
  let s6 : State := Classical.choose hC5
  have hC6 := Classical.choose_spec hC5
  have hs6 : s6 = Classical.choose hC5 := rfl
  rw [← hs6] at hC6
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6,
    hs1pc, hs2pc, hs3pc, hs4pc, hs5pc, _, _, hbranch⟩ := hC6
  obtain ⟨_, hs6pc, hs6pre, hsim6, h261, h262⟩ :=
    hbranch.resolve_right (fun h => h.1 hsp1)
  have e280 : ∀ r, (∀ i ∈ block280.instrs, i.dst? ≠ some r) →
      lookupName s1.env r = lookupName env r :=
    fun r hr => step_jump_lookupName (s := stateAt env s0) (f := walkCutFunction) sub
      (b := block280) (by simpa [stateAt, block280] using hpc) (by decide) hr hc1
  have e292 : ∀ r, (∀ i ∈ block292.instrs, i.dst? ≠ some r) →
      lookupName s2.env r = lookupName s1.env r :=
    fun r hr => step_jump_lookupName sub (b := block292) hs1pc (by decide) hr hc2
  have e299 : ∀ r, (∀ i ∈ block299.instrs, i.dst? ≠ some r) →
      lookupName s3.env r = lookupName s2.env r :=
    fun r hr => step_jump_lookupName sub (b := block299) hs2pc (by decide) hr hc3
  have e303 : ∀ r, (∀ i ∈ block303.instrs, i.dst? ≠ some r) →
      lookupName s4.env r = lookupName s3.env r :=
    fun r hr => step_jump_lookupName sub (b := block303) hs3pc (by decide) hr hc4
  have e304 : ∀ r, (∀ i ∈ block304.instrs, i.dst? ≠ some r) →
      lookupName s5.env r = lookupName s4.env r :=
    fun r hr => step_jump_lookupName sub (b := block304) hs4pc (by decide) hr hc5
  have e258 : ∀ r, (∀ i ∈ block258.instrs, i.dst? ≠ some r) →
      lookupName s6.env r = lookupName s5.env r :=
    fun r hr => step_jump_lookupName sub (b := block258) hs5pc (by decide) hr hc6
  have f6 : lookupName s6.env "%13" = some (.ptr errA) := by
    rw [e258 "%13" (all_dst_ne (by decide)), e304 "%13" (all_dst_ne (by decide)),
        e303 "%13" (all_dst_ne (by decide)), e299 "%13" (all_dst_ne (by decide)),
        e292 "%13" (all_dst_ne (by decide)), e280 "%13" (all_dst_ne (by decide))]
    exact h13
  have g6 : lookupName s6.env "%21" = some (.ptr a21) := by
    rw [e258 "%21" (all_dst_ne (by decide)), e304 "%21" (all_dst_ne (by decide)),
        e303 "%21" (all_dst_ne (by decide)), e299 "%21" (all_dst_ne (by decide)),
        e292 "%21" (all_dst_ne (by decide)), e280 "%21" (all_dst_ne (by decide))]
    exact h21
  have i6 : lookupName s6.env "%22" = some (.ptr a22) := by
    rw [e258 "%22" (all_dst_ne (by decide)), e304 "%22" (all_dst_ne (by decide)),
        e303 "%22" (all_dst_ne (by decide)), e299 "%22" (all_dst_ne (by decide)),
        e292 "%22" (all_dst_ne (by decide)), e280 "%22" (all_dst_ne (by decide))]
    exact h22
  have j6 : lookupName s6.env "%23" = some (.ptr (errA + 4)) := by
    rw [e258 "%23" (all_dst_ne (by decide)), e304 "%23" (all_dst_ne (by decide)),
        e303 "%23" (all_dst_ne (by decide)), e299 "%23" (all_dst_ne (by decide)),
        e292 "%23" (all_dst_ne (by decide)), e280 "%23" (all_dst_ne (by decide))]
    exact h23
  have k6' : lookupName s6.env "%24" = some (.ptr (errA + 8)) := by
    rw [e258 "%24" (all_dst_ne (by decide)), e304 "%24" (all_dst_ne (by decide)),
        e303 "%24" (all_dst_ne (by decide)), e299 "%24" (all_dst_ne (by decide)),
        e292 "%24" (all_dst_ne (by decide)), e280 "%24" (all_dst_ne (by decide))]
    exact h24
  have hS0 := afterValue_refuse_reentry sub s6.env s6 l bs ep xp hi (k + 1) 0 (stk.headD 0)
    stk.tail (epAt ep n k) n (recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out)
    epA xslot xj nxp o winA stkA errA a21 a22
    (by simpa [stateAt] using hs6pc) (by simpa [stateAt] using hs6pre) h261
    (by simpa [hsp1] using h262) rfl hkleA hnlt hklt htrail htrail32 f6 j6 k6' g6 i6
    (by simpa [hsp1] using hsim6)
  let t1 : State := Classical.choose hS0
  have hS1 := Classical.choose_spec hS0
  let t2 : State := Classical.choose hS1
  have hS2 := Classical.choose_spec hS1
  let t3 : State := Classical.choose hS2
  have hS3 := Classical.choose_spec hS2
  let t4 : State := Classical.choose hS3
  have hS4 := Classical.choose_spec hS3
  obtain ⟨ht1, ht2, ht3, ht4, ht1pc, ht2pc, ht3pc, _, _, _, _, _⟩ := hS4
  have hN0 := refuse_ret_mem sub s6 t1 t2 t3 t4 errA hs6pc hs6pre f6 j6 k6' ht1pc ht2pc
    ht3pc ht1 ht2 ht3 ht4
  let E1 : List UInt8 := Classical.choose hN0
  have hN1 := Classical.choose_spec hN0
  have hsE1 : E1 = Classical.choose hN0 := rfl
  rw [← hsE1] at hN1
  let E2 : List UInt8 := Classical.choose hN1
  have hN2 := Classical.choose_spec hN1
  have hsE2 : E2 = Classical.choose hN1 := rfl
  rw [← hsE2] at hN2
  let E3 : List UInt8 := Classical.choose hN2
  have hN3 := Classical.choose_spec hN2
  have hsE3 : E3 = Classical.choose hN2 := rfl
  rw [← hsE3] at hN3
  obtain ⟨hE1, hE2, hE3, hmem⟩ := hN3
  have k1 : LeanLLVM.step (walkCalls sub) walkRealFunction (stateAt env s0) = .jump s1 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub (stateAt env s0) "280"
      (by simpa [stateAt] using hpc) (by decide) (by decide) (by decide)]
    exact hc1
  have k2 : LeanLLVM.step (walkCalls sub) walkRealFunction s1 = .jump s2 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s1 "292" hs1pc (by decide) (by decide) (by decide)]
    exact hc2
  have k3 : LeanLLVM.step (walkCalls sub) walkRealFunction s2 = .jump s3 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s2 "299" hs2pc (by decide) (by decide) (by decide)]
    exact hc3
  have k4 : LeanLLVM.step (walkCalls sub) walkRealFunction s3 = .jump s4 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s3 "303" hs3pc (by decide) (by decide) (by decide)]
    exact hc4
  have k5 : LeanLLVM.step (walkCalls sub) walkRealFunction s4 = .jump s5 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s4 "304" hs4pc (by decide) (by decide) (by decide)]
    exact hc5
  have k6 : LeanLLVM.step (walkCalls sub) walkRealFunction s5 = .jump s6 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s5 "258" hs5pc (by decide) (by decide) (by decide)]
    exact hc6
  have k7 : LeanLLVM.step (walkCalls sub) walkRealFunction s6 = .jump t1 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub s6 "280" hs6pc (by decide) (by decide) (by decide)]
    exact ht1
  have k8 : LeanLLVM.step (walkCalls sub) walkRealFunction t1 = .jump t2 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub t1 "286" ht1pc (by decide) (by decide) (by decide)]
    exact ht2
  have k9 : LeanLLVM.step (walkCalls sub) walkRealFunction t2 = .jump t3 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub t2 "291" ht2pc (by decide) (by decide) (by decide)]
    exact ht3
  have k10 : LeanLLVM.step (walkCalls sub) walkRealFunction t3 =
      .ret (some (.int 32 (BitVec.ofNat 32 1))) t4 := by
    rw [← step_walkCut_eq_walkReal_of_pc sub t3 "579" ht3pc (by decide) (by decide) (by decide)]
    exact ht4
  have hrun : runFuel (walkCalls sub) 10 walkRealFunction (stateAt env s0) =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusInvalid))) t4.mem) := by
    simp only [runFuel, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]
    rfl
  refine ⟨t4, hrun, Or.inr rfl, ⟨?_, ?_, ?_, ?_⟩, by decide⟩
  · intro j hj
    rw [hmem]
    rw [readBytes_writes291_outside s6.mem E1 E2 E3 hE1 hE2 hE3 errA (epA + j * 4) 4
      (by rcases hframeEEp with h | h
          · left; omega
          · right; omega)]
    exact hsim6.hepMem j hj
  · rw [hmem]
    rw [readBytes_writes291_outside s6.mem E1 E2 E3 hE1 hE2 hE3 errA xslot 8
      (by rcases hframeEX with h | h
          · left; omega
          · right; omega)]
    exact hsim6.hxjMem
  · intro j hj
    have hj' : j < out.length + 1 := by simpa using hj
    rw [hmem]
    rw [readBytes_writes291_outside s6.mem E1 E2 E3 hE1 hE2 hE3 errA (o + 8 * j) 8
      (by rcases hdisjE with h | h
          · left; omega
          · right; omega)]
    exact hsim6.hbuf j hj
  · intro j hj
    have hsp0 : (⟨k + 1, 0, stk.headD 0, stk.tail, epAt ep n k,
        recWord 3 (epAt ep n k) (epAt ep n k + 1) :: out⟩ : WSt).sp = 0 := rfl
    omega

/-! ### The fuel bound -/

/-- A completed summary's block count lifts to the model's own fuel. -/
theorem walkSummary_fuel_bound
    {sub : Calls} {f : Function} {s : State}
    {n : Nat} {ep : List Nat} {epA xslot xj o stkA : Nat}
    {status : Nat} {w' : WSt} {blocks phases : Nat}
    (h : WalkSummary (walkCalls sub) f s n ep epA xslot xj o stkA status w' blocks phases)
    (hphases : phases ≤ 2 * ep.length + 1) :
    runFuel (walkCalls sub) (16 * (2 * ep.length + 1) + 8) f s =
      some (.ret (some (.int 32 (BitVec.ofNat 32 status))) h.s'.mem) := by
  have hb : blocks ≤ 16 * (2 * ep.length + 1) + 8 := by
    have := h.hbound
    omega
  exact runFuel_mono_le hb h.hrun

/-- The fuel bound at the concrete three-entry document. -/
example (sub : Calls) (s : State) (w' : WSt)
    (h : WalkSummary (walkCalls sub) walkRealFunction s 3 [0, 1, 2] 8 24 0 0 40
      statusOk w' 10 3) :
    runFuel (walkCalls sub) (16 * (2 * [0, 1, 2].length + 1) + 8) walkRealFunction s =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) h.s'.mem) :=
  walkSummary_fuel_bound (sub := sub) h (by decide)

/-! ### The negative controls -/

/-- The concrete cutpoint witness holds for the empty record list; the same
state with a record word the buffer does not hold is rejected. -/
theorem wrong_cutpoint_rejected :
    ¬ WalkSim (stateAt witnessEnv witnessState) 3 [0, 2] 8 24 0 0
        ⟨0, 0, 0, [], 0, [recWord 2 0 1]⟩ 32 "%238" 0 40 := by
  intro h
  have hb := h.hbuf 0 (by decide)
  simp only [stateAt, Nat.mul_zero, Nat.add_zero, witnessState] at hb
  have hz : readBytes witnessMem 32 8 = none := by decide
  rw [hz] at hb
  cases hb

/-- The synthetic cutpoint AST cannot host the real entry theorem: it has no
block named by the entry label, while the real function's entry is there. -/
theorem synthetic_entry_absent :
    walkCutFunction.findBlock walkEntryLabel = none ∧
    walkRealFunction.findBlock walkEntryLabel = some blockEntry := by
  constructor <;> decide

/-! ### Axiom pins -/

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.block39_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block39_run

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.WalkFrame.of_walkSim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms WalkFrame.of_walkSim

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.step_walkCut_eq_walkReal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_walkCut_eq_walkReal

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.step_walkCut_eq_walkReal_of_pc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_walkCut_eq_walkReal_of_pc

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.walk_entry_guarded_from_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_entry_guarded_from_39

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.walk_entry_unguarded_from_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_entry_unguarded_from_43

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.WalkSummary.cons_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WalkSummary.cons_phase

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.walkSummary_close_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walkSummary_close_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.walkSummary_close_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walkSummary_close_refuse

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.walkSummary_fuel_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walkSummary_fuel_bound

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.wrong_cutpoint_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms wrong_cutpoint_rejected

/-- info: 'LeanLLVM.Refinement.JsonTapeWalkEntrySim.synthetic_entry_absent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms synthetic_entry_absent

end LeanLLVM.Refinement.JsonTapeWalkEntrySim
