/-
C3a: the post-loop UTF-8 refusal writer at `pc = "167"`.

This module proves the writer row only: from a state at the refusal block `167`,
with the cells that block reads (`%1`, `%7`, `%18`, `%21`, `%53`, `%13`, `%14`,
`%15`) and a zeroed outcome header, the emitted body stores the refusal header
`headerBytes 1 7 0 0 bs.length 0`, writes nothing outside the 48-byte header,
returns the status word `1`, and reaches that `ret` in two control steps
(`167 → 245 → ret`).  The run is over `stageCallsUtf8`, the environment F1
(`staging_utf8_call_branch`) ends in.

The whole-run frame (`UnchangedOutside mem M' (StageUtf8RefusalWrites bs fr)`,
where `mem` is the `StagePre` memory) is C3c and is not proved here; the refusal
block's own frame is the 48-byte header, and `StageUtf8RefusalWrites` is recorded
below for C3's composition.

**Axiom expectations.** `staging_utf8_refusal_writer` and `denote_167` are pinned
at the end of the module; the observed lines are at or below
`[propext, Classical.choice, Quot.sound]`.
-/
import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8Post

namespace LeanLLVM.Refinement.JsonTapeStaging

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option linter.unusedVariables false

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonEntrySteps
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics

/-- The whole-run write set of the post-loop UTF-8 refusal: the gate's arena and
window, the block loop's regions, and the 48-byte header.  C3c states the frame
over this list; the refusal block's own frame (proved here) is the header
entry alone. -/
def StageUtf8RefusalWrites {l : Limits} (bs : List UInt8) (fr : StageFrame l bs) :
    List (Nat × Nat) :=
  [(fr.base, arenaBytes bs), (fr.arena.win - 3, 3 + 64 * blocksOf bs.length),
   (fr.arena.ep, 4 * fr.arena.epWords), (fr.arena.xp, 4 * fr.arena.xpWords),
   (fr.xcount, 8), (fr.carry, 24), (fr.masks, 48), (fr.xcarry, 16), (fr.entw, 8),
   (fr.out, 48)]

/-! ### Blocks 167 and 245

The refusal block and the epilogue's status `phi`, as the fixture carries them. -/

private def blk167 : Block :=
  { name := "167",
    instrs :=
      [.callVoid "free" [(.ptr, .reg "%53")],
       .store (.int 64) (lit 64 1) (.reg "%7"),
       .store (.int 64) (lit 64 7) (.reg "%18"),
       .store (.int 64) (.reg "%1") (.reg "%21"),
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 16), (.ptr, .reg "%15")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 48), (.ptr, .reg "%14")],
       .callVoid "llvm.lifetime.end.p0" [(.int 64, lit 64 24), (.ptr, .reg "%13")]],
    term := .br "245" }

private def blk245 : Block :=
  { name := "245",
    instrs :=
      [.phi "%246" (.int 64)
        [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)]],
    term := .ret (.int 64) (some (.reg "%246")) }

private theorem findBlock_167 :
    tapeStagingFunction.findBlock "167" = some blk167 := by decide

private theorem findBlock_245 :
    tapeStagingFunction.findBlock "245" = some blk245 := by decide

private theorem hstore1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
private theorem hstore7 : (BitVec.ofInt 64 7).toNat = 7 := by decide

/-- The refusal block's three header stores over a memory: status `1`, reason
`7`, and the document length, at `out`, `out + 8` and `out + 32`. -/
private def refusalMem (out n : Nat) (m : Mem) : Mem :=
  writeBytes (writeBytes (writeBytes m out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
    (out + 32) (natToBytes n 8)

/-- `stageCallsUtf8` is `stageCalls` away from the UTF-8 symbol. -/
private theorem stageCallsUtf8_apply_ne (arena win : Nat) (callee : String)
    (h : callee ≠ utf8Symbol) :
    stageCallsUtf8 arena win callee = stageCalls arena win callee := by
  funext args mem next
  simp only [stageCallsUtf8]
  rw [ite_eq_right h]

/-- `free` answers void and leaves memory and allocator where they were, for any
one argument. -/
private theorem stageCallsUtf8_free (arena win : Nat) (v : Value) (m : Mem) (nx : Nat) :
    stageCallsUtf8 arena win "free" [v] m nx =
      some { ret := voidRet, mem := m, next := nx } := by
  rw [stageCallsUtf8_apply_ne arena win "free" (by decide)]
  simp only [stageCalls]
  rw [ite_eq_right (by decide : ¬ ("free" = "malloc"))]
  rfl

/-! ### Instruction and chain steps -/

/-- `store i64 <imm>, ptr %p`. -/
private theorem step_store_imm64 (calls : Calls) (env : Env) (s : State) (p : String)
    {c : BitVec 64} {a : Nat} (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (stateAt env s) (.store (.int 64) (.imm (.int 64 c)) (.reg p)) =
      some (stateAt env ({ s with mem := writeBytes s.mem a (natToBytes c.toNat 8) })) := by
  rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_store (vv := .int 64 c) (a := a)
    (s' := stateAt env ({ s with mem := writeBytes s.mem a (natToBytes c.toNat 8) }))
    (hv := LeanLLVM.Refinement.BlockEval.evalOperand_lit_of (stateAt env s) 64 c)
    (hp := LeanLLVM.Refinement.BlockEval.evalOperand_reg_of env s p (.ptr a) hp)]
  simp [storeValue, stateAt]

private theorem denoteCode_store_imm64 (calls : Calls) (env : Env) (s : State) (p : String)
    {c : BitVec 64} {a : Nat} (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.imm (.int 64 c)) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt env ({ s with mem := writeBytes s.mem a (natToBytes c.toNat 8) })) := by
  rw [denoteCode_cons_of _ _ _ _ _
    (step_store_imm64 calls env s p hp (c := c) (a := a))]

/-- `call void <callee>(ptr %o1)`. -/
private theorem denoteCode_callVoid1 (calls : Calls) (env : Env) (s : State) (callee : String)
    (o1 : Operand) {v1 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (hc : calls callee [v1] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee [(Ty.ptr, o1)] :: is) (stateAt env s) =
      denoteCode calls is (stateAt env ({ s with mem := r.mem, next := r.next })) := by
  have hargs : evalOperands (stateAt env s) [(Ty.ptr, o1)] = some [v1] := by
    simp only [evalOperands, h1]
  have hstep : evalInstr calls (stateAt env s) (.callVoid callee [(Ty.ptr, o1)]) =
      some (stateAt env ({ s with mem := r.mem, next := r.next })) := by
    simp only [stateAt] at hargs hc ⊢
    simp only [evalInstr, hargs, hc]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

/-- `call void <callee>(i64 %o1, ptr %o2)`: the `lifetime.end` shape. -/
private theorem denoteCode_callVoid2IP (calls : Calls) (env : Env) (s : State)
    (callee : String) (o1 o2 : Operand) {v1 v2 : Value} {r : CallOutcome}
    (h1 : evalOperand (stateAt env s) o1 = some v1)
    (h2 : evalOperand (stateAt env s) o2 = some v2)
    (hc : calls callee [v1, v2] s.mem s.next = some r) (is : List Instr) :
    denoteCode calls (.callVoid callee [(Ty.int 64, o1), (Ty.ptr, o2)] :: is)
        (stateAt env s) =
      denoteCode calls is (stateAt env ({ s with mem := r.mem, next := r.next })) := by
  have hargs : evalOperands (stateAt env s) [(Ty.int 64, o1), (Ty.ptr, o2)] =
      some [v1, v2] := by
    simp only [evalOperands, h1, h2]
  have hstep : evalInstr calls (stateAt env s)
      (.callVoid callee [(Ty.int 64, o1), (Ty.ptr, o2)]) =
      some (stateAt env ({ s with mem := r.mem, next := r.next })) := by
    simp only [stateAt] at hargs hc ⊢
    simp only [evalInstr, hargs, hc]
  exact denoteCode_cons_of calls _ is _ _ hstep (by rfl)

/-! ### Block 167's instruction effect -/

/-- **Block `167`.**  `free(%53)`, the three header stores (status `1` at
`%7`, reason `7` at `%18`, the length at `%21`), and the three lifetime ends.
The memory is the three header stores; the environment and allocator cursor are
untouched. -/
theorem denote_167 (l : Limits) (bs : List UInt8) {fr : StageFrame l bs}
    (env : Env) (s : State) {n : BitVec 64} {a53 a13 a14 a15 : Nat}
    (h1 : lookupName env "%1" = some (.int 64 n))
    (h7 : lookupName env "%7" = some (.ptr fr.out))
    (h18 : lookupName env "%18" = some (.ptr (fr.out + 8)))
    (h21 : lookupName env "%21" = some (.ptr (fr.out + 32)))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h13 : lookupName env "%13" = some (.ptr a13))
    (h14 : lookupName env "%14" = some (.ptr a14))
    (h15 : lookupName env "%15" = some (.ptr a15)) :
    denoteCode (stageCallsUtf8 fr.base fr.arena.win) blk167.instrs (stateAt env s) =
      some (stateAt env ({ s with mem := refusalMem fr.out n.toNat s.mem })) := by
  dsimp only [blk167]
  simp only [lit, JsonPipelineIR.lit]
  rw [denoteCode_callVoid1 _ _ _ _ _ ?_ ?_ _]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 1) (a := fr.out) _ _ _ _ ?_ _]
  rw [denoteCode_store_imm64 (c := BitVec.ofInt 64 7) (a := fr.out + 8) _ _ _ _ ?_ _]
  rw [denoteCode_store64 (x := n) (a := fr.out + 32) _ _ _ "%1" "%21" ?_ ?_ _]
  rw [denoteCode_callVoid2IP _ _ _ "llvm.lifetime.end.p0"
    (.imm (.int 64 (BitVec.ofInt 64 16))) (.reg "%15") ?_ ?_ ?_ _]
  rw [denoteCode_callVoid2IP _ _ _ "llvm.lifetime.end.p0"
    (.imm (.int 64 (BitVec.ofInt 64 48))) (.reg "%14") ?_ ?_ ?_ _]
  rw [denoteCode_callVoid2IP _ _ _ "llvm.lifetime.end.p0"
    (.imm (.int 64 (BitVec.ofInt 64 24))) (.reg "%13") ?_ ?_ ?_ _]
  all_goals (try (first
    | exact evalOperand_reg_of env _ "%53" (.ptr a53) h53
    | exact evalOperand_reg_of env _ "%15" (.ptr a15) h15
    | exact evalOperand_reg_of env _ "%14" (.ptr a14) h14
    | exact evalOperand_reg_of env _ "%13" (.ptr a13) h13
    | exact evalOperand_lit_of _ 64 _
    | exact stageCallsUtf8_free fr.base fr.arena.win (.ptr a53) _ _
    | assumption))
  all_goals (try (simp only [stateAt, denoteCode, refusalMem,
    hstore1, hstore7]))
  all_goals (try rfl)

/-- The refusal block's effect at a state whose own environment is `env`: the
plain-state form C3a's step consumes. -/
private theorem denote_167_plain (l : Limits) (bs : List UInt8) {fr : StageFrame l bs}
    (env : Env) (s : State) (hs : s.env = env) {n : BitVec 64} {a53 a13 a14 a15 : Nat}
    (h1 : lookupName env "%1" = some (.int 64 n))
    (h7 : lookupName env "%7" = some (.ptr fr.out))
    (h18 : lookupName env "%18" = some (.ptr (fr.out + 8)))
    (h21 : lookupName env "%21" = some (.ptr (fr.out + 32)))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h13 : lookupName env "%13" = some (.ptr a13))
    (h14 : lookupName env "%14" = some (.ptr a14))
    (h15 : lookupName env "%15" = some (.ptr a15)) :
    denoteCode (stageCallsUtf8 fr.base fr.arena.win) blk167.instrs s =
      some { s with mem := refusalMem fr.out n.toNat s.mem } := by
  cases hs
  simpa only [stateAt] using
    denote_167 (l := l) (bs := bs) (fr := fr) (env := s.env) s
      (n := n) (a53 := a53) (a13 := a13) (a14 := a14) (a15 := a15)
      h1 h7 h18 h21 h53 h13 h14 h15

/-! ### The two control steps -/

private theorem runFuel_jump_succ {calls : Calls} {f : Function} {s s' : State}
    {o : Outcome} {n : Nat} (hs : LeanLLVM.step calls f s = .jump s')
    (h : runFuel calls n f s' = some o) : runFuel calls (n + 1) f s = some o := by
  simp only [runFuel, hs]
  exact h

private theorem runFuel_ret_succ {calls : Calls} {f : Function} {s s' : State}
    {v : Option Value} {n : Nat} (hs : LeanLLVM.step calls f s = .ret v s') :
    runFuel calls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, hs]

/-- Block `167`'s step: the three header stores run and the terminator branches
to `245`, with the predecessor recorded as `167`. -/
private theorem step_167 (l : Limits) (bs : List UInt8) {fr : StageFrame l bs}
    (env : Env) (mem : Mem) (nxt : Nat) {n : BitVec 64} {a53 a13 a14 a15 : Nat}
    (h1 : lookupName env "%1" = some (.int 64 n))
    (h7 : lookupName env "%7" = some (.ptr fr.out))
    (h18 : lookupName env "%18" = some (.ptr (fr.out + 8)))
    (h21 : lookupName env "%21" = some (.ptr (fr.out + 32)))
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h13 : lookupName env "%13" = some (.ptr a13))
    (h14 : lookupName env "%14" = some (.ptr a14))
    (h15 : lookupName env "%15" = some (.ptr a15)) :
    LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction
      { env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } =
      .jump { env := env, mem := refusalMem fr.out n.toNat mem, next := nxt,
              pc := "245", pre := some "167" } := by
  have hcode : denoteCode (stageCallsUtf8 fr.base fr.arena.win) blk167.instrs
      ({ env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } : State) =
      some ({ env := env, mem := refusalMem fr.out n.toNat mem, next := nxt,
              pc := "167", pre := some "120" } : State) :=
    denote_167_plain (l := l) (bs := bs) (fr := fr) env
      { env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } rfl
      (n := n) (a53 := a53) (a13 := a13) (a14 := a14) (a15 := a15)
      h1 h7 h18 h21 h53 h13 h14 h15
  have hfind : tapeStagingFunction.findBlock
      ({ env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } : State).pc =
      some blk167 := by
    show tapeStagingFunction.findBlock "167" = some blk167
    exact findBlock_167
  rw [step_of_block hfind hcode]
  rw [show blk167.term = .br "245" from rfl, LeanLLVM.Refinement.JsonEntrySteps.execTerm_br]

/-- Block `245`'s step: the epilogue's status `phi` selects the `167` arm
(status word `1`), and the block returns it. -/
private theorem step_245 (l : Limits) (bs : List UInt8) {fr : StageFrame l bs}
    (env : Env) (mem : Mem) (nxt : Nat) :
    LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction
      { env := env, mem := mem, next := nxt, pc := "245", pre := some "167" } =
      .ret (some (.int 64 1))
        { env := ("%246", .int 64 (BitVec.ofInt 64 1)) :: env, mem := mem, next := nxt,
          pc := "245", pre := some "167" } := by
  have hone : (BitVec.ofInt 64 1) = (1 : BitVec 64) := by decide
  have hinc : phiIncoming "167"
      [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)] =
      some (lit 64 1) := by decide
  have hcode : denoteCode (stageCallsUtf8 fr.base fr.arena.win) blk245.instrs
      ({ env := env, mem := mem, next := nxt, pc := "245", pre := some "167" } : State) =
      some ({ env := ("%246", .int 64 (BitVec.ofInt 64 1)) :: env, mem := mem, next := nxt,
              pc := "245", pre := some "167" } : State) := by
    change denoteCode (stageCallsUtf8 fr.base fr.arena.win) blk245.instrs
      (stateAt env
        ({ env := env, mem := mem, next := nxt, pc := "245", pre := some "167" } : State)) =
      some (stateAt (("%246", .int 64 (BitVec.ofInt 64 1)) :: env)
        ({ env := env, mem := mem, next := nxt, pc := "245", pre := some "167" } : State))
    dsimp only [blk245]
    rw [denoteCode_phi (calls := stageCallsUtf8 fr.base fr.arena.win) (env := env)
      (s := { env := env, mem := mem, next := nxt, pc := "245", pre := some "167" })
      (d := "%246") (ty := .int 64)
      (inc := [("26", lit 64 2), ("40", lit 64 1), ("55", lit 64 5), ("167", lit 64 1)])
      (p := "167") (op := lit 64 1) (v := .int 64 (BitVec.ofInt 64 1))
      (by rfl) hinc (evalOperand_lit_of _ 64 _) [] (by rfl)]
    simp only [denoteCode_nil]
  have hfind : tapeStagingFunction.findBlock
      ({ env := env, mem := mem, next := nxt, pc := "245", pre := some "167" } : State).pc =
      some blk245 := by
    show tapeStagingFunction.findBlock "245" = some blk245
    exact findBlock_245
  rw [step_of_block hfind hcode]
  have hret : execTerm
      ({ env := ("%246", .int 64 (BitVec.ofInt 64 1)) :: env, mem := mem, next := nxt,
         pc := "245", pre := some "167" } : State)
      (.ret (.int 64) (some (.reg "%246"))) =
      .ret (some (.int 64 (BitVec.ofInt 64 1)))
        ({ env := ("%246", .int 64 (BitVec.ofInt 64 1)) :: env, mem := mem, next := nxt,
           pc := "245", pre := some "167" } : State) := by
    simp [execTerm, evalOperand]
  rw [show blk245.term = .ret (.int 64) (some (.reg "%246")) from rfl, hret, hone]

/-! ### The refusal header and its frame -/

private theorem natToBytes_zero : ∀ w : Nat, natToBytes 0 w = List.replicate w (0 : UInt8)
  | 0 => rfl
  | w + 1 => by
      show UInt8.ofNat (0 % 256) :: natToBytes (0 / 256) w =
        (0 : UInt8) :: List.replicate w 0
      rw [Nat.zero_mod, Nat.zero_div, natToBytes_zero w]
      rfl

/-- The refusal header as its six words. -/
private theorem headerBytes_refusal_words (n : Nat) :
    headerBytes 1 7 0 0 n 0 =
      (natToBytes 1 8 ++ natToBytes 7 8 ++ List.replicate 8 0 ++ List.replicate 8 0 ++
        natToBytes n 8 ++ List.replicate 8 0) := by
  simp only [headerBytes, wordBytes, natToBytes_zero]

/-- Six eight-byte reads are the forty-eight-byte read. -/
private theorem readBytes_48_of_words {m : Mem} {a : Nat}
    {w0 w1 w2 w3 w4 w5 : List UInt8}
    (h0 : readBytes m a 8 = some w0)
    (h1 : readBytes m (a + 8) 8 = some w1)
    (h2 : readBytes m (a + 16) 8 = some w2)
    (h3 : readBytes m (a + 24) 8 = some w3)
    (h4 : readBytes m (a + 32) 8 = some w4)
    (h5 : readBytes m (a + 40) 8 = some w5) :
    readBytes m a 48 = some (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5) := by
  have h01 : readBytes m a 16 = some (w0 ++ w1) := by
    have := readBytes_append m 8 a w0 8 w1 h0 (by simpa using h1)
    simpa using this
  have h012 : readBytes m a 24 = some (w0 ++ w1 ++ w2) := by
    have := readBytes_append m 16 a (w0 ++ w1) 8 w2 h01 (by simpa using h2)
    simpa using this
  have h0123 : readBytes m a 32 = some (w0 ++ w1 ++ w2 ++ w3) := by
    have := readBytes_append m 24 a (w0 ++ w1 ++ w2) 8 w3 h012 (by simpa using h3)
    simpa using this
  have h01234 : readBytes m a 40 = some (w0 ++ w1 ++ w2 ++ w3 ++ w4) := by
    have := readBytes_append m 32 a (w0 ++ w1 ++ w2 ++ w3) 8 w4 h0123 (by simpa using h4)
    simpa using this
  have := readBytes_append m 40 a (w0 ++ w1 ++ w2 ++ w3 ++ w4) 8 w5 h01234
    (by simpa using h5)
  simpa using this

/-- Eight untouched bytes of the zeroed header. -/
private theorem readBytes_replicate_zero_of_le {m : Mem} {a N k : Nat}
    (h : readBytes m a N = some (List.replicate N 0)) (hk : k + 8 ≤ N) :
    readBytes m (a + k) 8 = some (List.replicate 8 0) := by
  have hk' : k ≤ N := by omega
  have hN : N = k + (N - k) := by omega
  rw [hN] at h
  obtain ⟨_, hright⟩ := readBytes_split m a k (N - k) h
  rw [List.drop_replicate] at hright
  have hN2 : N - k = 8 + (N - k - 8) := by omega
  rw [hN2] at hright
  obtain ⟨h8, _⟩ := readBytes_split m (a + k) 8 (N - k - 8) hright
  rw [List.take_replicate] at h8
  rwa [min_eq_left (by omega)] at h8

/-- **The refusal header.**  From a memory whose 48-byte header is zero, the
three header stores produce `headerBytes 1 7 0 0 bs.length 0`. -/
private theorem header_after_refusal (mem : Mem) (bs : List UInt8) (out : Nat)
    (hbslt : bs.length < 2 ^ 64)
    (hhdr : readBytes mem out 48 = some (List.replicate 48 0)) :
    readBytes (refusalMem out bs.length mem) out 48 =
      some (headerBytes 1 7 0 0 bs.length 0) := by
  dsimp only [refusalMem]
  let M : Mem :=
    writeBytes (writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8)
      (natToBytes 7 8)) (out + 32) (natToBytes bs.length 8)
  have hw0 : readBytes M out 8 = some (natToBytes 1 8) := by
    dsimp only [M]
    rw [readBytes_writeBytes_frame
      (m := writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
      (bs := natToBytes bs.length 8) (start := out + 32) (p := out) (n := 8)
      (Or.inl (by omega))]
    rw [readBytes_writeBytes_frame (m := writeBytes mem out (natToBytes 1 8))
      (bs := natToBytes 7 8) (start := out + 8) (p := out) (n := 8)
      (Or.inl (by omega))]
    simpa [natToBytes_length] using
      readBytes_writeBytes_same mem (natToBytes 1 8) (addr := out)
  have hw1 : readBytes M (out + 8) 8 = some (natToBytes 7 8) := by
    dsimp only [M]
    rw [readBytes_writeBytes_frame
      (m := writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
      (bs := natToBytes bs.length 8) (start := out + 32) (p := out + 8) (n := 8)
      (Or.inl (by omega))]
    simpa [natToBytes_length] using
      readBytes_writeBytes_same (writeBytes mem out (natToBytes 1 8))
        (natToBytes 7 8) (addr := out + 8)
  have hw2 : readBytes M (out + 16) 8 = some (List.replicate 8 0) := by
    dsimp only [M]
    rw [readBytes_writeBytes_frame
      (m := writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
      (bs := natToBytes bs.length 8) (start := out + 32) (p := out + 16) (n := 8)
      (Or.inl (by omega))]
    rw [readBytes_writeBytes_frame (m := writeBytes mem out (natToBytes 1 8))
      (bs := natToBytes 7 8) (start := out + 8) (p := out + 16) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    rw [readBytes_writeBytes_frame (m := mem) (bs := natToBytes 1 8)
      (start := out) (p := out + 16) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    exact readBytes_replicate_zero_of_le hhdr (by omega)
  have hw3 : readBytes M (out + 24) 8 = some (List.replicate 8 0) := by
    dsimp only [M]
    rw [readBytes_writeBytes_frame
      (m := writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
      (bs := natToBytes bs.length 8) (start := out + 32) (p := out + 24) (n := 8)
      (Or.inl (by omega))]
    rw [readBytes_writeBytes_frame (m := writeBytes mem out (natToBytes 1 8))
      (bs := natToBytes 7 8) (start := out + 8) (p := out + 24) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    rw [readBytes_writeBytes_frame (m := mem) (bs := natToBytes 1 8)
      (start := out) (p := out + 24) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    exact readBytes_replicate_zero_of_le hhdr (by omega)
  have hw4 : readBytes M (out + 32) 8 = some (natToBytes bs.length 8) := by
    dsimp only [M]
    simpa [natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
        (natToBytes bs.length 8) (addr := out + 32)
  have hw5 : readBytes M (out + 40) 8 = some (List.replicate 8 0) := by
    dsimp only [M]
    rw [readBytes_writeBytes_frame
      (m := writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
      (bs := natToBytes bs.length 8) (start := out + 32) (p := out + 40) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    rw [readBytes_writeBytes_frame (m := writeBytes mem out (natToBytes 1 8))
      (bs := natToBytes 7 8) (start := out + 8) (p := out + 40) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    rw [readBytes_writeBytes_frame (m := mem) (bs := natToBytes 1 8)
      (start := out) (p := out + 40) (n := 8)
      (Or.inr (by simp [natToBytes_length]))]
    exact readBytes_replicate_zero_of_le hhdr (by omega)
  have hM := readBytes_48_of_words (m := M) (a := out) hw0 hw1 hw2 hw3 hw4 hw5
  rw [hM, headerBytes_refusal_words]

/-- The refusal block's own frame: the three stores lie inside the 48-byte
header. -/
private theorem unchanged_refusalMem (mem : Mem) (out n : Nat) :
    UnchangedOutside mem (refusalMem out n mem) [(out, 48)] := by
  dsimp only [refusalMem]
  have h0 : UnchangedOutside mem mem [(out, 48)] := UnchangedOutside.refl' mem [(out, 48)]
  have h1 : UnchangedOutside mem (writeBytes mem out (natToBytes 1 8)) [(out, 48)] :=
    h0.write_le (a := out) (w := 8)
      ⟨(out, 48), by simp, by omega, by omega⟩ (bs := natToBytes 1 8)
      (by rw [natToBytes_length])
  have h2 : UnchangedOutside mem
      (writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8) (natToBytes 7 8))
      [(out, 48)] :=
    h1.write_le (a := out + 8) (w := 8)
      ⟨(out, 48), by simp, by omega, by omega⟩ (bs := natToBytes 7 8)
      (by rw [natToBytes_length])
  have h3 : UnchangedOutside mem
      (writeBytes (writeBytes (writeBytes mem out (natToBytes 1 8)) (out + 8)
        (natToBytes 7 8)) (out + 32) (natToBytes n 8)) [(out, 48)] :=
    h2.write_le (a := out + 32) (w := 8)
      ⟨(out, 48), by simp, by omega, by omega⟩ (bs := natToBytes n 8)
      (by rw [natToBytes_length])
  exact h3

/-! ### C3a: the refusal writer row -/

/-- **The post-loop refusal writer.**  From the refusal block's own pre-state —
the cells `%1`, `%7`, `%18`, `%21`, `%53`, `%13`, `%14`, `%15` and a zeroed
outcome header — the emitted body writes `headerBytes 1 7 0 0 bs.length 0` at
`fr.out`, changes nothing outside the 48-byte header, and returns the status word
`1` in two control steps.

The `%53`, `%13`, `%14`, `%15` cells are needed only for `free` and the three
`lifetime.end` calls, which take any pointer; the row states them in the shape
the gate and the loop leave (`ptr`). -/
theorem staging_utf8_refusal_writer (l : Limits) (bs : List UInt8)
    {fr : StageFrame l bs} (env : Env) (mem : Mem) (nxt : Nat)
    (hbslt : bs.length < 2 ^ 64)
    (hhdr : readBytes mem fr.out 48 = some (List.replicate 48 0))
    (h1 : lookupName env "%1" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (h7 : lookupName env "%7" = some (.ptr fr.out))
    (h18 : lookupName env "%18" = some (.ptr (fr.out + 8)))
    (h21 : lookupName env "%21" = some (.ptr (fr.out + 32)))
    (a53 a13 a14 a15 : Nat)
    (h53 : lookupName env "%53" = some (.ptr a53))
    (h13 : lookupName env "%13" = some (.ptr a13))
    (h14 : lookupName env "%14" = some (.ptr a14))
    (h15 : lookupName env "%15" = some (.ptr a15)) :
    ∃ M' : Mem,
      runFuel (stageCallsUtf8 fr.base fr.arena.win) 2 tapeStagingFunction
        { env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } =
        some (.ret (some (.int 64 1)) M') ∧
      readBytes M' fr.out 48 = some (headerBytes 1 7 0 0 bs.length 0) ∧
      UnchangedOutside mem M' [(fr.out, 48)] := by
  have hwordN : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbslt]
  have hstep1 : LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction
      { env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } =
      .jump { env := env, mem := refusalMem fr.out bs.length mem, next := nxt,
              pc := "245", pre := some "167" } := by
    simpa [hwordN] using
      step_167 l bs env mem nxt (n := BitVec.ofNat 64 bs.length)
        (a53 := a53) (a13 := a13) (a14 := a14) (a15 := a15)
        h1 h7 h18 h21 h53 h13 h14 h15
  have hstep2 : LeanLLVM.step (stageCallsUtf8 fr.base fr.arena.win) tapeStagingFunction
      { env := env, mem := refusalMem fr.out bs.length mem, next := nxt,
        pc := "245", pre := some "167" } =
      .ret (some (.int 64 1))
        { env := ("%246", .int 64 (BitVec.ofInt 64 1)) :: env,
          mem := refusalMem fr.out bs.length mem, next := nxt,
          pc := "245", pre := some "167" } :=
    step_245 l bs env (refusalMem fr.out bs.length mem) nxt
  have hrun1 : runFuel (stageCallsUtf8 fr.base fr.arena.win) 1 tapeStagingFunction
      { env := env, mem := refusalMem fr.out bs.length mem, next := nxt,
        pc := "245", pre := some "167" } =
      some (.ret (some (.int 64 1)) (refusalMem fr.out bs.length mem)) := by
    have := runFuel_ret_succ (n := 0) hstep2
    simpa using this
  have hrun2 : runFuel (stageCallsUtf8 fr.base fr.arena.win) 2 tapeStagingFunction
      { env := env, mem := mem, next := nxt, pc := "167", pre := some "120" } =
      some (.ret (some (.int 64 1)) (refusalMem fr.out bs.length mem)) := by
    have := runFuel_jump_succ (n := 1) hstep1 hrun1
    simpa using this
  exact ⟨refusalMem fr.out bs.length mem, hrun2,
    header_after_refusal mem bs fr.out hbslt hhdr,
    unchanged_refusalMem mem fr.out bs.length⟩

/-! ### A witness

The refusal document `0x22 0xFF 0x22`: the length/BOM gate accepts it (three
bytes, no byte-order mark) and the UTF-8 stage refuses it.  The row is
instantiated at that document's frame and a refusal pre-state. -/

private def wBs : List UInt8 := [0x22, 0xFF, 0x22]

/-- The witness document passes the length and byte-order-mark gate arms. -/
private theorem wUtf8_gate_passes :
    ¬ (wBs.length > Limits.default.maxInput ∨ wBs.length > 2 ^ 30 - 1) ∧
    ¬ (wBs.length ≥ 3 ∧ wBs[0]? = some 0xEF ∧ wBs[1]? = some 0xBB ∧
      wBs[2]? = some 0xBF) := by decide

/-- The witness document fails the UTF-8 verdict. -/
private theorem wUtf8_verdict : kUtf8Verdict wBs = false := by decide

/-- The witness document's model outcome is the post-loop UTF-8 refusal. -/
private theorem wUtf8_stage : stage Limits.default wBs =
    .error { status := statusInvalid, reason := rBadUtf8, offset := wBs.length } := by decide

private def wAr : StageArena wBs 1024 :=
  { ep := 1024, xp := 1312, scratch := 1856, window := 1923, win := 1926,
    hEp := by decide, hXp := by decide, hScratch := by decide, hWindow := by decide,
    hWin := by decide }

private def wFr : StageFrame Limits.default wBs :=
  { data := 64, recv := 512, cap := 0, out := 4096, base := 1024, alloc := 8192,
    arena := wAr }

private def wMem : Mem := writeBytes [] wFr.out (List.replicate 48 0)

private def wEnv : Env :=
  [("%1", .int 64 (BitVec.ofNat 64 wBs.length)), ("%7", .ptr wFr.out),
   ("%18", .ptr (wFr.out + 8)), ("%21", .ptr (wFr.out + 32)),
   ("%53", .ptr 0), ("%13", .ptr 0), ("%14", .ptr 0), ("%15", .ptr 0)]

private theorem wUtf8_refusal_writer :
    ∃ M' : Mem,
      runFuel (stageCallsUtf8 wFr.base wFr.arena.win) 2 tapeStagingFunction
        { env := wEnv, mem := wMem, next := 0, pc := "167", pre := some "120" } =
        some (.ret (some (.int 64 1)) M') ∧
      readBytes M' wFr.out 48 = some (headerBytes 1 7 0 0 wBs.length 0) ∧
      UnchangedOutside wMem M' [(wFr.out, 48)] :=
  staging_utf8_refusal_writer (l := Limits.default) (bs := wBs) (fr := wFr)
    (env := wEnv) (mem := wMem) (nxt := 0)
    (hbslt := by decide)
    (hhdr := (by
      show readBytes (writeBytes ([] : Mem) wFr.out (List.replicate 48 0)) wFr.out 48 =
        some (List.replicate 48 0)
      simpa using readBytes_writeBytes_same ([] : Mem) (List.replicate 48 0) (addr := wFr.out)))
    (h1 := by decide) (h7 := by decide) (h18 := by decide) (h21 := by decide)
    (a53 := 0) (a13 := 0) (a14 := 0) (a15 := 0)
    (h53 := by decide) (h13 := by decide) (h14 := by decide) (h15 := by decide)

/-! ### Axiom pins -/

#print axioms staging_utf8_refusal_writer -- expected: [propext, Quot.sound]
#print axioms denote_167 -- expected: [propext, Quot.sound]
#print axioms wUtf8_refusal_writer -- expected: [propext, Quot.sound]

end LeanLLVM.Refinement.JsonTapeStaging
