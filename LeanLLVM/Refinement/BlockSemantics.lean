/-
The generic vocabulary a block proof computes with.

`evalInstr` is the semantics' one-instruction step, and every block proof in this
repository rewrites against its branch for a constructor rather than unfolding
the definition: a hundred-step simulation written as a `simp [evalInstr]`
obligation is unreadable, while the same simulation as one rewrite per
instruction is not.  The lemmas here are those branches, stated at operands the
caller has already read, plus the run-level fact that a block writing none of a
name leaves that name where it was.  They quantify only over the semantics —
`State`, `Instr`, `Calls`, `Function` — so a body over any instruction stream
instantiates them, and no grammar, token, tape or mask appears below.

`storeValue_env` and `evalInstr_env_pre` classify a step's environment effect,
`evalInstr_lookupName` is the consequence for one name, and
`denoteRun_lookupName`/`denoteCode_lookupName` lift it over an instruction list.
The `evalInstr_*` group is one constructor each, at a value the caller
establishes; `evalOperands_cons` and `vecLanes_self` are the two operand-list
facts those statements feed on.
-/
import LeanLLVM.Semantics

namespace LeanLLVM.Refinement.BlockSemantics

open LeanLLVM

/-! ### The instruction steps -/

theorem evalInstr_load {calls : Calls} {s : State} {d : String} {ty : Ty} {p : Operand}
    {a : Nat} {v : Value} (hp : evalOperand s p = some (.ptr a))
    (hv : loadValue s.mem ty a = some v) :
    evalInstr calls s (.load d ty p) = some (s.bind d v) := by
  simp [evalInstr, hp, hv]

theorem evalInstr_binop {calls : Calls} {s : State} {d : String} {op : BinOp} {w : Nat}
    {a b : Operand} {x y : BitVec w} {r : Nat}
    (ha : evalOperand s a = some (.int w x)) (hb : evalOperand s b = some (.int w y))
    (hr : evalBinopNat op w x.toNat y.toNat = some r) :
    evalInstr calls s (.binop d op w a b) = some (s.bind d (.int w (BitVec.ofNat w r))) := by
  simp [evalInstr, Value.intToNat, ha, hb, hr]

/-- The lane-wise binary operation, at the two lane lists its operands yield.  The
two lengths are hypotheses because `vecLanes` returns `none` for a list whose length
is not the lane count, and the arms the body feeds a splat are only known to have
that length through their own construction. -/
theorem evalInstr_binopVec {calls : Calls} {s : State} {d : String} {op : BinOp}
    {n w : Nat} {a b : Operand} {l1 l2 ls : List (BitVec w)}
    (h1 : l1.length = n) (h2 : l2.length = n)
    (ha : evalOperand s a = some (.vec n w l1))
    (hb : evalOperand s b = some (.vec n w l2))
    (hm : (l1.zip l2).mapM (fun (x, y) => evalBinop op x y) = some ls) :
    evalInstr calls s (.binopVec d op n w a b) = some (s.bind d (.vec n w ls)) := by
  have ha' : (@Value.vecLanes n w) (.vec n w l1) = some l1 := by
    simp [Value.vecLanes, h1]
  have hb' : (@Value.vecLanes n w) (.vec n w l2) = some l2 := by
    simp [Value.vecLanes, h2]
  simp [evalInstr, ha, hb, ha', hb', hm]

theorem evalInstr_icmp {calls : Calls} {s : State} {d : String} {pred : IPred} {w : Nat}
    {a b : Operand} {x y : BitVec w}
    (ha : evalOperand s a = some (.int w x)) (hb : evalOperand s b = some (.int w y)) :
    evalInstr calls s (.icmp d pred w a b) =
      some (s.bind d (.int 1 (evalICmp pred x y))) := by
  simp [evalInstr, Value.intToNat, ha, hb, evalICmpNat, BitVec.ofNat_toNat]

theorem evalInstr_select_true {calls : Calls} {s : State} {d : String} {ty : Ty}
    {c a b : Operand} {va vb : Value}
    (hc : evalOperand s c = some (.int 1 (1 : BitVec 1)))
    (ha : evalOperand s a = some va) (hb : evalOperand s b = some vb) :
    evalInstr calls s (.select d ty c a b) = some (s.bind d va) := by
  simp [evalInstr, hc, ha, hb]

theorem evalInstr_select_false {calls : Calls} {s : State} {d : String} {ty : Ty}
    {c a b : Operand} {va vb : Value}
    (hc : evalOperand s c = some (.int 1 (0 : BitVec 1)))
    (ha : evalOperand s a = some va) (hb : evalOperand s b = some vb) :
    evalInstr calls s (.select d ty c a b) = some (s.bind d vb) := by
  simp [evalInstr, hc, ha, hb]

theorem evalInstr_zext {calls : Calls} {s : State} {d : String} {wIn wOut : Nat}
    {v : Operand} {x : BitVec wIn} (hv : evalOperand s v = some (.int wIn x)) :
    evalInstr calls s (.zext d wIn wOut v) =
      some (s.bind d (.int wOut (BitVec.ofNat wOut x.toNat))) := by
  simp [evalInstr, hv]

theorem evalInstr_icmpVec {calls : Calls} {s : State} {d : String} {pred : IPred}
    {n w : Nat} {a b : Operand} {va vb : Value} {l1 l2 : List (BitVec w)}
    (ha : evalOperand s a = some va) (hb : evalOperand s b = some vb)
    (h1 : va.vecLanes n w = some l1) (h2 : vb.vecLanes n w = some l2) :
    evalInstr calls s (.icmpVec d pred n w a b) =
      some (s.bind d (.vec n 1 ((l1.zip l2).map fun (x, y) => evalICmp pred x y))) := by
  simp [evalInstr, ha, hb, h1, h2]

theorem evalInstr_bitcastMask {calls : Calls} {s : State} {d : String} {n : Nat}
    {v : Operand} {l : List (BitVec 1)}
    (hv : evalOperand s v = some (.vec n 1 l)) (hlen : l.length = n) :
    evalInstr calls s (.bitcastMask d n v) =
      some (s.bind d (.int n (BitVec.ofNat n (lanesToNat l)))) := by
  simp [evalInstr, hv, hlen]

theorem evalInstr_vecBitcast {calls : Calls} {s : State} {d : String} {n w m jw : Nat}
    {v : Operand} {vv : Value} {lanes : List (BitVec w)}
    (hv : evalOperand s v = some vv) (hl : vv.vecLanes n w = some lanes)
    (hwidth : n * w = m * jw) :
    evalInstr calls s (.vecBitcast d n w m jw v) =
      some (s.bind d (.vec m jw (bitcastVecLanes jw m lanes))) := by
  simp [evalInstr, hv, hl, hwidth]

theorem evalInstr_store {calls : Calls} {s s' : State} {ty : Ty} {v p : Operand}
    {vv : Value} {a : Nat} (hv : evalOperand s v = some vv)
    (hp : evalOperand s p = some (.ptr a)) (hs : storeValue s ty vv a = some s') :
    evalInstr calls s (.store ty v p) = some s' := by
  simp [evalInstr, hv, hp, hs]

theorem evalInstr_call {calls : Calls} {s : State} {d : String} {ty : Ty} {callee : String}
    {args : List (Ty × Operand)} {vs : List Value} {r : CallOutcome}
    (ha : evalOperands s args = some vs) (hc : calls callee vs s.mem s.next = some r) :
    evalInstr calls s (.call d ty callee args) =
      some { s with env := (d, r.ret) :: s.env, mem := r.mem, next := r.next } := by
  simp [evalInstr, ha, hc]

/-- An argument list read one operand at a time: the head's value consed onto the
tail's.  The types are carried but not checked, as `evalOperands` itself does. -/
theorem evalOperands_cons {s : State} {t : Ty} {op : Operand} {rest : List (Ty × Operand)}
    {v : Value} {vs : List Value} (h : evalOperand s op = some v)
    (hr : evalOperands s rest = some vs) :
    evalOperands s ((t, op) :: rest) = some (v :: vs) := by
  simp [evalOperands, h, hr]

theorem vecLanes_self {n w : Nat} {l : List (BitVec w)} (hlen : l.length = n) :
    Value.vecLanes n w (.vec n w l) = some l := by
  simp [Value.vecLanes, hlen]

/-! ### The run's unwritten cells -/

theorem storeValue_env (s s' : State) (ty : Ty) (v : Value) (addr : Nat)
    (h : storeValue s ty v addr = some s') : s'.env = s.env := by
  match ty, v with
  | .int w, .int w' x =>
      simp only [storeValue] at h
      split at h
      · cases h; rfl
      · cases h
  | .int _, .ptr _ => simp [storeValue] at h
  | .int _, .vec _ _ _ => simp [storeValue] at h
  | .ptr, .int _ _ => simp [storeValue] at h
  | .ptr, .ptr _ => simp [storeValue] at h; cases h; rfl
  | .ptr, .vec _ _ _ => simp [storeValue] at h
  | .void, _ => cases v <;> simp [storeValue] at h
  | .vec n (.int w), .int _ _ => simp [storeValue] at h
  | .vec n (.int w), .ptr _ => simp [storeValue] at h
  | .vec n (.int w), .vec n' w' lanes =>
      simp only [storeValue] at h
      split at h
      · cases h; rfl
      · cases h
  | .vec n (.vec _ _), _ => cases v <;> simp [storeValue] at h
  | .vec n .ptr, _ => cases v <;> simp [storeValue] at h
  | .vec n .void, _ => cases v <;> simp [storeValue] at h
  | .double, _ =>
      simp only [storeValue] at h
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl
  | .array _ _, _ => simp [storeValue] at h
  | .struct _ _, _ => simp [storeValue] at h

theorem evalInstr_env_pre (calls : Calls) (s s' : State) (i : Instr)
    (h : evalInstr calls s i = some s') :
    (i.dst? = none ∧ s'.env = s.env) ∨
      (∃ d v, i.dst? = some d ∧ s'.env = (d, v) :: s.env) := by
  cases i <;> simp only [evalInstr] at h <;>
    (repeat' (first | (split at h) | (cases h))) <;>
    (first
      | exact Or.inr ⟨_, _, rfl, rfl⟩
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inl ⟨rfl, storeValue_env _ _ _ _ _ h⟩
      | (rw [Option.map_eq_some_iff] at h
         rcases h with ⟨r, _, rfl⟩
         exact Or.inr ⟨_, _, rfl, rfl⟩))

theorem evalInstr_lookupName (calls : Calls) (s s' : State) (i : Instr) (n : String)
    (h : evalInstr calls s i = some s') (hn : i.dst? ≠ some n) :
    lookupName s'.env n = lookupName s.env n := by
  rcases evalInstr_env_pre calls s s' i h with ⟨_, he⟩ | ⟨d, v, hd, he⟩
  · rw [he]
  · rw [he]
    exact lookupName_cons_ne v s.env (fun hdn => hn (hdn ▸ hd))

theorem denoteRun_lookupName (calls : Calls) :
    ∀ (instrs : List Instr) (n : String),
      (∀ i ∈ instrs, i.dst? ≠ some n) →
      ∀ (pend : List (String × Value)) (s s' : State),
        (∀ b ∈ pend, b.1 ≠ n) → denoteRun calls pend instrs s = some s' →
        lookupName s'.env n = lookupName s.env n
  | [], n, _, pend, s, s', hp, h => by
      simp only [denoteRun, Option.some.injEq] at h
      subst h
      exact lookupName_bindAll_of_ne s pend hp
  | i :: is, n, hn, pend, s, s', hp, h => by
      by_cases hphi : i.isPhi = true
      · obtain ⟨d, ty, inc, rfl⟩ : ∃ d ty inc, i = .phi d ty inc := by
          cases i with
          | phi d ty inc => exact ⟨d, ty, inc, rfl⟩
          | _ => simp_all [Instr.isPhi]
        have hd : d ≠ n := by
          intro hdn
          exact hn (.phi d ty inc) (List.mem_cons_self ..)
            (by show some d = some n; rw [hdn])
        simp only [denoteRun] at h
        cases hsel : phiSelect s inc with
        | none => simp only [hsel] at h; cases h
        | some v =>
            simp only [hsel] at h
            have hp' : ∀ b ∈ pend ++ [(d, v)], b.1 ≠ n := by
              intro b hb
              rcases List.mem_append.mp hb with hb | hb
              · exact hp b hb
              · simp only [List.mem_singleton] at hb
                rw [hb]
                exact hd
            exact denoteRun_lookupName calls is n
              (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (pend ++ [(d, v)]) s s'
              hp' h
      · have hi : i.isPhi = false := by
          cases i <;> simp_all [Instr.isPhi]
        rw [denoteRun_cons_of hi] at h
        cases he : evalInstr calls (s.bindAll pend) i with
        | none => simp only [he] at h; cases h
        | some s1 =>
            simp only [he] at h
            rw [denoteRun_lookupName calls is n
              (fun j hj => hn j (List.mem_cons_of_mem _ hj)) [] s1 s'
              (by simp) h]
            rw [evalInstr_lookupName calls (s.bindAll pend) s1 i n he
              (hn i (List.mem_cons_self ..))]
            exact lookupName_bindAll_of_ne s pend hp

theorem denoteCode_lookupName (calls : Calls) (instrs : List Instr) (n : String)
    (hn : ∀ i ∈ instrs, i.dst? ≠ some n) :
    ∀ (s s' : State), denoteCode calls instrs s = some s' →
      lookupName s'.env n = lookupName s.env n :=
  fun s s' h => denoteRun_lookupName calls instrs n hn [] s s' (by simp) h

end LeanLLVM.Refinement.BlockSemantics
