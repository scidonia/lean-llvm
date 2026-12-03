/-
Certified constant propagation.

The pass works block by block.  Walking the instructions in order, it records
the literal value of every instruction whose operands are already literal, and
replaces later uses of that register by the literal.  The substitution is
proved semantics-preserving by an environment invariant: wherever a name is
substituted, the environment binds it to exactly that literal.

The pass does not delete the folded instructions; that is dead-code
elimination, which needs a refinement argument for undefined behaviour and is
the next milestone.  What it does is make constants visible to the branch
folder.
-/
import LeanLLVM.Transform.Basic

namespace LeanLLVM

/-- A substitution from register names to literal constants. -/
abbrev Subst := String → Option Const

def Subst.empty : Subst := fun _ => none

/-- Extend a substitution at one name.  `none` *removes* the name, which is
what keeps the invariant below true when an instruction rebinds a name that the
substitution already mentioned. -/
def Subst.update (σ : Subst) (n : String) (c : Option Const) : Subst :=
  fun x => if x = n then c else σ x

@[simp] theorem Subst.update_self (σ : Subst) (n : String) (c : Option Const) :
    Subst.update σ n c n = c := by
  simp [Subst.update]

theorem Subst.update_ne {σ : Subst} {n x : String} (c : Option Const) (h : x ≠ n) :
    Subst.update σ n c x = σ x := by
  simp [Subst.update, h]

/-- Read an operand as a usable literal, when it is one.  `undef` and `poison`
are undefined behaviour here, so they are never folded and never substituted.  A
splat is `none` as well: this is the *scalar* fold's read, and a splat is a vector
literal, so it is not a scalar constant — the same answer `undef` and `poison`
get, and no fold can reach one (`foldInstr` has no vector case, and the parser
refuses a splat at a scalar operand type).  A lane list is refused for the same
reason: it is a vector literal, not a scalar. -/
def constOperand (σ : Subst) : Operand → Option Const
  | .reg n =>
      match σ n with
      | some c =>
          match c with
          | .undef => none
          | .poison => none
          | .splat _ _ _ => none
          | .vector _ _ => none
          | .vectorPoison _ _ => none
          | _ => some c
      | none => none
  | .global _ => none
  | .imm c =>
      match c with
      | .undef => none
      | .poison => none
      | .splat _ _ _ => none
      | .vector _ _ => none
      | .vectorPoison _ _ => none
      | _ => some c

/-- Substitute an operand.  A register the substitution mentions becomes the
literal it was folded to — except the poison literal, which is not a value a
read can yield: replacing a register by `poison` would turn a selection that
fails today into one that binds the marker, so the register is left alone and
the pass stays conservative. -/
def substOperand (σ : Subst) : Operand → Operand
  | .reg n =>
      match σ n with
      | some .poison => .reg n
      | some c => .imm c
      | none => .reg n
  | .global n => .global n
  | .imm c => .imm c

def substInstr (σ : Subst) : Instr → Instr
  | .binop d op w a b => .binop d op w (substOperand σ a) (substOperand σ b)
  | .icmp d pred w a b => .icmp d pred w (substOperand σ a) (substOperand σ b)
  | .icmpPtr d pred a b => .icmpPtr d pred (substOperand σ a) (substOperand σ b)
  | .select d ty c a b => .select d ty (substOperand σ c) (substOperand σ a) (substOperand σ b)
  | .trunc d wIn wOut v => .trunc d wIn wOut (substOperand σ v)
  | .zext d wIn wOut v => .zext d wIn wOut (substOperand σ v)
  | .sext d wIn wOut v => .sext d wIn wOut (substOperand σ v)
  | .ptrtoint d v => .ptrtoint d (substOperand σ v)
  | .inttoptr d v => .inttoptr d (substOperand σ v)
  | .uitofp d wIn v => .uitofp d wIn (substOperand σ v)
  | .fmul d a b => .fmul d (substOperand σ a) (substOperand σ b)
  | .fdiv d a b => .fdiv d (substOperand σ a) (substOperand σ b)
  | .fneg d v => .fneg d (substOperand σ v)
  | .fcmp d pred a b => .fcmp d pred (substOperand σ a) (substOperand σ b)
  | .bitcastToInt d v => .bitcastToInt d (substOperand σ v)
  | .bitcastToDouble d v => .bitcastToDouble d (substOperand σ v)
  | .alloca d ty align => .alloca d ty align
  | .load d ty p => .load d ty (substOperand σ p)
  | .store ty v p => .store ty (substOperand σ v) (substOperand σ p)
  | .gep d elemTy base off => .gep d elemTy (substOperand σ base) (substOperand σ off)
  | .icmpVec d pred n w a b => .icmpVec d pred n w (substOperand σ a) (substOperand σ b)
  | .binopVec d op n w a b => .binopVec d op n w (substOperand σ a) (substOperand σ b)
  | .bitcastMask d n v => .bitcastMask d n (substOperand σ v)
  | .extractelement d n w v idx =>
      .extractelement d n w (substOperand σ v) (substOperand σ idx)
  | .insertelement d n w v elt idx =>
      .insertelement d n w (substOperand σ v) (substOperand σ elt) (substOperand σ idx)
  | .shuffleVec d n w a b mask =>
      .shuffleVec d n w (substOperand σ a) (substOperand σ b) mask
  | .vecBitcast d n w m jw v => .vecBitcast d n w m jw (substOperand σ v)
  | .call d retTy callee args =>
      .call d retTy callee (args.map fun (ty, op) => (ty, substOperand σ op))
  | .callVoid callee args =>
      .callVoid callee (args.map fun (ty, op) => (ty, substOperand σ op))
  | .phi d ty inc =>
      -- Substituting inside an incoming list rewrites the value the selector
      -- returns and leaves selection alone: the labels are not operands.
      .phi d ty (inc.map fun kv => (kv.1, substOperand σ kv.2))

def substTerm (σ : Subst) : Term → Term
  | .ret ty v => .ret ty (v.map (substOperand σ))
  | .br d => .br d
  | .condbr c t f => .condbr (substOperand σ c) t f
  | .switch ty v d cs => .switch ty (substOperand σ v) d cs
  | .unreachable => .unreachable

/-- Fold a binary operation whose operands are already literals of the
instruction's width. -/
def foldBinop (op : BinOp) (w : Nat) : Const → Const → Option Const
  | .int w1 x, .int w2 y =>
      if w1 = w then
        if w2 = w then
          (evalBinopNat op w x.toNat y.toNat).map fun r => .int w (BitVec.ofNat w r)
        else none
      else none
  | _, _ => none

/-- Fold an integer comparison whose operands are literals of the instruction's
width. -/
def foldICmp (pred : IPred) (w : Nat) : Const → Const → Option Const
  | .int w1 x, .int w2 y =>
      if w1 = w then
        if w2 = w then some (.int 1 (evalICmpNat pred w x.toNat y.toNat)) else none
      else none
  | _, _ => none

/-- The literal result of an instruction, when it can be computed without
reading memory. -/
def foldInstr (σ : Subst) : Instr → Option Const
  | .binop _ op w a b =>
      match constOperand σ a, constOperand σ b with
      | some ca, some cb => foldBinop op w ca cb
      | _, _ => none
  | .icmp _ pred w a b =>
      match constOperand σ a, constOperand σ b with
      | some ca, some cb => foldICmp pred w ca cb
      | _, _ => none
  | .select _ _ c a b =>
      match constOperand σ c with
      | some (.int 1 bit) =>
          -- Both arms must be literals: folding an arm that is not a literal
          -- would drop a use of a register, and an unbound register is
          -- undefined behaviour in the source.
          match constOperand σ a, constOperand σ b with
          | some ca, some cb =>
              if bit = (1 : BitVec 1) then some ca
              else if bit = (0 : BitVec 1) then some cb
              else none
          | _, _ => none
      | _ => none
  | .trunc _ wIn wOut v =>
      match constOperand σ v with
      | some (.int w x) =>
          if w = wIn then some (.int wOut (BitVec.ofNat wOut (x.toNat % 2 ^ wOut))) else none
      | _ => none
  | .zext _ wIn wOut v =>
      match constOperand σ v with
      | some (.int w x) =>
          if w = wIn then some (.int wOut (BitVec.ofNat wOut x.toNat)) else none
      | _ => none
  | .sext _ wIn wOut v =>
      match constOperand σ v with
      | some (.int w x) =>
          if w = wIn then
            some (.int wOut (BitVec.ofNat wOut
              (BitVec.signExtend wOut (BitVec.ofNat wIn x.toNat)).toNat))
          else none
      | _ => none
  | _ => none

/-- The substitution after processing one instruction. -/
def foldStep (σ : Subst) (i : Instr) : Subst :=
  match i.dst? with
  | some d => Subst.update σ d (foldInstr σ i)
  | none => σ

/-- Substitute and fold an instruction list, returning the rewritten list and
the substitution that holds after it. -/
def foldInstrs : Subst → List Instr → List Instr × Subst
  | σ, [] => ([], σ)
  | σ, i :: is =>
      let r := foldInstrs (foldStep σ i) is
      (substInstr σ i :: r.1, r.2)

@[simp] theorem foldInstrs_nil (σ : Subst) : foldInstrs σ [] = ([], σ) := rfl

theorem foldInstrs_cons (σ : Subst) (i : Instr) (is : List Instr) :
    foldInstrs σ (i :: is) =
      (let r := foldInstrs (foldStep σ i) is
       (substInstr σ i :: r.1, r.2)) := rfl

theorem foldInstrs_cons_fst (σ : Subst) (i : Instr) (is : List Instr) :
    (foldInstrs σ (i :: is)).1 = substInstr σ i :: (foldInstrs (foldStep σ i) is).1 :=
  rfl

theorem foldInstrs_cons_snd (σ : Subst) (i : Instr) (is : List Instr) :
    (foldInstrs σ (i :: is)).2 = (foldInstrs (foldStep σ i) is).2 := rfl

/-- The instructions of a block after folding. -/
def foldBlockInstrs (b : Block) : List Instr :=
  (foldInstrs Subst.empty b.instrs).1

/-- The substitution that holds at the end of the block. -/
def foldBlockSubst (b : Block) : Subst :=
  (foldInstrs Subst.empty b.instrs).2

/-- The block after folding: rewritten instructions and a rewritten
terminator. -/
def foldBlock (b : Block) : Block :=
  { b with instrs := foldBlockInstrs b, term := substTerm (foldBlockSubst b) b.term }

/-- The pass: fold constants in every block of every function. -/
def foldConstants (f : Function) : Function :=
  { f with blocks := f.blocks.map foldBlock }

/-! ### Proofs -/

/-- Environment invariant: every register the substitution mentions is bound
to the literal value the substitution gives it. -/
def EnvEmbeds (env : Env) (σ : Subst) : Prop :=
  ∀ x c, σ x = some c → lookupName env x = Const.toValue c

/-- A cell bound to the literal a constant denotes reads as that literal. -/
theorem evalOperand_reg_eq_imm {s : State} {n : String} {c : Const}
    (h : lookupName s.env n = Const.toValue c) :
    evalOperand s (.reg n) = evalOperand s (.imm c) := by
  simp only [evalOperand, h]
  cases c <;> first | rfl | simp [Const.toValue]

theorem evalOperand_subst {σ : Subst} {s : State} (h : EnvEmbeds s.env σ) (o : Operand) :
    evalOperand s (substOperand σ o) = evalOperand s o := by
  cases o with
  | reg n =>
      simp only [substOperand]
      cases hσ : σ n with
      | none => rfl
      | some c =>
          cases c <;> first
            | rfl
            | exact (evalOperand_reg_eq_imm (h n _ hσ)).symm
  | global n => rfl
  | imm c => rfl

theorem evalOperands_subst {σ : Subst} {s : State} (h : EnvEmbeds s.env σ) :
    ∀ args : List (Ty × Operand),
      evalOperands s (args.map fun (ty, op) => (ty, substOperand σ op)) =
        evalOperands s args
  | [] => rfl
  | (ty, op) :: rest => by
      simp only [List.map_cons, evalOperands, evalOperand_subst h, evalOperands_subst h rest]

/-- Substituting inside a `phi`'s incoming list does not change the value it
selects: the selector reads the same entry, and that entry's operand evaluates
to the same value once the substitution's invariant holds. -/
theorem phiSelect_subst {σ : Subst} {s : State} (h : EnvEmbeds s.env σ)
    (inc : List (String × Operand)) :
    phiSelect s (inc.map fun kv => (kv.1, substOperand σ kv.2)) = phiSelect s inc := by
  simp only [phiSelect]
  cases hpre : s.pre with
  | none => rfl
  | some p =>
      simp only []
      rw [phiIncoming_map]
      cases hinc : phiIncoming p inc with
      | none => rfl
      | some op =>
          -- The picked operand is the substituted one on the left and the
          -- original on the right.  A `poison` literal is selected identically
          -- on both sides, and a register is never rewritten to one
          -- (`substOperand` leaves it alone), so the selection agrees.
          simp only [Option.map_some]
          cases op with
          | imm c => rfl
          | global n => rfl
          | reg n =>
              simp only [substOperand]
              cases hσ : σ n with
              | none => rfl
              | some c =>
                  cases c <;> first
                    | rfl
                    | exact (evalOperand_reg_eq_imm (h n _ hσ)).symm

/-- Substituting inside a `phi`'s incoming list does not change the state the
instruction reaches. -/
theorem evalInstr_phi_subst {σ : Subst} {s : State} (calls : Calls)
    (h : EnvEmbeds s.env σ) (d : String) (ty : Ty)
    (inc : List (String × Operand)) :
    evalInstr calls s (.phi d ty (inc.map fun kv => (kv.1, substOperand σ kv.2))) =
      evalInstr calls s (.phi d ty inc) := by
  simp only [evalInstr, phiSelect_subst h]

theorem evalInstr_subst {σ : Subst} {s : State} (calls : Calls)
    (h : EnvEmbeds s.env σ) (i : Instr) :
    evalInstr calls s (substInstr σ i) = evalInstr calls s i := by
  cases i <;>
    first
      | exact evalInstr_phi_subst calls h _ _ _
      | simp [substInstr, evalInstr, evalOperand_subst h, evalOperands_subst h]

/-- A constant operand evaluates to its literal. -/
theorem evalOperand_const {σ : Subst} {s : State} {o : Operand} {c : Const}
    (h : EnvEmbeds s.env σ) (hc : constOperand σ o = some c) :
    evalOperand s o = Const.toValue c := by
  cases o with
  | reg n =>
      simp only [constOperand] at hc
      cases hσ : σ n with
      | none => simp [hσ] at hc
      | some c' =>
          simp only [hσ] at hc
          cases c' with
          | int w v => simp at hc; cases hc; exact evalOperand_reg_eq_imm (h n (.int w v) hσ)
          | null => simp at hc; cases hc; exact evalOperand_reg_eq_imm (h n .null hσ)
          | float b => simp at hc; cases hc; exact evalOperand_reg_eq_imm (h n (.float b) hσ)
          | undef => simp at hc
          | poison => simp at hc
          | splat _ _ _ => simp at hc
          | vector _ _ => simp at hc
          | vectorPoison _ _ => simp at hc
  | global n => simp only [constOperand] at hc; cases hc
  | imm k =>
      simp only [constOperand] at hc
      cases k with
      | int w v => simp at hc; cases hc; rfl
      | null => simp at hc; cases hc; rfl
      | float b => simp at hc; cases hc; rfl
      | undef => simp at hc
      | poison => simp at hc
      | splat _ _ _ => simp at hc
      | vector _ _ => simp at hc
      | vectorPoison _ _ => simp at hc

/-- A store does not touch the register environment. -/
theorem storeValue_env {s s' : State} {ty : Ty} {v : Value} {addr : Nat}
    (h : storeValue s ty v addr = some s') : s'.env = s.env := by
  unfold storeValue at h
  repeat' split at h
  all_goals try cases h
  all_goals rfl

/-- Every literal `constOperand` returns has a value. -/
theorem constOperand_toValue {σ : Subst} {o : Operand} {c : Const}
    (h : constOperand σ o = some c) : ∃ v, Const.toValue c = some v := by
  cases o with
  | reg n =>
      simp only [constOperand] at h
      cases hσ : σ n with
      | none => simp [hσ] at h
      | some c' =>
          simp only [hσ] at h
          cases c' with
          | int w v => simp at h; cases h; exact ⟨_, rfl⟩
          | null => simp at h; cases h; exact ⟨_, rfl⟩
          | float b => simp at h; cases h; exact ⟨_, rfl⟩
          | undef => simp at h
          | poison => simp at h
          | splat _ _ _ => simp at h
          | vector _ _ => simp at h
          | vectorPoison _ _ => simp at h
  | global n => simp only [constOperand] at h; cases h
  | imm k =>
      simp only [constOperand] at h
      cases k with
      | int w v => simp at h; cases h; exact ⟨_, rfl⟩
      | null => simp at h; cases h; exact ⟨_, rfl⟩
      | float b => simp at h; cases h; exact ⟨_, rfl⟩
      | undef => simp at h
      | poison => simp at h
      | splat _ _ _ => simp at h
      | vector _ _ => simp at h
      | vectorPoison _ _ => simp at h

/-- A `phi` binds exactly its destination. -/
theorem evalInstr_phi_env {calls : Calls} {s s' : State} {d : String} {ty : Ty}
    {inc : List (String × Operand)}
    (h : evalInstr calls s (.phi d ty inc) = some s') :
    ∃ v, s'.env = (d, v) :: s.env := by
  simp only [evalInstr] at h
  cases hs : phiSelect s inc with
  | none => simp only [hs] at h; cases h
  | some v =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨v, rfl⟩

/-- A pointer comparison binds exactly its destination. -/
theorem evalInstr_icmpPtr_env {calls : Calls} {s s' : State} {d : String}
    {pr : IPred} {a b : Operand}
    (h : evalInstr calls s (.icmpPtr d pr a b) = some s') :
    ∃ v, s'.env = (d, v) :: s.env := by
  simp only [evalInstr] at h
  split at h
  · simp only [Option.map] at h
    split at h
    all_goals (cases h <;> exact ⟨.int 1 _, rfl⟩)
  · cases h

/-- Executing an instruction with a destination binds exactly that
destination. -/
theorem evalInstr_env (calls : Calls) {i : Instr} {s s' : State}
    (h : evalInstr calls s i = some s') :
    match i.dst? with
    | some d => ∃ v, s'.env = (d, v) :: s.env
    | none => s'.env = s.env := by
  cases i <;>
    first
      | exact evalInstr_phi_env h
      | exact evalInstr_icmpPtr_env h
      | (simp only [Instr.dst?, evalInstr] at h ⊢ <;>
         (repeat' split at h) <;>
         (try simp_all) <;>
         (try (subst h; exact ⟨_, rfl⟩)) <;>
         (try (subst h; rfl)) <;>
         (try exact storeValue_env h))

/-- Executing a foldable instruction binds its destination to the folded
literal. -/
theorem evalInstr_fold {σ : Subst} {s : State} {i : Instr} {c : Const}
    (calls : Calls) (h : EnvEmbeds s.env σ) (hf : foldInstr σ i = some c) :
    ∃ v, Const.toValue c = some v ∧
      ∃ d, i.dst? = some d ∧ evalInstr calls s i = some (s.bind d v) := by
  cases i with
  | binop d op w a b =>
      simp only [foldInstr] at hf
      cases hca : constOperand σ a with
      | none => simp [hca] at hf
      | some ca =>
        cases hcb : constOperand σ b with
        | none => simp [hca, hcb] at hf
        | some cb =>
          simp only [hca, hcb] at hf
          cases ca with
          | float _ => simp [foldBinop] at hf
          | int w1 x =>
            cases cb with
            | float _ => simp [foldBinop] at hf
            | int w2 y =>
              simp only [foldBinop] at hf
              by_cases h1 : w1 = w
              · by_cases h2 : w2 = w
                · simp only [h1, h2, ite_true] at hf
                  cases hr : evalBinopNat op w x.toNat y.toNat with
                  | none => simp [hr] at hf
                  | some r =>
                      simp [hr] at hf
                      subst hf
                      cases h1
                      cases h2
                      refine ⟨.int w (BitVec.ofNat w r), rfl, d, rfl, ?_⟩
                      simp [evalInstr, evalOperand_const h hca, evalOperand_const h hcb,
                            Value.intToNat, Const.toValue, hr]
                · simp only [h1, h2, ite_true, ite_false] at hf
                  cases hf
              · simp only [h1, ite_false] at hf
                cases hf
            | null => simp [foldBinop] at hf
            | undef => simp [foldBinop] at hf
            | poison => simp [foldBinop] at hf
            | splat _ _ _ => simp [foldBinop] at hf
            | vector _ _ => simp [foldBinop] at hf
            | vectorPoison _ _ => simp [foldBinop] at hf
          | null => simp [foldBinop] at hf
          | undef => simp [foldBinop] at hf
          | poison => simp [foldBinop] at hf
          | splat _ _ _ => simp [foldBinop] at hf
          | vector _ _ => simp [foldBinop] at hf
          | vectorPoison _ _ => simp [foldBinop] at hf
  | icmp d pred w a b =>
      simp only [foldInstr] at hf
      cases hca : constOperand σ a with
      | none => simp [hca] at hf
      | some ca =>
        cases hcb : constOperand σ b with
        | none => simp [hca, hcb] at hf
        | some cb =>
          simp only [hca, hcb] at hf
          cases ca with
          | float _ => simp [foldICmp] at hf
          | int w1 x =>
            cases cb with
            | float _ => simp [foldICmp] at hf
            | int w2 y =>
              simp only [foldICmp] at hf
              by_cases h1 : w1 = w
              · by_cases h2 : w2 = w
                · simp only [h1, h2, ite_true] at hf
                  cases hf
                  cases h1
                  cases h2
                  refine ⟨.int 1 (evalICmpNat pred w x.toNat y.toNat), rfl, d, rfl, ?_⟩
                  simp [evalInstr, evalOperand_const h hca, evalOperand_const h hcb,
                        Value.intToNat, Const.toValue]
                · simp only [h1, h2, ite_true, ite_false] at hf
                  cases hf
              · simp only [h1, ite_false] at hf
                cases hf
            | null => simp [foldICmp] at hf
            | undef => simp [foldICmp] at hf
            | poison => simp [foldICmp] at hf
            | splat _ _ _ => simp [foldICmp] at hf
            | vector _ _ => simp [foldICmp] at hf
            | vectorPoison _ _ => simp [foldICmp] at hf
          | null => simp [foldICmp] at hf
          | undef => simp [foldICmp] at hf
          | poison => simp [foldICmp] at hf
          | splat _ _ _ => simp [foldICmp] at hf
          | vector _ _ => simp [foldICmp] at hf
          | vectorPoison _ _ => simp [foldICmp] at hf
  | ptrtoint d v => simp [foldInstr] at hf
  | inttoptr d v => simp [foldInstr] at hf
  | uitofp d wIn v => simp [foldInstr] at hf
  | fmul d a b => simp [foldInstr] at hf
  | fdiv d a b => simp [foldInstr] at hf
  | fneg d v => simp [foldInstr] at hf
  | fcmp d pred a b => simp [foldInstr] at hf
  | bitcastToInt d v => simp [foldInstr] at hf
  | bitcastToDouble d v => simp [foldInstr] at hf
  | icmpPtr d pred a b =>
      -- No fold is defined for a pointer comparison, so `foldInstr` is `none`
      -- and there is nothing to be unsound about.
      simp [foldInstr] at hf
  | select d ty cond a b =>
      simp only [foldInstr] at hf
      cases hcc : constOperand σ cond with
      | none => simp [hcc] at hf
      | some cc =>
        cases cc with
        | float _ => simp [hcc] at hf
        | int w1 bit =>
          by_cases hw : w1 = 1
          · cases hw
            simp only [hcc] at hf
            cases hca : constOperand σ a with
            | none => simp [hca] at hf
            | some ca =>
              cases hcb : constOperand σ b with
              | none => simp [hca, hcb] at hf
              | some cb =>
                simp only [hca, hcb] at hf
                by_cases hb : bit = (1 : BitVec 1)
                · simp only [hb, ite_true] at hf
                  cases hf
                  obtain ⟨v, hv⟩ := constOperand_toValue hca
                  obtain ⟨vb, hvb⟩ := constOperand_toValue hcb
                  have eb : evalOperand s b = some vb := by
                    rw [evalOperand_const h hcb, hvb]
                  have ea : evalOperand s a = some v := by
                    rw [evalOperand_const h hca, hv]
                  refine ⟨v, hv, d, rfl, ?_⟩
                  simp [evalInstr, evalOperand_const h hcc, ea, eb, hb, Const.toValue]
                · by_cases hb0 : bit = (0 : BitVec 1)
                  · simp only [hb0, ite_true] at hf
                    cases hf
                    obtain ⟨v, hv⟩ := constOperand_toValue hcb
                    obtain ⟨va, hva⟩ := constOperand_toValue hca
                    have ea : evalOperand s a = some va := by
                      rw [evalOperand_const h hca, hva]
                    have eb : evalOperand s b = some v := by
                      rw [evalOperand_const h hcb, hv]
                    refine ⟨v, hv, d, rfl, ?_⟩
                    simp [evalInstr, evalOperand_const h hcc, ea, eb, hb0, Const.toValue]
                  · simp only [hb, hb0, ite_false] at hf
                    cases hf
          · simp [hcc, hw] at hf
        | null => simp [hcc] at hf
        | undef => simp [hcc] at hf
        | poison => simp [hcc] at hf
        | splat _ _ _ => simp [hcc] at hf
        | vector _ _ => simp [hcc] at hf
        | vectorPoison _ _ => simp [hcc] at hf
  | trunc d wIn wOut v =>
      simp only [foldInstr] at hf
      cases hcv : constOperand σ v with
      | none => simp [hcv] at hf
      | some cv =>
        simp only [hcv] at hf
        cases cv with
        | float _ => simp at hf
        | int w x =>
          by_cases hw : w = wIn
          · simp only [hw, ite_true] at hf
            cases hf
            cases hw
            refine ⟨.int wOut (BitVec.ofNat wOut (x.toNat % 2 ^ wOut)), rfl, d, rfl, ?_⟩
            simp [evalInstr, evalOperand_const h hcv, Const.toValue]
          · simp only [hw, ite_false] at hf
            cases hf
        | null => simp at hf
        | undef => simp at hf
        | poison => simp at hf
        | splat _ _ _ => simp at hf
        | vector _ _ => simp at hf
        | vectorPoison _ _ => simp at hf
  | zext d wIn wOut v =>
      simp only [foldInstr] at hf
      cases hcv : constOperand σ v with
      | none => simp [hcv] at hf
      | some cv =>
        simp only [hcv] at hf
        cases cv with
        | float _ => simp at hf
        | int w x =>
          by_cases hw : w = wIn
          · simp only [hw, ite_true] at hf
            cases hf
            cases hw
            refine ⟨.int wOut (BitVec.ofNat wOut x.toNat), rfl, d, rfl, ?_⟩
            simp [evalInstr, evalOperand_const h hcv, Const.toValue]
          · simp only [hw, ite_false] at hf
            cases hf
        | null => simp at hf
        | undef => simp at hf
        | poison => simp at hf
        | splat _ _ _ => simp at hf
        | vector _ _ => simp at hf
        | vectorPoison _ _ => simp at hf
  | sext d wIn wOut v =>
      simp only [foldInstr] at hf
      cases hcv : constOperand σ v with
      | none => simp [hcv] at hf
      | some cv =>
        simp only [hcv] at hf
        cases cv with
        | float _ => simp at hf
        | int w x =>
          by_cases hw : w = wIn
          · simp only [hw, ite_true] at hf
            cases hf
            cases hw
            refine ⟨.int wOut (BitVec.ofNat wOut
              (BitVec.signExtend wOut (BitVec.ofNat wIn x.toNat)).toNat), rfl, d, rfl, ?_⟩
            simp [evalInstr, evalOperand_const h hcv, Const.toValue]
          · simp only [hw, ite_false] at hf
            cases hf
        | null => simp at hf
        | undef => simp at hf
        | poison => simp at hf
        | splat _ _ _ => simp at hf
        | vector _ _ => simp at hf
        | vectorPoison _ _ => simp at hf
  | alloca d ty align => simp [foldInstr] at hf
  | load d ty p => simp [foldInstr] at hf
  | store ty v p => simp [foldInstr] at hf
  | gep d elemTy base off => simp [foldInstr] at hf
  | icmpVec d pred n w a b => simp [foldInstr] at hf
  | binopVec d op n w a b => simp [foldInstr] at hf
  | bitcastMask d n v => simp [foldInstr] at hf
  | extractelement d n w v idx =>
      -- No fold is defined for a lane read, so `foldInstr` is `none` and there
      -- is nothing to be unsound about.
      simp [foldInstr] at hf
  | insertelement d n w v elt idx =>
      -- No fold is defined for a lane write either.
      simp [foldInstr] at hf
  | shuffleVec d n w a b mask => simp [foldInstr] at hf
  | vecBitcast d n w m jw v => simp [foldInstr] at hf
  | phi d ty inc => simp [foldInstr] at hf
  | call d retTy callee args => simp [foldInstr] at hf
  | callVoid callee args => simp [foldInstr] at hf

/-- Terminator substitution preserves execution once the invariant holds. -/
theorem execTerm_subst {σ : Subst} {s : State} (h : EnvEmbeds s.env σ) (t : Term) :
    execTerm s (substTerm σ t) = execTerm s t := by
  cases t with
  | ret ty v =>
      cases v with
      | none => rfl
      | some o =>
          cases ty with
          | void => rfl
          | int w =>
              change execTerm s (.ret (.int w) (some (substOperand σ o))) =
                execTerm s (.ret (.int w) (some o))
              simp only [execTerm]
              rw [evalOperand_subst h]
          | ptr =>
              change execTerm s (.ret .ptr (some (substOperand σ o))) =
                execTerm s (.ret .ptr (some o))
              simp only [execTerm]
              rw [evalOperand_subst h]
          | vec n elem =>
              change execTerm s (.ret (.vec n elem) (some (substOperand σ o))) =
                execTerm s (.ret (.vec n elem) (some o))
              simp only [execTerm]
              rw [evalOperand_subst h]
          | array n elem =>
              change execTerm s (.ret (.array n elem) (some (substOperand σ o))) =
                execTerm s (.ret (.array n elem) (some o))
              simp only [execTerm]
              rw [evalOperand_subst h]
          | struct name bytes =>
              change execTerm s (.ret (.struct name bytes) (some (substOperand σ o))) =
                execTerm s (.ret (.struct name bytes) (some o))
              simp only [execTerm]
              rw [evalOperand_subst h]
          | double =>
              change execTerm s (.ret .double (some (substOperand σ o))) =
                execTerm s (.ret .double (some o))
              simp only [execTerm]
              rw [evalOperand_subst h]
  | br d => rfl
  | condbr c a b =>
      change execTerm s (.condbr (substOperand σ c) a b) = execTerm s (.condbr c a b)
      simp only [execTerm]
      rw [evalOperand_subst h]
  | switch ty v d cs =>
      change execTerm s (.switch ty (substOperand σ v) d cs) =
        execTerm s (.switch ty v d cs)
      simp only [execTerm]
      rw [evalOperand_subst h]
  | unreachable => rfl

/-- The substitution after a step satisfies the invariant. -/
theorem envEmbeds_foldStep {σ : Subst} {s s' : State} {i : Instr}
    (calls : Calls) (h : EnvEmbeds s.env σ) (hs : evalInstr calls s i = some s') :
    EnvEmbeds s'.env (foldStep σ i) := by
  unfold foldStep
  split
  · rename_i d hd
    intro x c hx
    have hx' : Subst.update σ d (foldInstr σ i) x = some c := hx
    by_cases hxd : x = d
    · subst hxd
      rw [Subst.update_self] at hx'
      obtain ⟨v, hv, d', hd', hexec⟩ := evalInstr_fold calls h hx'
      rw [hd'] at hd
      injection hd with hdd
      subst hdd
      rw [hexec] at hs
      injection hs with hs'
      subst hs'
      simp only [State.bind, lookupName_cons_self]
      exact hv.symm
    · rw [Subst.update_ne _ hxd] at hx'
      have henv := evalInstr_env calls hs
      rw [hd] at henv
      obtain ⟨v, hv⟩ := henv
      rw [hv]
      rw [lookupName_cons_ne v s.env (Ne.symm hxd)]
      exact h x c hx'
  · rename_i hnone
    -- `dst? = none` holds for the store and for the void call, and neither binds
    -- a register: the store writes memory and the call adopts what its callee
    -- leaves, and the environment is the same before and after both.
    have henv : s'.env = s.env := by
      have h' := evalInstr_env calls hs
      cases i with
      | store ty v p =>
          rw [show (Instr.store ty v p).dst? = none from rfl] at h'
          exact h'
      | callVoid c args =>
          rw [show (Instr.callVoid c args).dst? = none from rfl] at h'
          exact h'
      | _ => simp [Instr.dst?] at hnone
    intro x c hx
    rw [henv]
    exact h x c hx

/-- A name the substitution does not mention is not bound by a group of pending
`phi` cell-bindings, so a lookup below them is a lookup at the original
environment. -/
theorem lookupName_bindAll_of_unmentioned {s : State} {pend : List (String × Value)}
    {σ : Subst} (h : ∀ b ∈ pend, σ b.1 = none) {x : String} {c : Const}
    (hx : σ x = some c) : lookupName (s.bindAll pend).env x = lookupName s.env x := by
  induction pend generalizing s with
  | nil => rfl
  | cons b rest ih =>
      obtain ⟨n, v⟩ := b
      have hn : n ≠ x := by
        intro hnx
        have hb : σ n = none := h (n, v) (List.mem_cons_self ..)
        rw [hnx, hx] at hb
        cases hb
      have hrest : ∀ b ∈ rest, σ b.1 = none :=
        fun b hb => h b (List.mem_cons_of_mem _ hb)
      have hstep : lookupName ((s.bind n v).bindAll rest).env x
          = lookupName (s.bind n v).env x := ih hrest
      have hb : lookupName (s.bind n v).env x = lookupName s.env x := by
        simp only [State.bind, lookupName_cons_ne v s.env hn]
      rw [hb] at hstep
      exact hstep

/-- The environment invariant survives a group of pending bindings, provided the
substitution does not mention the names the group binds. -/
theorem EnvEmbeds.bindAll {s : State} {pend : List (String × Value)} {σ : Subst}
    (h : EnvEmbeds s.env σ) (hp : ∀ b ∈ pend, σ b.1 = none) :
    EnvEmbeds (s.bindAll pend).env σ := by
  intro x c hx
  rw [lookupName_bindAll_of_unmentioned (σ := σ) hp hx]
  exact h x c hx

/-- A `phi` step's substitution only removes the destination, so the invariant
carries. -/
theorem foldStep_phi_eq {σ : Subst} {d : String} {ty : Ty}
    {inc : List (String × Operand)} :
    foldStep σ (.phi d ty inc) = Subst.update σ d none := by
  simp only [foldStep, foldInstr, Instr.dst?]

theorem envEmbeds_foldStep_phi {σ : Subst} {s : State} {d : String} {ty : Ty}
    {inc : List (String × Operand)} (h : EnvEmbeds s.env σ) :
    EnvEmbeds s.env (foldStep σ (.phi d ty inc)) := by
  rw [foldStep_phi_eq]
  intro x c hx
  simp only [Subst.update] at hx
  by_cases hxd : x = d
  · rw [ite_eq_left hxd] at hx
    cases hx
  · rw [ite_eq_right hxd] at hx
    exact h x c hx

/-- The pending group's names are not mentioned by the substitution after the
step that added the last of them. -/
theorem foldStep_phi_pending {σ : Subst} {d : String} {ty : Ty}
    {inc : List (String × Operand)} {pend : List (String × Value)} {v : Value}
    (hp : ∀ b ∈ pend, σ b.1 = none) :
    ∀ b ∈ pend ++ [(d, v)], (foldStep σ (.phi d ty inc)) b.1 = none := by
  rw [foldStep_phi_eq]
  intro b hb
  by_cases hbd : b.1 = d
  · simp only [Subst.update, hbd, ite_true]
  · rw [Subst.update_ne none hbd]
    rcases List.mem_append.mp hb with hb | hb
    · exact hp b hb
    · simp only [List.mem_singleton] at hb
      exact absurd (by rw [hb]) hbd

/-- Folding an instruction list preserves its denotation, and leaves the
environment invariant holding at the end: the general statement, with the
leading `phi` run's pending bindings and the invariant that the substitution
does not mention them.  `denoteRun` steps one instruction at a time, so the
induction follows the list even through a run; each `phi` selects the same value
at the same untouched snapshot. -/
theorem foldInstrs_correct_run (calls : Calls) :
    ∀ (is : List Instr) (σ : Subst) (pend : List (String × Value)) (s : State),
      EnvEmbeds s.env σ →
      (∀ b ∈ pend, σ b.1 = none) →
      denoteRun calls pend (foldInstrs σ is).1 s = denoteRun calls pend is s ∧
        (∀ s', denoteRun calls pend is s = some s' →
          EnvEmbeds s'.env (foldInstrs σ is).2) := by
  intro is
  induction is with
  | nil =>
      intro σ pend s h hp
      refine ⟨rfl, ?_⟩
      intro s' hs'
      simp only [denoteRun, Option.some.injEq] at hs'
      subst hs'
      exact EnvEmbeds.bindAll h hp
  | cons i is ih =>
      intro σ pend s h hp
      refine ⟨?_, ?_⟩
      · rw [foldInstrs_cons_fst]
        by_cases hphi : i.isPhi = true
        · obtain ⟨d, ty, inc, rfl⟩ : ∃ d ty inc, i = .phi d ty inc := by
            cases i with
            | phi d ty inc => exact ⟨d, ty, inc, rfl⟩
            | _ => simp_all [Instr.isPhi]
          simp only [substInstr, denoteRun]
          rw [phiSelect_subst h]
          cases hs : phiSelect s inc with
          | none => rfl
          | some v =>
              simp only []
              exact (ih (foldStep σ (.phi d ty inc)) (pend ++ [(d, v)]) s
                (envEmbeds_foldStep_phi h) (foldStep_phi_pending hp)).1
        · have hi : i.isPhi = false := by
            cases i <;> simp_all [Instr.isPhi]
          have hsubst : (substInstr σ i).isPhi = false := by
            cases i <;> simp_all [substInstr, Instr.isPhi]
          rw [denoteRun_cons_of hsubst, denoteRun_cons_of hi,
            evalInstr_subst calls (EnvEmbeds.bindAll h hp)]
          cases he : evalInstr calls (s.bindAll pend) i with
          | none => rfl
          | some s'' =>
              simp only []
              exact (ih (foldStep σ i) [] s''
                (envEmbeds_foldStep calls (EnvEmbeds.bindAll h hp) he) (by simp)).1
      · intro s' hs'
        rw [foldInstrs_cons_snd]
        by_cases hphi : i.isPhi = true
        · obtain ⟨d, ty, inc, rfl⟩ : ∃ d ty inc, i = .phi d ty inc := by
            cases i with
            | phi d ty inc => exact ⟨d, ty, inc, rfl⟩
            | _ => simp_all [Instr.isPhi]
          simp only [denoteRun] at hs'
          cases hs : phiSelect s inc with
          | none => simp only [hs] at hs'; cases hs'
          | some v =>
              simp only [hs, Option.some.injEq] at hs'
              exact (ih (foldStep σ (.phi d ty inc)) (pend ++ [(d, v)]) s
                (envEmbeds_foldStep_phi h) (foldStep_phi_pending hp)).2 s' hs'
        · have hi : i.isPhi = false := by
            cases i <;> simp_all [Instr.isPhi]
          rw [denoteRun_cons_of hi] at hs'
          cases he : evalInstr calls (s.bindAll pend) i with
          | none => simp only [he] at hs'; cases hs'
          | some s'' =>
              simp only [he, Option.some.injEq] at hs'
              exact (ih (foldStep σ i) [] s''
                (envEmbeds_foldStep calls (EnvEmbeds.bindAll h hp) he)
                (by simp)).2 s' hs'

/-- Folding an instruction list preserves its denotation, and leaves the
environment invariant holding at the end. -/
theorem foldInstrs_correct (calls : Calls) (σ : Subst) (is : List Instr) (s : State)
    (h : EnvEmbeds s.env σ) :
    denoteCode calls (foldInstrs σ is).1 s = denoteCode calls is s ∧
      (∀ s', denoteCode calls is s = some s' → EnvEmbeds s'.env (foldInstrs σ is).2) := by
  have h := foldInstrs_correct_run calls is σ [] s h (by simp)
  simpa only [denoteCode, denoteRun, State.bindAll] using h

/-- The block-level theorem: folding preserves the block's instruction
denotation, and the end-of-block substitution is valid for the terminator. -/
theorem foldBlock_denote (calls : Calls) (b : Block) (s : State) :
    denoteCode calls (foldBlockInstrs b) s = denoteCode calls b.instrs s ∧
      (∀ s', denoteCode calls b.instrs s = some s' →
        execTerm s' (foldBlock b).term = execTerm s' b.term) := by
  have h := foldInstrs_correct calls Subst.empty b.instrs s
    (fun x c hx => by simp [Subst.empty] at hx)
  exact ⟨h.1, fun s' hs' => execTerm_subst (h.2 s' hs') b.term⟩

/-- One control step is unchanged by constant folding. -/
theorem step_foldConstants (calls : Calls) (f : Function) (s : State) :
    step calls (foldConstants f) s = step calls f s := by
  simp only [step, foldConstants, Function.findBlock]
  rw [findBlockList_map (g := foldBlock) (fun b => rfl) f.blocks s.pc]
  cases hb : findBlockList f.blocks s.pc with
  | none => simp
  | some b =>
      simp only [Option.map_some]
      have hblock := foldBlock_denote calls b s
      simp only [foldBlock] at hblock ⊢
      rw [hblock.1]
      split
      · rfl
      · rename_i s' hs'
        exact hblock.2 s' hs'

/-- A whole run is unchanged by constant folding. -/
theorem runFuel_foldConstants (calls : Calls) (n : Nat) (f : Function) (s : State) :
    runFuel calls n (foldConstants f) s = runFuel calls n f s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [runFuel_succ, runFuel_succ, step_foldConstants]
      cases hs : step calls f s with
      | ub => rfl
      | ret v s' => rfl
      | jump s' => exact ih s'

theorem foldBlock_name (b : Block) : (foldBlock b).name = b.name := rfl

theorem foldBlock_name_fun : ((fun x => x.name) ∘ foldBlock) = (fun b => b.name) := by
  funext b
  exact foldBlock_name b

theorem entry?_foldConstants (f : Function) :
    (foldConstants f).entry? = f.entry? := by
  simp [Function.entry?, foldConstants, List.head?_map, foldBlock_name_fun]

theorem initState_foldConstants (f : Function) (args : List Value) :
    initState (foldConstants f) args = initState f args := by
  simp [initState, foldConstants, Function.entry?, List.head?_map, foldBlock_name_fun]

/-- Constant folding preserves the observable behaviour exactly. -/
theorem foldConstants_beh (calls : Calls) (f : Function) (args : List Value)
    (o : Outcome) :
    Beh calls (foldConstants f) args o ↔ Beh calls f args o := by
  unfold Beh
  simp only [initState_foldConstants, runFuel_foldConstants]

/-- The certified pass. -/
def constantPropagation : Pass where
  name := "constprop"
  run := foldConstants

theorem constantPropagation_sound : constantPropagation.Sound :=
  fun calls f => Refines.of_iff (foldConstants_beh calls f)

end LeanLLVM
