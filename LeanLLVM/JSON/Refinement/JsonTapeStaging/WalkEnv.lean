import LeanLLVM.JSON.Refinement.JsonTapeStaging.Utf8SuccessFinal
namespace LeanLLVM.Refinement.JsonTapeStaging
set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedVariables false
open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open LeanLLVM.Refinement.JsonEntryIR
open LeanLLVM.Refinement.JsonUtf8IR
open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics
/-! ### The start state with the sink global

The fixture uses `@__const.leanllvm_json_tape.sink` in block `202`'s `memcpy`.
`EntryState` binds only the eight parameters, so the bare state cannot evaluate
the global operand.  The row starts from that state with the global consed on
its environment, and lifts the staging `Path` across the extension: the staging
blocks name no global, and the extra binding is not a register any block reads
or shadows. -/

/-- The sink global's name. -/
def sinkName : String := "@__const.leanllvm_json_tape.sink"

/-- The row's start state: the ABI entry with the sink global bound. -/
def walkStartState {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) (g : Nat) : State :=
  { EntryState tapeStagingFunction fr.args mem fr.alloc with
    env := (sinkName, .ptr g) ::
      (EntryState tapeStagingFunction fr.args mem fr.alloc).env }

/-- The names the staging path reads: every non-`202` block's instruction and
terminator read set, plus the walk cells the endpoint exposes. -/
def walkRegNames : List String :=
  (tapeStagingFunction.blocks.filter (fun b => b.name != "202")).flatMap
      (fun b => instrsUses b.instrs ++ b.term.uses) ++
    ["%0", "%1", "%2", "%3", "%4", "%5", "%6", "%10", "%11", "%12", "%13",
     "%14", "%15", "%17", "%47", "%60", "%64", "%67", "%70", "%111", "%170"]

/-- A block found by name has that name. -/
private theorem findBlockList_name' {bs : List Block} {n : String} {b : Block}
    (h : findBlockList bs n = some b) : b.name = n := by
  induction bs with
  | nil => simp [findBlockList] at h
  | cons b0 rest ih =>
      simp only [findBlockList] at h
      split at h
      · cases h
        assumption
      · exact ih h

/-- No non-`202` block reads the sink global. -/
theorem blocks_sink_free :
    (tapeStagingFunction.blocks.filter (fun b => b.name != "202")).all
      (fun b => decide (sinkName ∉ instrsUses b.instrs ++ b.term.uses)) = true := by
  decide

theorem sinkName_not_mem_staging_uses :
    sinkName ∉ (tapeStagingFunction.blocks.filter
      (fun b => b.name != "202")).flatMap
        (fun b => instrsUses b.instrs ++ b.term.uses) := by
  rw [List.mem_flatMap]
  rintro ⟨b, hb, hmem⟩
  have hall := List.all_eq_true.mp blocks_sink_free b hb
  exact of_decide_eq_true hall hmem

/-- The sink name is not a register the staging path reads. -/
theorem sinkName_not_mem_walkRegNames : sinkName ∉ walkRegNames := by
  unfold walkRegNames
  intro h
  rcases List.mem_append.mp h with h1 | h2
  · exact sinkName_not_mem_staging_uses h1
  · exact absurd h2 (by decide)

/-- Two states at the same block that agree on `walkRegNames`. -/
def Lift (s t : State) : Prop :=
  State.AgreeOn walkRegNames s t ∧ t.pc = s.pc

/-- The entry state and the global-bearing start agree on every staging name. -/
theorem walkStart_agree {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) (g : Nat) :
    State.AgreeOn walkRegNames
      (EntryState tapeStagingFunction fr.args mem fr.alloc)
      (walkStartState fr mem g) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro n hn
  show lookupName (EntryState tapeStagingFunction fr.args mem fr.alloc).env n =
    lookupName ((sinkName, .ptr g) ::
      (EntryState tapeStagingFunction fr.args mem fr.alloc).env) n
  rw [lookupName_cons_ne]
  exact fun h => sinkName_not_mem_walkRegNames (h ▸ hn)

theorem walkStart_lift {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) (g : Nat) :
    Lift (EntryState tapeStagingFunction fr.args mem fr.alloc)
      (walkStartState fr mem g) :=
  ⟨walkStart_agree fr mem g, rfl⟩

/-- Block `202`'s terminator is a `ret`, so no step from `"202"` is a jump. -/
theorem execTerm_ret_ne_jump (s : State) (ty : Ty) (v : Option Operand) (s' : State) :
    execTerm s (.ret ty v) ≠ .jump s' := by
  cases ty <;> cases v <;> simp only [execTerm] <;>
    first
      | (split <;> simp)
      | simp

theorem step_202_not_jump (calls : Calls) {s s' : State} (hpc : s.pc = "202") :
    LeanLLVM.step calls tapeStagingFunction s ≠ .jump s' := by
  intro h
  unfold LeanLLVM.step at h
  rw [hpc, stage202_findBlock] at h
  cases hc : denoteCode calls stage202Block.instrs s with
  | none => simp only [hc] at h; cases h
  | some s1 =>
      simp only [hc] at h
      exact execTerm_ret_ne_jump s1 (.int 64) (some (lit 64 0)) s' h

/-- No block in the staging body defines the sink global. -/
theorem sinkName_not_defined :
    tapeStagingFunction.blocks.all (fun b =>
      b.instrs.all (fun i => decide (i.dst? ≠ some sinkName))) = true := by
  decide

/-- The per-instruction env-extension congruence, as `evalInstr_agree` states it. -/
theorem evalInstr_envExt (calls : Calls) {ns : List String} {s t : State}
    (h : State.AgreeOn ns s t) (i : Instr)
    (hread : ∀ n ∈ i.uses, n ∈ ns) {s' : State}
    (hs : evalInstr calls s i = some s') :
    ∃ t', evalInstr calls t i = some t' ∧ State.AgreeOn ns s' t' :=
  evalInstr_agree calls h hread hs

/-- The `br` terminator's congruence. -/
theorem execTerm_br_envExt {ns : List String} {s t s' : State} {d : String}
    (h : State.AgreeOn ns s t) (hpc : t.pc = s.pc)
    (hj : execTerm s (.br d) = .jump s') :
    ∃ t', execTerm t (.br d) = .jump t' ∧ State.AgreeOn ns s' t' ∧ t'.pc = s'.pc := by
  cases hj
  exact ⟨{ t with pc := d, pre := some t.pc }, rfl,
    ⟨h.1, h.2.1, by simp [hpc], fun n hn => h.2.2.2 n hn⟩, rfl⟩

/-- The `condbr` terminator's congruence. -/
theorem execTerm_condbr_envExt {ns : List String} {s t s' : State} {c : Operand}
    {t1 f : String} (h : State.AgreeOn ns s t) (hpc : t.pc = s.pc)
    (huses : ∀ n ∈ Operand.regs c, n ∈ ns)
    (hj : execTerm s (.condbr c t1 f) = .jump s') :
    ∃ t', execTerm t (.condbr c t1 f) = .jump t' ∧ State.AgreeOn ns s' t' ∧ t'.pc = s'.pc := by
  have heval := evalOperand_agree (s := s) (t := t) (op := c)
    (fun n hn => h.2.2.2 n (huses n hn))
  cases hec : evalOperand s c with
  | none =>
      dsimp only [execTerm] at hj
      rw [hec] at hj
      simp at hj
  | some val =>
      have ht : evalOperand t c = some val := by rw [← heval]; exact hec
      cases val with
      | int w b =>
          cases w with
          | zero =>
              dsimp only [execTerm] at hj
              try simp only [hec] at hj
              try simp at hj
              try cases hj
          | succ w' =>
              cases w' with
              | zero =>
                  by_cases hb : b = 1
                  · have hgoal : execTerm t (.condbr c t1 f) =
                        .jump { t with pc := t1, pre := some t.pc } := by
                      dsimp only [execTerm]
                      rw [ht]
                      simp only [Nat.zero_add]
                      rw [if_pos hb]
                    dsimp only [execTerm] at hj
                    try simp only [hec] at hj
                    try simp only [Nat.zero_add] at hj
                    rw [if_pos hb] at hj
                    cases hj
                    exact ⟨_, hgoal, ⟨h.1, h.2.1, by simp [hpc],
                      fun n hn => h.2.2.2 n hn⟩, rfl⟩
                  · by_cases hb0 : b = 0
                    · have hgoal : execTerm t (.condbr c t1 f) =
                          .jump { t with pc := f, pre := some t.pc } := by
                        dsimp only [execTerm]
                        rw [ht]
                        simp only [Nat.zero_add]
                        rw [if_neg hb, if_pos hb0]
                      dsimp only [execTerm] at hj
                      try simp only [hec] at hj
                      try simp only [Nat.zero_add] at hj
                      rw [if_neg hb, if_pos hb0] at hj
                      cases hj
                      exact ⟨_, hgoal, ⟨h.1, h.2.1, by simp [hpc],
                        fun n hn => h.2.2.2 n hn⟩, rfl⟩
                    · exfalso
                      have hub : execTerm s (.condbr c t1 f) = .ub := by
                        dsimp only [execTerm]
                        rw [hec]
                        simp only [Nat.zero_add]
                        rw [if_neg hb, if_neg hb0]
                      rw [hub] at hj
                      cases hj
              | succ w'' =>
                  dsimp only [execTerm] at hj
                  try simp only [hec] at hj
                  try simp at hj
                  try cases hj
      | ptr a =>
          dsimp only [execTerm] at hj
          try simp only [hec] at hj
          try simp at hj
          try cases hj
      | float x =>
          dsimp only [execTerm] at hj
          try simp only [hec] at hj
          try simp at hj
          try cases hj
      | vec n wv ls =>
          dsimp only [execTerm] at hj
          try simp only [hec] at hj
          try simp at hj
          try cases hj
      | vecPoison n wv =>
          dsimp only [execTerm] at hj
          try simp only [hec] at hj
          try simp at hj
          try cases hj
      | poison =>
          dsimp only [execTerm] at hj
          try simp only [hec] at hj
          try simp at hj
          try cases hj

/-- The `switch` terminator's congruence. -/
theorem execTerm_switch_envExt {ns : List String} {s t s' : State} {ty : Ty}
    {v : Operand} {d : String} {cs : List (Const × String)}
    (h : State.AgreeOn ns s t) (hpc : t.pc = s.pc)
    (huses : ∀ n ∈ Operand.regs v, n ∈ ns)
    (hj : execTerm s (.switch ty v d cs) = .jump s') :
    ∃ t', execTerm t (.switch ty v d cs) = .jump t' ∧ State.AgreeOn ns s' t' ∧ t'.pc = s'.pc := by
  have heval := evalOperand_agree (s := s) (t := t) (op := v)
    (fun n hn => h.2.2.2 n (huses n hn))
  cases ty with
  | int w =>
      cases hec : evalOperand s v with
      | none =>
          dsimp only [execTerm] at hj
          rw [hec] at hj
          simp at hj
      | some val =>
          have ht : evalOperand t v = some val := by rw [← heval]; exact hec
          cases val with
          | int w' b =>
              by_cases hw : w' = w
              · let dsel : String := (Option.map (fun x => x.2)
                  (List.find? (fun c => decide (c.1.toValue = some (.int w' b))) cs)).getD d
                have hgoal : execTerm t (.switch (.int w) v d cs) =
                    .jump { t with pc := dsel, pre := some t.pc } := by
                  dsimp only [execTerm]
                  rw [ht]
                  change (if w' = w then Ctrl.jump { t with pc := dsel, pre := some t.pc }
                    else Ctrl.ub) = Ctrl.jump { t with pc := dsel, pre := some t.pc }
                  rw [if_pos hw]
                dsimp only [execTerm] at hj
                try simp only [hec] at hj
                change (if w' = w then Ctrl.jump { s with pc := dsel, pre := some s.pc }
                  else Ctrl.ub) = Ctrl.jump s' at hj
                rw [if_pos hw] at hj
                cases hj
                exact ⟨_, hgoal, ⟨h.1, h.2.1, by simp [hpc],
                  fun n hn => h.2.2.2 n hn⟩, rfl⟩
              · dsimp only [execTerm] at hj
                simp only [hec, hw] at hj
                try simp at hj
                try cases hj
          | ptr a =>
              dsimp only [execTerm] at hj
              try simp only [hec] at hj
              try simp at hj
              try cases hj
          | float x =>
              dsimp only [execTerm] at hj
              try simp only [hec] at hj
              try simp at hj
              try cases hj
          | vec n wv ls =>
              dsimp only [execTerm] at hj
              try simp only [hec] at hj
              try simp at hj
              try cases hj
          | vecPoison n wv =>
              dsimp only [execTerm] at hj
              try simp only [hec] at hj
              try simp at hj
              try cases hj
          | poison =>
              dsimp only [execTerm] at hj
              try simp only [hec] at hj
              try simp at hj
              try cases hj
  | ptr => dsimp only [execTerm] at hj; try simp at hj; try cases hj
  | double => dsimp only [execTerm] at hj; try simp at hj; try cases hj
  | void => dsimp only [execTerm] at hj; try simp at hj; try cases hj
  | vec n w => dsimp only [execTerm] at hj; try simp at hj; try cases hj
  | array n el => dsimp only [execTerm] at hj; try simp at hj; try cases hj
  | struct nm bytes => dsimp only [execTerm] at hj; try simp at hj; try cases hj

/-- The terminator congruence, assembled from the per-terminator lemmas. -/
theorem execTerm_envExt {ns : List String} {s t s' : State} {term : Term}
    (h : State.AgreeOn ns s t) (hpc : t.pc = s.pc)
    (huses : ∀ n ∈ term.uses, n ∈ ns)
    (hj : execTerm s term = .jump s') :
    ∃ t', execTerm t term = .jump t' ∧ State.AgreeOn ns s' t' ∧ t'.pc = s'.pc := by
  cases term with
  | ret ty v => exact absurd hj (execTerm_ret_ne_jump s ty v s')
  | br d => exact execTerm_br_envExt h hpc hj
  | condbr c t1 f =>
      exact (execTerm_condbr_envExt h hpc (by simpa [Term.uses] using huses) hj)
  | switch ty v d cs =>
      exact (execTerm_switch_envExt h hpc (by simpa [Term.uses] using huses) hj)
  | unreachable => dsimp only [execTerm] at hj; simp at hj

/-- The terminator agreement in the form `Path.envExtendTrue` consumes. -/
theorem execTerm_agree {ns : List String} {s t s' : State} {term : Term}
    (h : State.AgreeOn ns s t) (hpc : t.pc = s.pc)
    (huses : ∀ n ∈ term.uses, n ∈ ns)
    (hj : execTerm s term = .jump s') :
    ∃ t', execTerm t term = .jump t' ∧ State.AgreeOn ns s' t' ∧ t'.pc = s'.pc :=
  execTerm_envExt h hpc huses hj

/-- Every non-`202` block's read set and terminator read set is in
`walkRegNames`. -/
theorem walkRegNames_block_uses {b : Block} (hb : b ∈ tapeStagingFunction.blocks)
    (hname : b.name ≠ "202") :
    ∀ n ∈ instrsUses b.instrs ++ b.term.uses, n ∈ walkRegNames := by
  intro n hn
  unfold walkRegNames
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp [hname]⟩, hn⟩

/-- **One control step transports across the environment extension.** -/
theorem step_agree {arena win : Nat} {s t s' : State}
    (h : Lift s t) (hs : LeanLLVM.step (stageCallsUtf8 arena win)
      tapeStagingFunction s = .jump s') :
    ∃ t', LeanLLVM.step (stageCallsUtf8 arena win) tapeStagingFunction t = .jump t' ∧
      Lift s' t' := by
  obtain ⟨hagree, hpc⟩ := h
  have hne : s.pc ≠ "202" := by
    intro h202
    exact step_202_not_jump _ h202 hs
  unfold LeanLLVM.step at hs ⊢
  cases hf : tapeStagingFunction.findBlock s.pc with
  | none => simp only [hf] at hs; cases hs
  | some b =>
      have hf' : tapeStagingFunction.findBlock t.pc =
          tapeStagingFunction.findBlock s.pc := by rw [hpc]
      rw [hf'] at ⊢
      simp only [hf] at hs ⊢
      have hbname : b.name = s.pc := findBlockList_name' hf
      have huses : ∀ n ∈ instrsUses b.instrs ++ b.term.uses, n ∈ walkRegNames :=
        walkRegNames_block_uses (findBlockList_mem hf)
          (by rw [hbname]; exact hne)
      cases hcode : denoteCode (stageCallsUtf8 arena win) b.instrs s with
      | none => simp only [hcode] at hs; cases hs
      | some s1 =>
          simp only [hcode] at hs ⊢
          obtain ⟨t1, htcode, hagree1⟩ :=
            denoteCode_agree (stageCallsUtf8 arena win) b.instrs hagree
              (fun n hn => huses n (List.mem_append_left _ hn)) hcode
          have hpc1 : t1.pc = s1.pc := by
            rw [PipelineBodyFacts.denoteCode_pc htcode,
              PipelineBodyFacts.denoteCode_pc hcode]
            exact hpc
          have htermuses : ∀ n ∈ b.term.uses, n ∈ walkRegNames :=
            fun n hn => huses n (List.mem_append_right _ hn)
          obtain ⟨t', htterm, hagree', hpc'⟩ :=
            execTerm_agree hagree1 hpc1 htermuses hs
          exact ⟨t', by rw [htcode]; exact htterm, ⟨hagree', hpc'⟩⟩

/-- **The staging `Path` restarts from the global-bearing start state.** -/
noncomputable def Path.envExtendTrue {arena win : Nat} {s e : State}
    (p : Path (stageCallsUtf8 arena win) tapeStagingFunction (fun _ => True) s e)
    (t0 : State) (h : Lift s t0) :
    PSigma (fun t =>
      Path (stageCallsUtf8 arena win) tapeStagingFunction (fun _ => True) t0 t ×
        PLift (Lift e t)) :=
  match p with
  | .nil s => ⟨t0, .nil t0, PLift.up h⟩
  | .step hok hs rest =>
      let hex := step_agree h hs
      let t' := Classical.choose hex
      let rest' := Path.envExtendTrue rest t' (Classical.choose_spec hex).2
      ⟨rest'.1, .step trivial (Classical.choose_spec hex).1 rest'.2.1, rest'.2.2⟩

/-- The env-extended path has the original number of steps. -/
theorem Path.length_envExtendTrue {arena win : Nat} {s e : State}
    (p : Path (stageCallsUtf8 arena win) tapeStagingFunction (fun _ => True) s e)
    (t0 : State) (h : Lift s t0) :
    (Path.envExtendTrue p t0 h).2.1.length = p.length := by
  induction p generalizing t0 with
  | nil => rfl
  | @step s s' e hok hs rest ih =>
      simp only [Path.envExtendTrue, Path.length]
      rw [ih]

/-- The sink binding survives every staging step. -/
theorem step_global {arena win : Nat} {s s' : State} {v : Value}
    (hs : LeanLLVM.step (stageCallsUtf8 arena win) tapeStagingFunction s = .jump s')
    (hg : lookupName s.env sinkName = some v) :
    lookupName s'.env sinkName = some v := by
  unfold LeanLLVM.step at hs
  cases hf : tapeStagingFunction.findBlock s.pc with
  | none => simp only [hf] at hs; cases hs
  | some b =>
      simp only [hf] at hs
      cases hcode : denoteCode (stageCallsUtf8 arena win) b.instrs s with
      | none => simp only [hcode] at hs; cases hs
      | some s1 =>
          simp only [hcode] at hs
          have hno : ∀ i ∈ b.instrs, i.dst? ≠ some sinkName := by
            have hall := List.all_eq_true.mp sinkName_not_defined b
              (findBlockList_mem hf)
            exact fun i hi hd => of_decide_eq_true (List.all_eq_true.mp hall i hi) hd
          have h1 : lookupName s1.env sinkName = lookupName s.env sinkName :=
            denoteCode_lookupName (stageCallsUtf8 arena win) b.instrs sinkName hno s s1 hcode
          rw [execTerm_jump_env hs]
          exact h1.trans hg

/-- The sink binding survives the whole staging path. -/
theorem Path.envGlobal {arena win : Nat} {s e : State}
    (p : Path (stageCallsUtf8 arena win) tapeStagingFunction (fun _ => True) s e)
    {v : Value}
    (hg : lookupName s.env sinkName = some v) :
    lookupName e.env sinkName = some v :=
  Path.transport (fun s s' _ hs hg => step_global hs hg) p hg


/-- The global binding at the row's start state. -/
theorem walkStartState_glob {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    (mem : Mem) (g : Nat) :
    lookupName (walkStartState fr mem g).env sinkName = some (.ptr g) := by
  simp [walkStartState, sinkName, lookupName]

/-- The accepted in-memory gate's byte-order-mark check, inverted. -/
theorem stageGate_ok_not_bom {l : Limits} {bs : List UInt8}
    (h : stageGate l bs = .ok ()) :
    ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF) := by
  intro hb
  have hlong : ¬ (bs.length > l.maxInput ∨ bs.length > 2 ^ 30 - 1) := by
    intro hh
    rw [stageGate_inputTooLong l bs hh] at h
    cases h
  have h2 : (bs.length ≥ 3 && bs[0]? = some 0xEF && bs[1]? = some 0xBB &&
      bs[2]? = some 0xBF) = true := by
    obtain ⟨a, b, c, d⟩ := hb
    simp [a, b, c, d]
  rw [stageGate_bom l bs hlong h2] at h
  cases h

/-- A staged document is not refused for a byte-order mark. -/
theorem notBom_of_stage_ok {l : Limits} {bs : List UInt8} {s : Staged}
    (h : stage l bs = .ok s) :
    ¬ (bs.length ≥ 3 ∧ bs[0]? = some 0xEF ∧ bs[1]? = some 0xBB ∧
      bs[2]? = some 0xBF) := by
  have hg : stageGate l bs = .ok () := by
    unfold stage at h
    split at h
    · cases h
    · rename_i u hu
      rw [hu]
  exact stageGate_ok_not_bom hg

/-- The staging bounds give the prefilter's limit premise. -/
theorem prefilter_limit {bs : List UInt8}
    (hmax : bs.length ≤ Limits.default.maxInput)
    (hbound : bs.length ≤ 2 ^ 30 - 1) :
    ¬ (bs.length > Limits.default.maxInput ∨ bs.length > 2 ^ 30 - 1) := by
  omega

/-- The escape stream is bounded by the padded window's byte count. -/
theorem kEscapeGo_length_le (bs : List UInt8) (f i : Nat) :
    (kEscapeGo bs f i).length ≤ 64 * f := by
  induction f generalizing i with
  | zero => simp [kEscapeGo]
  | succ f ih =>
      simp only [kEscapeGo, kEscapeBlock, List.length_append, List.length_map]
      have hb := escapePositionsFrom_length_le (kBlock bs i) (kCarry bs i)
      rw [kBlock_length] at hb
      have := ih (i + 1)
      omega

theorem kEscapePositions_length_le (bs : List UInt8) :
    (kEscapePositions bs).length ≤ 64 * blocksOf bs.length :=
  kEscapeGo_length_le bs (blocksOf bs.length) 0

theorem kEscapePositions_length_lt (bs : List UInt8)
    (hbound : bs.length ≤ 2 ^ 30 - 1) :
    (kEscapePositions bs).length < 2 ^ 64 := by
  have h := kEscapePositions_length_le bs
  unfold blocksOf at h
  have hdiv := Nat.div_mul_le_self (bs.length + 63) 64
  omega

/-- The writer's `any_hi` word is apart from the global when the whole slot block
is. -/
theorem regionsApart_tw64_global {l : Limits} {bs : List UInt8} (fr : StageFrame l bs)
    {g : Nat} (h : RegionsApart g 80 fr.alloc 296) :
    RegionsApart (fr.tw + 64) 4 g 80 := by
  have htw : fr.tw = fr.alloc + 8 := rfl
  rcases h with h | h
  · right; omega
  · left; omega


#print axioms evalInstr_envExt
#print axioms execTerm_br_envExt
#print axioms execTerm_condbr_envExt
#print axioms execTerm_switch_envExt
#print axioms execTerm_envExt
#print axioms execTerm_agree
#print axioms step_agree
#print axioms Path.envExtendTrue
#print axioms Path.length_envExtendTrue
#print axioms Path.envGlobal

end LeanLLVM.Refinement.JsonTapeStaging
