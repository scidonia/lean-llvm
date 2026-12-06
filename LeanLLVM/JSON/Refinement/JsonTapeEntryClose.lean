/-
The dispatch-to-close cutpoint chain and a concrete returning walk summary.

`JsonTapeEntrySim` closes the real entry's prologue and the entry-to-dispatch
phase at pc `45`, and states its document fuel bound with the returning
`WalkSummary` as a premise.  For one concrete dispatch state this module
supplies that summary: it is a literal pc-`45` dispatch state (predecessor `39`)
on the five-byte string `"a\n"`, and the walk takes
it through the string-value path, calls `flat_validate_body` once at block
`189`, takes the accepting exit `196`, writes its record at block `198`, reaches
the close cutpoint `280`, and returns status zero at block `579` after the
lifetime markers.

The dispatch state is not identified with `entry_guard_phase`'s result.  That
phase projects only its frame, not its state's register file, and this witness
carries the walk's own allocation cells (`%15`, `%16`, `%21`, `%22`) and stack
base rather than the entry phase's `next0 + 1768` out-parameters.  The
entry-to-dispatch bridge is therefore not carried here: the chain starts at the
dispatch cutpoint itself.

Every control step is its own declaration, so the chain is checked at its
cutpoints: the dispatch (`45`), the string-value body read (`160`, `167`,
`173`, `185`), the validator call (`189`), its accepting exit (`196`), the
record write (`198`), the close (`280`), the sentinel test (`286`), the count
stores (`578`) and the return (`579`).  The refusal exit `193` branches to
`579` directly, so no cutpoint chain from `193` to `280` exists and the refusing
arm is not carried.  The validator body's own loops are not budgeted: `runFuel`
counts control steps and a `Calls` application is one `evalInstr` step, so the
single call at `189` is one unit.

The returning summary is produced, not supplied: `dispatch_summary_accept`
instantiates `WalkSummary` at the dispatch state with the twelve control steps
and the frame the run leaves, and `dispatch_fuel_accept` lifts it to the fuel
bound `16 * (2 * [0, 4].length + 1) + 8`.  The negative control
`skipped_validator_ub` shows that a calls environment which does not resolve the
validator makes block `189` undefined, so no fuel reaches the return.
-/
import LeanLLVM.JSON.Refinement.JsonTapeEntrySim

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace LeanLLVM.Refinement.JsonTapeEntryClose

open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonTapeWalkIR
open LeanLLVM.Refinement.JsonTapeWalkEntrySim

/-! ### The concrete document

The input window is the five bytes `"a\n"` at `2000`, with the entry array
`[0, 4]` at `40` (the entry at `0` and the entry after the body at `4`, then the
past-the-end sentinel `5`), the escape positions `[2]` at `64`, and the escape
cursor slot at `24` holding zero (block `185` rewrites the same zero).  The
cells the run writes later — the record buffer at `3000`, the count slots at
`3008`/`3016`/`3024` and the zeroed error record at `200` — are absent here and
read `none` until then, because `Mem` is a finite association list. -/
def closeDocMem : Mem :=
  [(24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0),
   (40, 0), (41, 0), (42, 0), (43, 0),
   (44, 4), (45, 0), (46, 0), (47, 0),
   (48, 5), (49, 0), (50, 0), (51, 0),
   (64, 2), (65, 0), (66, 0), (67, 0),
   (108, 0), (109, 0), (110, 0), (111, 0),
   (112, 0), (113, 0), (114, 0), (115, 0),
   (2000, 0x22), (2001, 0x61), (2002, 0x5C), (2003, 0x6E), (2004, 0x22)]

/-- The dispatch state's register file: the window, the length, the entry array,
the escape positions, their count and their cursor-slot pointer, the buffer, the
two lifetime slots, the container stack, the count slots, the error record, the
two record-holder pointers and the prologue's guard registers. -/
def closeDispatchEnv : Env :=
  [("%1", .ptr 2000), ("%2", .int 64 5#64), ("%3", .ptr 40),
   ("%4", .ptr 64), ("%5", .int 64 1#64), ("%9", .ptr 3000),
   ("%10", .ptr 3008), ("%11", .ptr 3016), ("%12", .ptr 3024),
   ("%13", .ptr 200), ("%15", .ptr 4000), ("%16", .ptr 4004),
   ("%19", .ptr 24), ("%20", .ptr 32), ("%21", .ptr 5000),
   ("%22", .ptr 5008), ("%36", .int 32 0#32), ("%37", .int 64 0#64)]

/-- The dispatch cutpoint `45`, entered from the guard block `39`. -/
def closeS45 : State :=
  { env := closeDispatchEnv, mem := closeDocMem, next := 1768,
    pc := "45", pre := some "39" }

/-- The accepting validator environment: every callee the walk delegates
resolves to the accepting status one, with the memory and the allocator state
unchanged.
The status is the `Calls` environment's, exactly as `block189_step_accept` takes
it as a hypothesis. -/
def closeAcceptSub : Calls := fun _ _ mem next => some ⟨.int 32 1, mem, next⟩

/-- The environment in which no call resolves, the skipped-validator control. -/
def closeSkipSub : Calls := fun _ _ _ _ => none

/-! ### The chain, one control step per declaration -/

/-- The state a control result lands in. -/
def jumpTarget (s : State) (c : Ctrl) : State :=
  match c with
  | .jump s' => s'
  | .ret _ s' => s'
  | .ub => s

/-- Block `45` on the string byte: the seven phis, the window address and the
`0x22` load, then the switch to the string-value path at `160`. -/
def closeS160 : State := jumpTarget closeS45
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS45)

/-- Block `160`: the entry word and its zero extension, the length guard. -/
def closeS167 : State := jumpTarget closeS160
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS160)

/-- Block `167`: the body length, the cursor load and the escape-list test. -/
def closeS173 : State := jumpTarget closeS167
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS167)

/-- Block `173`: the escape position and the containment test. -/
def closeS185 : State := jumpTarget closeS173
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS173)

/-- Block `185`: the cursor store and the end test, the edge to the validator. -/
def closeS189 : State := jumpTarget closeS185
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS185)

/-- Block `189`'s accepting exit: the validator returned one, `%192` is false. -/
def closeS196 : State := jumpTarget closeS189
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS189)

/-- Block `196`: the two lifetime markers, the branch to the record write. -/
def closeS198 : State := jumpTarget closeS196
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS196)

/-- Block `198`: the string token's record word and its store, the count's successor. -/
def closeS280 : State := jumpTarget closeS198
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS198)

/-- Block `280`: the close's depth test, the edge to the sentinel block `286`. -/
def closeS286 : State := jumpTarget closeS280
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS280)

/-- Block `286`: the entry-array sentinel test and the accept edge. -/
def closeS578 : State := jumpTarget closeS286
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS286)

/-- Block `578`: the three count stores and the zeroed error record. -/
def closeS579 : State := jumpTarget closeS578
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS578)

/-- Block `579`'s return. -/
def closeSRet : State := jumpTarget closeS579
  (LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction closeS579)

theorem step_45_dispatch : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS45 = .jump closeS160 := rfl

theorem step_160 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS160 = .jump closeS167 := rfl

theorem step_167 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS167 = .jump closeS173 := rfl

theorem step_173 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS173 = .jump closeS185 := rfl

theorem step_185 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS185 = .jump closeS189 := rfl

theorem step_189_accept : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS189 = .jump closeS196 := rfl

theorem step_196 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS196 = .jump closeS198 := rfl

theorem step_198 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS198 = .jump closeS280 := rfl

theorem step_280 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS280 = .jump closeS286 := rfl

theorem step_286 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS286 = .jump closeS578 := rfl

theorem step_578 : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS578 = .jump closeS579 := rfl

theorem step_579_ret : LeanLLVM.step (walkCalls closeAcceptSub) walkRealFunction
    closeS579 = .ret (some (.int 32 (BitVec.ofNat 32 statusOk))) closeSRet := rfl

/-! ### The returning summary -/

/-- The dispatch's twelve control steps end in the status-zero return. -/
theorem dispatch_run_accept :
    runFuel (walkCalls closeAcceptSub) 12 walkRealFunction closeS45 =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk))) closeSRet.mem) := by
  rw [show (12 : Nat) = 11 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS45 closeS160
      step_45_dispatch 11]
  rw [show (11 : Nat) = 10 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS160 closeS167
      step_160 10]
  rw [show (10 : Nat) = 9 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS167 closeS173
      step_167 9]
  rw [show (9 : Nat) = 8 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS173 closeS185
      step_173 8]
  rw [show (8 : Nat) = 7 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS185 closeS189
      step_185 7]
  rw [show (7 : Nat) = 6 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS189 closeS196
      step_189_accept 6]
  rw [show (6 : Nat) = 5 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS196 closeS198
      step_196 5]
  rw [show (5 : Nat) = 4 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS198 closeS280
      step_198 4]
  rw [show (4 : Nat) = 3 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS280 closeS286
      step_280 3]
  rw [show (3 : Nat) = 2 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS286 closeS578
      step_286 2]
  rw [show (2 : Nat) = 1 + 1 from rfl,
    LeanLLVM.Refinement.JsonTapeEntrySim.runFuel_jump (walkCalls closeAcceptSub) walkRealFunction closeS578 closeS579
      step_578 1]
  rfl

/-- The five reads the frame needs at the return: the entry array's three words,
the escape cursor, and the string token's record at the buffer's only slot. -/
theorem closeSRet_reads :
    (readBytes closeSRet.mem 40 4 = some (natToBytes 0 4)) ∧
    (readBytes closeSRet.mem 44 4 = some (natToBytes 4 4)) ∧
    (readBytes closeSRet.mem 48 4 = some (natToBytes 5 4)) ∧
    (readBytes closeSRet.mem 24 8 = some (natToBytes 0 8)) ∧
    (readBytes closeSRet.mem 3000 8 = some (natToBytes (recWord 10 0 5).toNat 8)) := by
  decide

/-- The frame at the return: the entry array, the escape cursor, the record
buffer holding the one record, and the empty container stack. -/
theorem closeSRet_frame :
    WalkFrame closeSRet.mem 5 [0, 4] 40 24 0 3000 32
      ⟨2, 0, 0, [], 0, [recWord 10 0 5]⟩ := by
  obtain ⟨h40, h44, h48, h24, hbuf⟩ := closeSRet_reads
  refine ⟨?_, h24, ?_, ?_⟩
  · intro j hj
    have hj2 : j ≤ 2 := by simpa using hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact h40
    · exact h44
    · exact h48
  · intro j hj
    have hj1 : j < 1 := by simpa using hj
    have h : j = 0 := by omega
    subst h
    simpa using hbuf
  · intro j hj
    have hsp : (⟨2, 0, 0, [], 0, [recWord 10 0 5]⟩ : WSt).sp = 0 := rfl
    rw [hsp] at hj
    exact absurd hj (by omega)

/-- The concrete returning summary: the dispatch state's twelve control steps
end in the status-zero return with the frame above. -/
def dispatch_summary_accept :
    WalkSummary (walkCalls closeAcceptSub) walkRealFunction closeS45
      5 [0, 4] 40 24 0 3000 32 statusOk ⟨2, 0, 0, [], 0, [recWord 10 0 5]⟩ 12 1 where
  s' := closeSRet
  hrun := dispatch_run_accept
  hstatus := Or.inl rfl
  hframe := closeSRet_frame
  hbound := by decide

/-- The document-derived fuel bound at the dispatch state. -/
theorem dispatch_fuel_accept :
    runFuel (walkCalls closeAcceptSub) (16 * (2 * [0, 4].length + 1) + 8)
        walkRealFunction closeS45 =
      some (.ret (some (.int 32 (BitVec.ofNat 32 statusOk)))
        dispatch_summary_accept.s'.mem) :=
  walkSummary_fuel_bound dispatch_summary_accept (by decide)

/-! ### The negative control -/

/-- A calls environment that does not resolve the validator makes block `189`
undefined: skipping the call cannot reach either exit. -/
theorem skipped_validator_ub :
    LeanLLVM.step (walkCalls closeSkipSub) walkRealFunction closeS189 = .ub := rfl

/-- No fuel reaches a return from the skipped-validator state. -/
theorem skipped_validator_no_return (k : Nat) (v : Option Value) (m : Mem) :
    runFuel (walkCalls closeSkipSub) k walkRealFunction closeS189 ≠
      some (.ret v m) := by
  cases k with
  | zero => simp [runFuel]
  | succ k =>
      simp only [runFuel, skipped_validator_ub]
      intro h
      cases h

/-! ### Axiom report -/

/- Each declaration below is pinned to the refinement ceiling
`[propext, Classical.choice, Quot.sound]`; its docstring is the observed
`#print axioms` message, so a proof that grows an axiom fails its guard. -/

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.step_45_dispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_45_dispatch

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.step_189_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_189_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.step_579_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_579_ret

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.dispatch_run_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dispatch_run_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.dispatch_summary_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dispatch_summary_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.dispatch_fuel_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dispatch_fuel_accept

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.skipped_validator_ub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms skipped_validator_ub

/-- info: 'LeanLLVM.Refinement.JsonTapeEntryClose.skipped_validator_no_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms skipped_validator_no_return

end LeanLLVM.Refinement.JsonTapeEntryClose
