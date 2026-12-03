/-
The validate-only body's refinement: the pinned `@flat_validate_body` run against
the specification `validatePositions`, and the lowering correspondence its pinned
form rests on.

`probes/install/ir/json-tape-validate.ll` holds the two definitions that decide a
string body in `kernel/json/tape_flat_walk.c` at `FLAT_VALIDATE_ONLY=1`:
`@flat_validate_body` (the walk over the escape-position list) and `@flat_hex4`
(the four-digit reader it calls, out of line).  The fixture is the **lowered**
emission — `opt -passes=lower-switch` before the two `define` blocks are
extracted — captured from `kernel/json/tape_flat_walk.c` at commit `dcfcb07`,
source sha256 `67375b89f5bffb1998c8f7c3095b92b1af3a93798b493a24c4c9c1de47d58601`,
with clang 21.1.8 and the flags in the fixture's header.  The normalisation from
the captured emission to the committed fixture is
`probes/install/ir/json-tape-validate.strip.tsv` (83 data rows) and
`probes/install/ir/json-tape-validate.rewrites.tsv` (an empty rewrite table).

The lowering is a property of the recorded pass, checked for the whole module by

    python3 probes/install/ir/check-switch-lowering.py flatv.fix.ll flatv.low.ll <out.tsv>

on the captured emission with its one metadata attachment `], !llvm.loop !119` in
block `if.end17` removed (`flatv.fix.ll`; the raw emission is refused as an
unterminated switch there) and the lowered module (`flatv.low.ll`), not the
committed fixture: 32 switches, 0 mismatched, with an exhaustive i8 domain and
representative wider-type domains.  The two
switches in this function are among them: the simple-escape dispatch over all 256
i8 bit patterns and the surrogate-class dispatch over its three classes below
`0xDC00`, at `0xDC00`, and above.

What is proved here:

* `validateCursor_fst`: the cursor companion of `validatePositions` returns the
  model's own verdict, and `readBytes_flatValidateBodyStagedMem`: the staging's
  materialized slot reads back.
* `switchLowering_i8` and `switchLowering_i32`: the two emitted `switch` arm
  tables select the same successors the pinned lowered compare chains select.
* the witness family: the **build-time evaluator**'s `#guard` checks of the model
  and of the pinned body's own run on the seven concrete bodies below (not the
  kernel); and the **kernel-checked** `witness_hyps` (a satisfying instance of the
  refinement statement's hypotheses), `flatValidateBody_stopped_unreachable` for
  the `endp <= q` exit, and the hypotheses' falsifiers.
* `flatValidateBody_entry`, `flatValidateBody_entry_stop` and
  `flatValidateBody_budget_le`: the entry block seats the loop head from the
  caller's staging, the entry's exhausted-list branch returns the accept exit, and the
  loop's remaining budget plus the entry step fits the body's budget.
* `flatValidateBody_refines_of_arms`: the arms obligation implies the
  refinement — the entry seating, the loop's run and the budget lift compose.
  `flatValidateBody_refines` is therefore implied by the **repaired**
  `FlatValidateBodyArmsObligation`, not unconnected, but it is not unconditional.
* `FlatValidateBodyArmHyps` and the repaired `FlatValidateBodyArmsObligation`:
  the old bare obligation was false — at `mem0 = []`, `xp` outside memory,
  `k = 0`, `ps = [0]` the `while.body` load is `none` and the run is `ub`.  The
  bundle supplies the body/list reads, list premises, widths and apartness the
  arms consume.
* The two dead branches the repaired hypotheses exclude:
  `flatValidateBody_while_stop_dead` (the `while.body` stop compare is true at
  every listed position, so its `cleanup134` edge is never taken) and
  `flatValidateBody_not_backslash_dead` (a non-control byte at a listed position
  is the backslash, so `if.end8`'s refusal edge is never taken).  The arm cases
  are to be stated as "not a control byte", never as a byte disequality; the
  branch-death lemmas below are not an arm.
* The loop's exhausted-list exit, proved: `flatValidateBody_cleanup131_continue`
  and `flatValidateBody_cleanup131_exhausted`.  The exit is the `cleanup131`
  transition at `j = ps.length` — `cleanup131` compares the incremented
  cursor with `%nxp` and jumps to `cleanup134`, which returns 1 with the stored
  cursor — not a `while.body` head state: no `ArmHyps` head is at
  `k = ps.length` (the position load would run past the list); the exit is taken
  by the `cleanup131` state after the increment.  `FlatValidateBodyPrefix` is the
  model-cursor invariant that exit carries: the shifted list's verdict is
  unchanged by the entries consumed, and the cursor advanced by exactly those
  entries; it holds at the origin (`FlatValidateBodyPrefix.refl`) and the exit
  derives the accept relation's residue from it at `j = ps.length`.
  `flatValidateBody_cleanup131_exhausted_ge` generalizes the exit to
  `ps.length ≤ j`, which a joined pair can overshoot by one; the `j = ps.length`
  statement is its special case.  The two transition proofs — the specialized one
  here and `_ge` — restate the same opening/cleanup argument (about 180 lines
  each) rather than deriving the `j = ps.length` case from the generalized one,
  because `_ge` is declared later in the file; they are a known drift surface to
  keep in step.
  The concrete tie is `flatValidateBody_cleanup131_inc_tie`: at an entry reached
  from one of the eight simple-escape leaves, the head's cursor is the `%inc`
  value `k + 1` (the `if.end` block's `add`), which is why the single-entry case
  is the `j = k + 1` exit.  The model's one-step law over an accepted simple
  escape is `FlatValidateBodyPrefix.simple_step`, resting on
  `validatePositions_simple_step` and `validateCursor_simple_step`.
* The loop induction, proved: `flatValidateBody_loopRun_of_step` composes a
  per-head arm outcome — a refusal exit or a cleanup head at a cursor past `k`
  and at most one entry beyond the list — with the `cleanup131` continue edge
  and the generalized exhausted exit, by strong induction on `ps.length - k`.
  `FlatValidateBodyLoopRun` is its conclusion; `FlatValidateBodyArmOutcome` is
  the per-head shape the arms will supply.  The dispatcher
  `flatValidateBody_armsObligation_of_steps` is proved; of the six arm facts of
  `FlatValidateBodyArms`, the control field is proved in
  `JsonTapeValidateLoopRun`, and the other five remain, so packing them into
  `FlatValidateBodyArmsObligation` — and the instantiated validator theorem —
  is still open.
* The `\u` chain's `n8u_step` kit cannot step three shapes: its `first` list's
  `n8u_dc_gep8_reg` alternative passes 9 arguments to a 10-argument theorem
  (omitting `off`), `n8u_dc_phi2` 18 to 16, and `n8u_dc_call_hex4` 8 to 7, so a
  register-offset `gep`, a block opening with two `phi`s, and a `flat_hex4` call
  have no macro step yet.  The `\u` chain section header restates this.
* Address computation in this semantics routes through `BitVec.signExtend_eq`,
  which carries `Classical.choice` in a `gep`-executing proof.  A `decide`,
  `simp` or `omega` subterm can also synthesise a classical instance, so each new
  arm pins its observed footprint rather than assuming this carrier: the two
  `cleanup131` transitions, which execute no `gep`, are pinned as observed.

What is stated and not proved here, as named `Prop` definitions rather than
assumptions: `FlatValidateBodyArmsObligation`, whose unproved arm facts are five
of the six fields of `FlatValidateBodyArms` (the control field is proved in
`JsonTapeValidateLoopRun`); `flatValidateBody_armsObligation_of_steps` packs
them into the obligation, and the unconditional instantiated validator theorem
therefore remains unproved.  The callee's contract `flatHex4_refines`
is proved by `flatHex4_refines_proof`.
The lowering tie the refinement rests on, and the exact point where the kernel
stops, are stated in "The lowering tie and the trust boundary" above the
reduction.  The emitted `.ll` is not committed: the build-time evaluator checks
the parsed fixture against the pinned AST and runs the witnesses; the kernel
checks the theorems (including the arm tables against the pinned chains), not
the capture, the normalisation or the pass.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidateIR
import LeanLLVM.JSON.Refinement.JsonTapeValidate
import LeanLLVM.JSON.Refinement.JsonStage2WalkRun
import LeanLLVM.JSON.Refinement.JsonStage2HelperIR
import LeanLLVM.JSON.Refinement.JsonEntrySteps
import LeanLLVM.Refinement.CallsFootprint
import LeanLLVM.Refinement.BlockEval

set_option autoImplicit false

namespace LeanLLVM.Refinement.JsonTapeValidateBodyIR

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonTapeValidateIR
open LeanLLVM.Refinement.JsonScanSpec

/-! ### The cursor

The body's two outputs are the verdict and the list cursor.  `validateCursor` is
the walk's recursion carrying the consumed-entry count beside the verdict, and
`validateCursor_fst` pins its verdict half to `validatePositions`. -/

/-- The walk's two outputs: the verdict, and the number of list entries the walk
consumed — counting the entry a refusal is reported at, and both entries of a
joined surrogate pair.  A stop consumes nothing. -/
def validateCursor (bs : List UInt8) : List Nat → ValidateResult × Nat
  | [] => (.ok, 0)
  | q :: qs =>
      if bs.length ≤ q then (.ok, 0)
      else
        match bs[q]? with
        | none => (.ok, 0)
        | some b =>
            if IsControlB b then (.refuse (.control q), 1)
            else
              match escapeAtCp bs q with
              | none => (.refuse (.badEscape q), 1)
              | some (cp, adv) =>
                  let step := if adv = 12 then 2 else 1
                  if IsSurrogateCp cp then (.refuse (.unpairedSurrogate q), step)
                  else if IsNoncharacter cp then (.refuse (.noncharacter q), step)
                  else
                    let rest := validateCursor bs (if adv = 12 then qs.drop 1 else qs)
                    (rest.1, step + rest.2)
termination_by ps => ps.length
decreasing_by
  by_cases h : adv = 12 <;> simp [h, List.length_drop] <;> omega

/-- The cursor companion's verdict half is `validatePositions`. -/
theorem validateCursor_fst (bs : List UInt8) (ps : List Nat) :
    (validateCursor bs ps).1 = validatePositions bs ps := by
  have main : ∀ n, ∀ ps : List Nat, ps.length = n →
      (validateCursor bs ps).1 = validatePositions bs ps := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro ps hlen
      cases ps with
      | nil => simp [validateCursor, validatePositions]
      | cons q qs =>
        have hqlen : qs.length < n := by
          simp only [List.length_cons] at hlen
          omega
        by_cases hq : bs.length ≤ q
        · simp [validateCursor, validatePositions, hq]
        · cases hb : bs[q]? with
          | none => simp [validateCursor, validatePositions, hq, hb]
          | some b =>
            by_cases hctl : IsControlB b = true
            · simp [validateCursor, validatePositions, hq, hb, hctl]
            · have hctl' : IsControlB b = false := by
                cases h : IsControlB b <;> simp_all
              cases hecp : escapeAtCp bs q with
              | none => simp [validateCursor, validatePositions, hq, hb, hctl', hecp]
              | some p =>
                obtain ⟨cp, adv⟩ := p
                by_cases hsur : IsSurrogateCp cp = true
                · simp [validateCursor, validatePositions, hq, hb, hctl', hecp, hsur]
                · have hsur' : IsSurrogateCp cp = false := by
                    cases h : IsSurrogateCp cp <;> simp_all
                  by_cases hnc : IsNoncharacter cp = true
                  · simp [validateCursor, validatePositions, hq, hb, hctl', hecp,
                      hsur', hnc]
                  · have hnc' : IsNoncharacter cp = false := by
                      cases h : IsNoncharacter cp <;> simp_all
                    by_cases h12 : adv = 12
                    · have hlt : (qs.drop 1).length < n := by
                        rw [List.length_drop]
                        omega
                      simp only [validateCursor, validatePositions, hq, hb, hctl',
                        hecp, hsur', hnc', if_pos h12]
                      exact ih _ hlt _ rfl
                    · simp only [validateCursor, validatePositions, hq, hb, hctl',
                        hecp, hsur', hnc', if_neg h12]
                      exact ih _ hqlen _ rfl
  exact main ps.length ps rfl


/-! ### The staging, the exit relation and the budget

The body's one `alloca` is the four-byte slot `%lo`; the pinned `if.then77`
loads it after a `flat_hex4` call that writes it only on success, so the staging
materializes it.  The exit relation states what the body leaves at the cells a
run may have written, split by the exit it takes. -/

/-- The staging's memory: the caller's memory with the callee's own four-byte
stack slot at the allocator's cursor materialized.  The slot is the body's
`alloca`; its one read (`%25` in `if.then77`) happens after a `flat_hex4` call
that writes it only on success, so a staging that left it absent would be `ub`
on the malformed-second-escape path — a fact about the model's memory
abstraction, not about the body.  Materializing the callee's own region keeps the
statement about the body for every caller memory, and the read's value is
discarded on the failure path (`%or.cond146.not` selects on `%tobool81`). -/
def flatValidateBodyStagedMem (mem : Mem) (next : Nat) : Mem :=
  writeBytes mem next (wordBytes 4 0)

/-- The materialized slot reads back, so the `if.then77` load is defined. -/
theorem readBytes_flatValidateBodyStagedMem (mem : Mem) (next : Nat) :
    readBytes (flatValidateBodyStagedMem mem next) next 4 = some (wordBytes 4 0) := by
  unfold flatValidateBodyStagedMem
  simpa [wordBytes, natToBytes_length] using readBytes_writeBytes_same mem (wordBytes 4 0)

/-- What the body leaves at the staging's addresses, split by the exit it takes.
`ps` is document-absolute; the model's list is `(ps.drop k).map (· - pos0)`; the
refusal's `qb` is the model's body-relative offset and the C stores `qb + pos0`.
Acceptance writes only `*xj`; a refusal writes `*reason`, `*off` and `*xj`.
`UnchangedOutside` names the regions a run may have touched; `mem` is the
caller's memory (the run's entry memory is `flatValidateBodyStagedMem mem next`),
and the four-byte slot at `next` is an allowed region because the staging
materializes it and the joined-pair arm's second `flat_hex4` may rewrite it. -/
inductive FlatValidateBodyExit (mem : Mem) (next : Nat) (bs : List UInt8)
    (ps : List Nat) (pos0 reason off xj : Nat) (k : Nat) : Value → Mem → Prop where
  | accept (M' : Mem)
      (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0) = .ok)
      (hxj : readBytes M' xj 8 = some (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2)))
      (hframe : UnchangedOutside mem M' [(xj, 8), (next, 4)]) :
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k (.int 32 1) M'
  | stopped (M' : Mem) (j q : Nat)
      (hj : ps[j]? = some q) (hge : pos0 + bs.length ≤ q)
      (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0) = .ok)
      (hxj : readBytes M' xj 8 = some (wordBytes 8 j))
      (hframe : UnchangedOutside mem M' [(xj, 8), (next, 4)]) :
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k (.int 32 1) M'
  | control (M' : Mem) (qb : Nat)
      (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0)
        = .refuse (.control qb))
      (hxj : readBytes M' xj 8 = some (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2)))
      (hreason : readBytes M' reason 4 = some (natToBytes 9 4))
      (hoff : readBytes M' off 8 = some (wordBytes 8 (qb + pos0)))
      (hframe : UnchangedOutside mem M'
        [(xj, 8), (reason, 4), (off, 8), (next, 4)]) :
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k (.int 32 0) M'
  | badEscape (M' : Mem) (qb : Nat)
      (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0)
        = .refuse (.badEscape qb))
      (hxj : readBytes M' xj 8 = some (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2)))
      (hreason : readBytes M' reason 4 = some (natToBytes 6 4))
      (hoff : readBytes M' off 8 = some (wordBytes 8 (qb + pos0)))
      (hframe : UnchangedOutside mem M'
        [(xj, 8), (reason, 4), (off, 8), (next, 4)]) :
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k (.int 32 0) M'
  | unpairedSurrogate (M' : Mem) (qb : Nat)
      (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0)
        = .refuse (.unpairedSurrogate qb))
      (hxj : readBytes M' xj 8 = some (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2)))
      (hreason : readBytes M' reason 4 = some (natToBytes 8 4))
      (hoff : readBytes M' off 8 = some (wordBytes 8 (qb + pos0)))
      (hframe : UnchangedOutside mem M'
        [(xj, 8), (reason, 4), (off, 8), (next, 4)]) :
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k (.int 32 0) M'
  | noncharacter (M' : Mem) (qb : Nat)
      (hres : validatePositions bs ((ps.drop k).map fun q => q - pos0)
        = .refuse (.noncharacter qb))
      (hxj : readBytes M' xj 8 = some (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2)))
      (hreason : readBytes M' reason 4 = some (natToBytes 16 4))
      (hoff : readBytes M' off 8 = some (wordBytes 8 (qb + pos0)))
      (hframe : UnchangedOutside mem M'
        [(xj, 8), (reason, 4), (off, 8), (next, 4)]) :
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k (.int 32 0) M'

/-- The loop's budget from the head: per position at most this many control steps
in the body, plus the callee's own run and the two exit blocks. -/
def flatValidateBodyLoopBudget (n : Nat) : Nat := 256 * (n + 2) + 16

/-- The body's budget from the entry: the entry block's own control step plus the
loop's.  The two are separate because the entry step is spent before the head, so
a single shared constant cannot cover it: `1 + 256*((n-k0)+2)+16 ≤ 256*(n+2)+16`
is false at `k0 = 0`. -/
def flatValidateBodyBudget (n : Nat) : Nat := flatValidateBodyLoopBudget n + 1

/-- The per-arm step bound: every pinned arm reaches its next head or its sink
within this many control steps (the longest, the joined pair, is about forty). -/
def flatValidateBodyArmBound : Nat := 64

/-- The `endp <= q` break exit is uninhabited under the list contract: a list
entry at or past the body's end is not an escape position of the body, so the
contract's byte lookup fails exactly there. -/
theorem flatValidateBody_stopped_unreachable {bs : List UInt8} {ps : List Nat}
    {pos0 : Nat}
    (hlist : ∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧
      (b = 0x5C ∨ IsControlB b = true))
    {j q : Nat} (hj : ps[j]? = some q) (hge : pos0 + bs.length ≤ q) : False := by
  obtain ⟨b, hb, -⟩ := hlist q (List.mem_of_getElem? hj)
  have hlen : bs.length ≤ q - pos0 := by omega
  rw [List.getElem?_eq_none_iff.2 hlen] at hb
  cases hb


/-! ### The calls

`flat_hex4` is answered by its contract — the four bytes at `%q`, the value stored
at `%out` only when all four digits are hexadecimal, and the return word — and the
two lifetime markers by `stage2Calls`, which writes nothing. -/

/-- `flat_hex4`'s contract as the `Calls` environment answers it: the four bytes at
`%q` read by `hex4`'s rule, the value stored at `%out` only when all four digits
are hexadecimal, and the return word.  The callee writes nothing on a refusal. -/
def flatHex4Call : Calls :=
  fun callee args mem next =>
    if callee = "flat_hex4" then
      match args with
      | [.ptr q, .ptr out] =>
          match readBytes mem q 4 with
          | some ds =>
              some { ret := .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0)),
                     mem := match hex4 ds 0 with
                            | some v => writeBytes mem out (wordBytes 4 v)
                            | none => mem,
                     next := next }
          | none => none
      | _ => none
    else none

/-- The body's call environment: `flat_hex4` by its contract, the two
`llvm.lifetime` markers by `stage2Calls`, which writes nothing; anything else is
`ub`. -/
def flatValidateCalls : Calls := JsonStage2IR.stage2Calls flatHex4Call

/-! ### The statements

`flatValidateBody_refines` is the body's run against the model, with its staging
and its frame; `FlatValidateBodyArmsObligation` is the loop's remaining step,
stated as its own `Prop` rather than assumed in the refinement.  The two
`flat_hex4` statements are the callee's rule and its run. -/

/-- **The validate-only body's refinement.**  The three staging reads are the
body's bytes at `%p`, the caller's document-absolute position list at `%xp`, and
the cursor word at `%xj`; the staging's memory is the caller's with the callee's
own four-byte region materialized at `next`.  The pinned body, with `flat_hex4`
answered by its contract and the lifetime markers no-ops,
reaches its exit within the stated budget and leaves exactly the verdict, cursor,
reason and offset `validatePositions` names.  The model runs on the shifted list
from the caller's cursor `k0`. -/
def flatValidateBody_refines : Prop :=
  ∀ (mem : Mem) (next : Nat) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 k0 : Nat),
    -- the staging: the body, the list, the cursor word
    readBytes mem p bs.length = some bs →
    readBytes mem xp (4 * ps.length) = some (positionsBytes 4 ps) →
    readBytes mem xj 8 = some (wordBytes 8 k0) →
    -- the list is a body's escape positions, at or after the body's start
    (∀ q ∈ ps, pos0 ≤ q) →
    (∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧ (b = 0x5C ∨ IsControlB b = true)) →
    -- the widths the emitted arithmetic needs
    (∀ q ∈ ps, q < 2 ^ 32) →
    k0 < 2 ^ 64 → pos0 < 2 ^ 64 → pos0 + bs.length < 2 ^ 64 →
    ps.length < 2 ^ 63 → next + 4 < 2 ^ 64 →
    -- the writes do not meet the reads, and do not meet each other
    RegionsApart xj 8 p bs.length →
    RegionsApart xj 8 xp (4 * ps.length) →
    RegionsApart xj 8 reason 4 → RegionsApart xj 8 off 8 →
    RegionsApart xj 8 next 4 →
    RegionsApart reason 4 p bs.length →
    RegionsApart reason 4 xp (4 * ps.length) →
    RegionsApart reason 4 off 8 → RegionsApart reason 4 next 4 →
    RegionsApart off 8 p bs.length →
    RegionsApart off 8 xp (4 * ps.length) → RegionsApart off 8 next 4 →
    RegionsApart next 4 p bs.length →
    RegionsApart next 4 xp (4 * ps.length) →
    ∃ (v : Value) (M' : Mem),
      runFuel flatValidateCalls (flatValidateBodyBudget ps.length) flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off] (flatValidateBodyStagedMem mem next) next) =
        some (.ret (some v) M') ∧
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k0 v M'

/-- The loop's head, at the cursor the `while.body` phi will select.  The phi
selects `%0` from `entry` and `%k.7` from `cleanup131`, so the cursor is carried by
the predecessor pair; `%k.0267` is bound by the phi inside the block and is not
part of the head. -/
def FlatValidateBodyHead (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next : Nat) (sl k : Nat) (s : State) : Prop :=
  s.pc = "while.body" ∧
  s.mem = writeBytes mem0 next (wordBytes 4 sl) ∧
  s.next = next + 4 ∧
  ((s.pre = some "entry" ∧
      lookupName s.env "%0" = some (.int 64 (BitVec.ofNat 64 k))) ∨
   (s.pre = some "cleanup131" ∧
      lookupName s.env "%k.7" = some (.int 64 (BitVec.ofNat 64 k)))) ∧
  lookupName s.env "%add" = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) ∧
  lookupName s.env "%xp" = some (.ptr xp) ∧
  lookupName s.env "%p" = some (.ptr p) ∧
  lookupName s.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) ∧
  lookupName s.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
  lookupName s.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) ∧
  lookupName s.env "%xj" = some (.ptr xj) ∧
  lookupName s.env "%reason" = some (.ptr reason) ∧
  lookupName s.env "%off" = some (.ptr off) ∧
  lookupName s.env "%lo" = some (.ptr next) ∧
  k ≤ ps.length

/-- The reads and bounds the loop's per-arm steps consume.  The head at
`while.body` carries the registers and the staging, but not the caller's bytes:
its first arm loads the cursor word's position from `%xp`, and its control arm
loads the body byte at `%p`.  This bundle states those two reads — the body's
`bs` at `%p` and the caller's `positionsBytes 4 ps` at `%xp` — beside the list
premises, the widths the emitted arithmetic needs and the regions the per-arm
stores must stay clear of.  Without them the obligation is false: at
`mem = []` the `while.body` load is `none`, the step is `.ub`, and no accepting
run exists. -/
def FlatValidateBodyArmHyps (mem : Mem) (next : Nat) (bs : List UInt8)
    (ps : List Nat) (p xp xj reason off pos0 k : Nat) : Prop :=
  readBytes mem p bs.length = some bs ∧
  readBytes mem xp (4 * ps.length) = some (positionsBytes 4 ps) ∧
  (∀ q ∈ ps, pos0 ≤ q) ∧
  (∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧ (b = 0x5C ∨ IsControlB b = true)) ∧
  (∀ q ∈ ps, q < 2 ^ 32) ∧
  k < ps.length ∧
  pos0 < 2 ^ 64 ∧
  pos0 + bs.length < 2 ^ 64 ∧
  ps.length < 2 ^ 63 ∧
  next + 4 < 2 ^ 64 ∧
  RegionsApart xj 8 p bs.length ∧
  RegionsApart xj 8 xp (4 * ps.length) ∧
  RegionsApart xj 8 reason 4 ∧
  RegionsApart xj 8 off 8 ∧
  RegionsApart xj 8 next 4 ∧
  RegionsApart reason 4 p bs.length ∧
  RegionsApart reason 4 xp (4 * ps.length) ∧
  RegionsApart reason 4 off 8 ∧
  RegionsApart reason 4 next 4 ∧
  RegionsApart off 8 p bs.length ∧
  RegionsApart off 8 xp (4 * ps.length) ∧
  RegionsApart off 8 next 4 ∧
  RegionsApart next 4 p bs.length ∧
  RegionsApart next 4 xp (4 * ps.length)

/-- **The remaining obligation, repaired.**  From the head at cursor `k`, under
the arm hypotheses — the body and list reads, the list premises, the widths and
the apartness — the body reaches its exit carrying the model's answer for the list
from `k`, within the remaining budget.

An earlier form of this obligation carried no arm hypotheses and was **false as
stated**: `FlatValidateBodyHead` confines memory to a slot write and gives no
`readBytes` premise for the body at `%p` or the list at `%xp`, while `%xp` is an
arbitrary pointer.  At `mem0 = []`, `xp` outside memory, `k = 0`, `ps = [0]` the
`while.body` load of `positionsBytes` is `none`, the step is `ub`, and the
quantified accepting run does not exist.  `FlatValidateBodyArmHyps` supplies the
missing reads, premises and bounds, so the repaired statement is not the false
bare one.  Its hypotheses are inhabited — the entry witness supplies a head with
the staging, and the refinement's own hypothesis instance supplies the reads —
but **its truth is not proved**: of the arm facts beyond the entry, entry-stop and
simple-escape steps, the control field is proved in `JsonTapeValidateLoopRun` and
the other five are open, so the obligation itself is not proved. -/
def FlatValidateBodyArmsObligation : Prop :=
  ∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next : Nat) (sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    ∃ (v : Value) (M' : Mem),
      runFuel flatValidateCalls (flatValidateBodyLoopBudget (ps.length - k)) flatValidateBodyBody s
        = some (.ret (some v) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k v M'

private theorem step_of (s : State) (name : String) (b : Block) (s' : State)
    (hpc : s.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some b)
    (hbody : denoteCode flatValidateCalls b.instrs s = some s') :
    step flatValidateCalls flatValidateBodyBody s = execTerm s' b.term := by
  simp [step, hpc, hfind, hbody]

private theorem runFuel_jump_succ {calls : Calls} {f : Function} {s e : State}
    (hstep : step calls f s = .jump e) (k : Nat) :
    runFuel calls (k + 1) f s = runFuel calls k f e := by
  simp [runFuel, hstep]

private theorem ult_ofNat64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x < y) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact decide_eq_true h

private theorem icmp_ult_ofNat64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x < y) :
    evalICmp .ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = (1 : BitVec 1) := by
  simp only [evalICmp]
  rw [ult_ofNat64 x y hx hy h]
  rfl

private theorem ofNat64_add (x y : Nat) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat) = BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem icmp_ult_ofNat64_false (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : ¬ x < y) :
    evalICmp .ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = (0 : BitVec 1) := by
  have hult : BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = false := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    exact decide_eq_false h
  simp only [evalICmp]
  rw [hult]
  rfl

/-- The entry step fits beside the loop's budget at every cursor the loop
starts from: the loop's own remaining budget plus the entry's one control step is
within the body's budget. -/
theorem flatValidateBody_budget_le {n k : Nat} (hk : k ≤ n) :
    flatValidateBodyLoopBudget (n - k) + 1 ≤ flatValidateBodyBudget n := by
  unfold flatValidateBodyBudget flatValidateBodyLoopBudget
  omega

/-- **Entry seating.**  The pinned entry block's four instructions and its
conditional jump reach the loop head: the cursor read `%0 = k0`, the added
`%pos0 + %len`, the unsigned compare, and the `while.body` edge with `pre = entry`.
The third conjunct lifts the one-step prefix to every continuation's fuel. -/
theorem flatValidateBody_entry
    (mem : Mem) (next : Nat) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 k0 : Nat)
    (hxj : readBytes mem xj 8 = some (wordBytes 8 k0))
    (hk0 : k0 < 2 ^ 64)
    (hps : ps.length < 2 ^ 63)
    (hxjnext : RegionsApart xj 8 next 4)
    (hk : k0 < ps.length) :
    ∃ s' : State,
      step flatValidateCalls flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off]
          (flatValidateBodyStagedMem mem next) next) = .jump s' ∧
      FlatValidateBodyHead mem bs ps p xp xj reason off pos0 next 0 k0 s' ∧
      (∀ k, runFuel flatValidateCalls (k + 1) flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off]
          (flatValidateBodyStagedMem mem next) next) =
        runFuel flatValidateCalls k flatValidateBodyBody s') := by
  have hread : readBytes (flatValidateBodyStagedMem mem next) xj 8 = some (wordBytes 8 k0) := by
    unfold flatValidateBodyStagedMem
    rcases hxjnext with h | h
    · rw [readBytes_writeBytes_below mem (wordBytes 4 0) 8 xj next h]
      exact hxj
    · rw [JsonEntrySteps.readBytes_writeBytes_above mem (wordBytes 4 0) 8 xj next
        (by simpa [wordBytes, natToBytes_length] using h)]
      exact hxj
  have hload : loadValue (flatValidateBodyStagedMem mem next) (.int 64) xj
      = some (.int 64 (BitVec.ofNat 64 k0)) := by
    have hl := JsonEntrySteps.loadValue_i64 (flatValidateBodyStagedMem mem next) xj
      (BitVec.ofNat 64 k0) ?_
    · exact hl
    · rw [JsonEntrySteps.toNat_ofNat64 k0 hk0]
      exact hread
  let st : State := stagedState flatValidateBodyBody
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off]
          (flatValidateBodyStagedMem mem next) next
  have hstenv : st.env = [("%p", .ptr p), ("%len", .int 64 (BitVec.ofNat 64 bs.length)),
      ("%xp", .ptr xp), ("%xj", .ptr xj),
      ("%nxp", .int 64 (BitVec.ofNat 64 ps.length)),
      ("%pos0", .int 64 (BitVec.ofNat 64 pos0)),
      ("%reason", .ptr reason), ("%off", .ptr off)] := rfl
  have hstpc : st.pc = "entry" := rfl
  have hstnext : st.next = next := rfl
  have hstmem : st.mem = flatValidateBodyStagedMem mem next := rfl
  have hstpre : st.pre = none := rfl
  let v0 : Value := .int 64 (BitVec.ofNat 64 k0)
  let vadd : Value := .int 64 (BitVec.ofNat 64 (pos0 + bs.length))
  let vcmp : Value := .int 1 (evalICmp .ult (BitVec.ofNat 64 k0) (BitVec.ofNat 64 ps.length))
  let s1 : State := { st with env := ("%lo", .ptr st.next) :: st.env,
                              next := st.next + (Ty.int 32).sizeBytes }
  let s2 : State := s1.bind "%0" v0
  let s3 : State := s2.bind "%add" vadd
  let s4 : State := s3.bind "%cmp266" vcmp
  let s' : State := { s4 with pc := "while.body", pre := some "entry" }
  have h1 : evalInstr flatValidateCalls st (.alloca "%lo" (Ty.int 32) 0) = some s1 := rfl
  have hlookXj : lookupName s1.env "%xj" = some (.ptr xj) := by
    simp only [s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopXj : evalOperand s1 (.reg "%xj") = some (.ptr xj) := by
    simp [evalOperand, hlookXj]
  have hload' : loadValue s1.mem (.int 64) xj = some v0 := by
    simpa only [s1, hstmem, v0] using hload
  have h2 : evalInstr flatValidateCalls s1 (.load "%0" (Ty.int 64) (.reg "%xj")) = some s2 := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_load hopXj hload']
  have hlkPos0 : lookupName s2.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    simp only [s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopPos0 : evalOperand s2 (.reg "%pos0") = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    simp [evalOperand, hlkPos0]
  have hlkLen : lookupName s2.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopLen : evalOperand s2 (.reg "%len")
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp [evalOperand, hlkLen]
  have hr : evalBinopNat .add 64 (BitVec.ofNat 64 pos0).toNat
      (BitVec.ofNat 64 bs.length).toNat
      = some ((BitVec.ofNat 64 pos0 + BitVec.ofNat 64 bs.length).toNat) := by
    simp [evalBinopNat, evalBinop]
  have h3 : evalInstr flatValidateCalls s2
      (.binop "%add" .add 64 (.reg "%pos0") (.reg "%len")) = some s3 := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_binop hopPos0 hopLen hr]
    simp only [s3, State.bind, vadd, ofNat64_add]
  have hlk0 : lookupName s3.env "%0" = some v0 := by
    simp only [s3, s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hop0 : evalOperand s3 (.reg "%0") = some v0 := by
    simp [evalOperand, hlk0]
  have hlkNxp : lookupName s3.env "%nxp"
      = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    simp only [s3, s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopNxp : evalOperand s3 (.reg "%nxp")
      = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    simp [evalOperand, hlkNxp]
  have h4 : evalInstr flatValidateCalls s3
      (.icmp "%cmp266" .ult 64 (.reg "%0") (.reg "%nxp")) = some s4 := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp hop0 hopNxp]
  have hlkCmp : lookupName s4.env "%cmp266" = some vcmp := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkAdd4 : lookupName s4.env "%add" = some vadd := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlk0_4 : lookupName s4.env "%0" = some v0 := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkXp4 : lookupName s4.env "%xp" = some (.ptr xp) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkP4 : lookupName s4.env "%p" = some (.ptr p) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkPos4 : lookupName s4.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkLen4 : lookupName s4.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkNxp4 : lookupName s4.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkXj4 : lookupName s4.env "%xj" = some (.ptr xj) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkReason4 : lookupName s4.env "%reason" = some (.ptr reason) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkOff4 : lookupName s4.env "%off" = some (.ptr off) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkLo4 : lookupName s4.env "%lo" = some (.ptr next) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hcode : denoteCode flatValidateCalls flatValidateBodyEntryInstrs st = some s4 := by
    rw [show flatValidateBodyEntryInstrs =
        Instr.alloca "%lo" (Ty.int 32) 0 ::
        Instr.load "%0" (Ty.int 64) (.reg "%xj") ::
        Instr.binop "%add" .add 64 (.reg "%pos0") (.reg "%len") ::
        [Instr.icmp "%cmp266" .ult 64 (.reg "%0") (.reg "%nxp")] from rfl]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h1,
        JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h2,
        JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h3,
        JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h4]
    rfl
  have hfind := JsonTapeValidateIR.flatValidateBody_findBlock_entry
  have hstep : step flatValidateCalls flatValidateBodyBody st = .jump s' := by
    rw [step_of st "entry"
      ⟨"entry", flatValidateBodyEntryInstrs,
        Term.condbr (Operand.reg "%cmp266") "while.body" "cleanup134"⟩ s4 rfl hfind hcode]
    have hlook : evalOperand s4 (.reg "%cmp266") = some vcmp := by
      simp [evalOperand, hlkCmp]
    have hbit : evalICmp .ult (BitVec.ofNat 64 k0) (BitVec.ofNat 64 ps.length) = (1 : BitVec 1) :=
      icmp_ult_ofNat64 k0 ps.length hk0 (lt_trans hps (by decide)) hk
    have hv : vcmp = .int 1 (1 : BitVec 1) := by
      simp [vcmp, hbit]
    simp only [execTerm]
    rw [hlook, hv]
    rfl
  refine ⟨s', hstep, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, Or.inl ⟨rfl, hlk0_4⟩, hlkAdd4, hlkXp4, hlkP4, hlkPos4,
      hlkLen4, hlkNxp4, hlkXj4, hlkReason4, hlkOff4, hlkLo4, Nat.le_of_lt hk⟩
    · simp [s', s4, s3, s2, s1, hstmem, State.bind, flatValidateBodyStagedMem]
    · simp [s', s4, s3, s2, s1, hstnext, State.bind]
      rfl
  · intro k
    exact runFuel_jump_succ hstep k

/-- **The stop branch's exit.**  When the script's position list is exhausted at
the caller's cursor (`ps.length ≤ k0`), the entry block jumps to `cleanup134`; its
two `phi`s select `%0` and `1` from `entry`, the i64 store writes the cursor word
at `%xj`, and the body returns `1`.  The exit is the model's accept, with the
stored cursor and the frame over the cursor and the staged slot. -/
theorem flatValidateBody_entry_stop
    (mem : Mem) (next : Nat) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 k0 : Nat)
    (hxj : readBytes mem xj 8 = some (wordBytes 8 k0))
    (hk0 : k0 < 2 ^ 64)
    (hps : ps.length < 2 ^ 63)
    (hxjnext : RegionsApart xj 8 next 4)
    (hle : ps.length ≤ k0) :
    ∃ M' : Mem,
      runFuel flatValidateCalls (flatValidateBodyBudget ps.length) flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off]
          (flatValidateBodyStagedMem mem next) next) =
        some (.ret (some (.int 32 1)) M') ∧
      M' = writeBytes (flatValidateBodyStagedMem mem next) xj (wordBytes 8 k0) ∧
      FlatValidateBodyExit mem next bs ps pos0 reason off xj k0 (.int 32 1) M' := by
  have hread : readBytes (flatValidateBodyStagedMem mem next) xj 8 = some (wordBytes 8 k0) := by
    unfold flatValidateBodyStagedMem
    rcases hxjnext with h | h
    · rw [readBytes_writeBytes_below mem (wordBytes 4 0) 8 xj next h]
      exact hxj
    · rw [JsonEntrySteps.readBytes_writeBytes_above mem (wordBytes 4 0) 8 xj next
        (by simpa [wordBytes, natToBytes_length] using h)]
      exact hxj
  have hload : loadValue (flatValidateBodyStagedMem mem next) (.int 64) xj
      = some (.int 64 (BitVec.ofNat 64 k0)) := by
    have hl := JsonEntrySteps.loadValue_i64 (flatValidateBodyStagedMem mem next) xj
      (BitVec.ofNat 64 k0) ?_
    · exact hl
    · rw [JsonEntrySteps.toNat_ofNat64 k0 hk0]
      exact hread
  let st : State := stagedState flatValidateBodyBody
          [.ptr p, .int 64 (BitVec.ofNat 64 bs.length), .ptr xp, .ptr xj,
           .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
           .ptr reason, .ptr off]
          (flatValidateBodyStagedMem mem next) next
  have hstenv : st.env = [("%p", .ptr p), ("%len", .int 64 (BitVec.ofNat 64 bs.length)),
      ("%xp", .ptr xp), ("%xj", .ptr xj),
      ("%nxp", .int 64 (BitVec.ofNat 64 ps.length)),
      ("%pos0", .int 64 (BitVec.ofNat 64 pos0)),
      ("%reason", .ptr reason), ("%off", .ptr off)] := rfl
  have hstpc : st.pc = "entry" := rfl
  have hstnext : st.next = next := rfl
  have hstmem : st.mem = flatValidateBodyStagedMem mem next := rfl
  have hstpre : st.pre = none := rfl
  let v0 : Value := .int 64 (BitVec.ofNat 64 k0)
  let vadd : Value := .int 64 (BitVec.ofNat 64 (pos0 + bs.length))
  let vcmp : Value := .int 1 (evalICmp .ult (BitVec.ofNat 64 k0) (BitVec.ofNat 64 ps.length))
  let s1 : State := { st with env := ("%lo", .ptr st.next) :: st.env,
                              next := st.next + (Ty.int 32).sizeBytes }
  let s2 : State := s1.bind "%0" v0
  let s3 : State := s2.bind "%add" vadd
  let s4 : State := s3.bind "%cmp266" vcmp
  have h1 : evalInstr flatValidateCalls st (.alloca "%lo" (Ty.int 32) 0) = some s1 := rfl
  have hlookXj : lookupName s1.env "%xj" = some (.ptr xj) := by
    simp only [s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopXj : evalOperand s1 (.reg "%xj") = some (.ptr xj) := by
    simp [evalOperand, hlookXj]
  have hload' : loadValue s1.mem (.int 64) xj = some v0 := by
    simpa only [s1, hstmem, v0] using hload
  have h2 : evalInstr flatValidateCalls s1 (.load "%0" (Ty.int 64) (.reg "%xj")) = some s2 := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_load hopXj hload']
  have hlkPos0 : lookupName s2.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    simp only [s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopPos0 : evalOperand s2 (.reg "%pos0") = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    simp [evalOperand, hlkPos0]
  have hlkLen : lookupName s2.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopLen : evalOperand s2 (.reg "%len")
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp [evalOperand, hlkLen]
  have hr : evalBinopNat .add 64 (BitVec.ofNat 64 pos0).toNat
      (BitVec.ofNat 64 bs.length).toNat
      = some ((BitVec.ofNat 64 pos0 + BitVec.ofNat 64 bs.length).toNat) := by
    simp [evalBinopNat, evalBinop]
  have h3 : evalInstr flatValidateCalls s2
      (.binop "%add" .add 64 (.reg "%pos0") (.reg "%len")) = some s3 := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_binop hopPos0 hopLen hr]
    simp only [s3, State.bind, vadd, ofNat64_add]
  have hlk0 : lookupName s3.env "%0" = some v0 := by
    simp only [s3, s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hop0 : evalOperand s3 (.reg "%0") = some v0 := by
    simp [evalOperand, hlk0]
  have hlkNxp : lookupName s3.env "%nxp"
      = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    simp only [s3, s2, s1, hstenv, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopNxp : evalOperand s3 (.reg "%nxp")
      = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    simp [evalOperand, hlkNxp]
  have h4 : evalInstr flatValidateCalls s3
      (.icmp "%cmp266" .ult 64 (.reg "%0") (.reg "%nxp")) = some s4 := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp hop0 hopNxp]
  have hlkCmp : lookupName s4.env "%cmp266" = some vcmp := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkAdd4 : lookupName s4.env "%add" = some vadd := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlk0_4 : lookupName s4.env "%0" = some v0 := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkXp4 : lookupName s4.env "%xp" = some (.ptr xp) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkP4 : lookupName s4.env "%p" = some (.ptr p) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkPos4 : lookupName s4.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkLen4 : lookupName s4.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkNxp4 : lookupName s4.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkXj4 : lookupName s4.env "%xj" = some (.ptr xj) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkReason4 : lookupName s4.env "%reason" = some (.ptr reason) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkOff4 : lookupName s4.env "%off" = some (.ptr off) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hlkLo4 : lookupName s4.env "%lo" = some (.ptr next) := by
    simp only [s4, s3, s2, s1, hstenv, hstnext, State.bind]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hcode : denoteCode flatValidateCalls flatValidateBodyEntryInstrs st = some s4 := by
    rw [show flatValidateBodyEntryInstrs =
        Instr.alloca "%lo" (Ty.int 32) 0 ::
        Instr.load "%0" (Ty.int 64) (.reg "%xj") ::
        Instr.binop "%add" .add 64 (.reg "%pos0") (.reg "%len") ::
        [Instr.icmp "%cmp266" .ult 64 (.reg "%0") (.reg "%nxp")] from rfl]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h1,
        JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h2,
        JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h3,
        JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ h4]
    rfl
  have hfind := JsonTapeValidateIR.flatValidateBody_findBlock_entry
  let s5 : State := { s4 with pc := "cleanup134", pre := some "entry" }
  have hstep1 : step flatValidateCalls flatValidateBodyBody st = .jump s5 := by
    rw [step_of st "entry"
      ⟨"entry", flatValidateBodyEntryInstrs,
        Term.condbr (Operand.reg "%cmp266") "while.body" "cleanup134"⟩ s4 rfl hfind hcode]
    have hlook : evalOperand s4 (.reg "%cmp266") = some vcmp := by
      simp [evalOperand, hlkCmp]
    have hbit0 : evalICmp .ult (BitVec.ofNat 64 k0) (BitVec.ofNat 64 ps.length)
        = (0 : BitVec 1) :=
      icmp_ult_ofNat64_false k0 ps.length hk0 (lt_trans hps (by decide))
        (Nat.not_lt.mpr hle)
    have hv : vcmp = .int 1 (0 : BitVec 1) := by
      simp [vcmp, hbit0]
    simp only [execTerm]
    rw [hlook, hv]
    rfl
  let pd : List (String × Value) :=
    [("%inc.lcssa288.sink", v0), ("%retval.7", .int 32 (1 : BitVec 32))]
  let s6 : State := s5.bindAll pd
  let M' : Mem := writeBytes (flatValidateBodyStagedMem mem next) xj (wordBytes 8 k0)
  let s7 : State := { s6 with mem := M' }
  have hop0_5 : evalOperand s5 (.reg "%0") = some v0 := by
    have h : lookupName s5.env "%0" = some v0 := by simpa [s5] using hlk0_4
    simp [evalOperand, h]
  have hsel1 : phiSelect s5
      [("entry", Operand.reg "%0"),
       ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
       ("while.body", Operand.reg "%k.0267"),
       ("cleanup131", Operand.reg "%k.7")] = some v0 := by
    simp [phiSelect, phiIncoming, s5, hop0_5]
  have hsel2 : phiSelect s5
      [("entry", Operand.imm (Const.int 32 0x00000001#32)),
       ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
       ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
       ("while.body", Operand.imm (Const.int 32 0x00000001#32))] = some (.int 32 (1 : BitVec 32)) := by
    simp [phiSelect, phiIncoming, s5, evalOperand, Const.toValue]
  have hInc : lookupName s6.env "%inc.lcssa288.sink" = some v0 := by
    simp only [s6, s5, pd, State.bindAll, State.bind, s4, s3, s2, s1, hstenv, hstnext]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopInc : evalOperand s6 (.reg "%inc.lcssa288.sink") = some v0 := by
    simp [evalOperand, hInc]
  have hXj6 : lookupName s6.env "%xj" = some (.ptr xj) := by
    simp only [s6, s5, pd, State.bindAll, State.bind, s4, s3, s2, s1, hstenv, hstnext]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hopXj6 : evalOperand s6 (.reg "%xj") = some (.ptr xj) := by
    simp [evalOperand, hXj6]
  have hs : storeValue s6 (.int 64) v0 xj = some s7 := by
    simp only [storeValue, v0, s7, M', JsonEntrySteps.toNat_ofNat64 k0 hk0,
      Nat.reduceAdd, Nat.reduceDiv, wordBytes]
    simp [s6, s5, s4, s3, s2, s1, pd, State.bindAll, State.bind, st, stagedState,
      flatValidateBodyStagedMem]
  have hstoreEval : evalInstr flatValidateCalls s6
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s7 :=
    LeanLLVM.Refinement.BlockSemantics.evalInstr_store hopInc hopXj6 hs
  have hstoreEval' : evalInstr flatValidateCalls
      ((s5.bind "%inc.lcssa288.sink" v0).bind "%retval.7" (.int 32 (1 : BitVec 32)))
      (Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s7 := by
    simpa [s6, pd, State.bindAll] using hstoreEval
  have hcode2 : denoteCode flatValidateCalls flatValidateBodyCleanup134Instrs s5 = some s7 := by
    rw [show flatValidateBodyCleanup134Instrs =
        Instr.phi "%inc.lcssa288.sink" (Ty.int 64)
          [("entry", Operand.reg "%0"),
           ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
           ("while.body", Operand.reg "%k.0267"),
           ("cleanup131", Operand.reg "%k.7")] ::
        Instr.phi "%retval.7" (Ty.int 32)
          [("entry", Operand.imm (Const.int 32 0x00000001#32)),
           ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
           ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
           ("while.body", Operand.imm (Const.int 32 0x00000001#32))] ::
        [Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")] from rfl]
    simp only [denoteCode, denoteRun, hsel1, hsel2, hstoreEval', List.nil_append,
      List.cons_append, State.bindAll]
  have hfind134 := JsonTapeValidateIR.flatValidateBody_findBlock_cleanup134
  have hstep2 : step flatValidateCalls flatValidateBodyBody s5 = .ret (some (.int 32 1)) s7 := by
    rw [step_of s5 "cleanup134"
      ⟨"cleanup134", flatValidateBodyCleanup134Instrs,
        Term.ret (Ty.int 32) (some (Operand.reg "%retval.7"))⟩ s7 rfl hfind134 hcode2]
    have hRet : lookupName s7.env "%retval.7" = some (.int 32 (1 : BitVec 32)) := by
      simp only [s7, s6, s5, pd, State.bindAll, State.bind, s4, s3, s2, s1, hstenv, hstnext]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]
    have hret : evalOperand s7 (.reg "%retval.7") = some (.int 32 (1 : BitVec 32)) := by
      simp [evalOperand, hRet]
    simp only [execTerm]
    rw [hret]
  have hr2 : runFuel flatValidateCalls 2 flatValidateBodyBody st = some (.ret (some (.int 32 1)) M') := by
    simp only [runFuel, hstep1, hstep2, s7]
  have hbudget : 2 ≤ flatValidateBodyBudget ps.length := by
    unfold flatValidateBodyBudget flatValidateBodyLoopBudget
    omega
  refine ⟨M', runFuel_mono_le hbudget hr2, rfl, ?_⟩
  refine FlatValidateBodyExit.accept M' ?_ ?_ ?_
  · simp [validatePositions, List.drop_eq_nil_of_le hle]
  · have h := readBytes_writeBytes_same (flatValidateBodyStagedMem mem next) (wordBytes 8 k0) (addr := xj)
    simpa [M', validateCursor, List.drop_eq_nil_of_le hle, wordBytes, natToBytes_length]
      using h
  · unfold M'
    have hstage : UnchangedOutside mem (writeBytes mem next (wordBytes 4 0))
        [(xj, 8), (next, 4)] :=
      UnchangedOutside.write_le (w := 4) (UnchangedOutside.refl' mem _)
        ⟨(next, 4), by simp, Nat.le_refl next,
          by simp [wordBytes, natToBytes_length]⟩
        (bs := wordBytes 4 0) (by simp [wordBytes, natToBytes_length])
    rw [flatValidateBodyStagedMem]
    exact UnchangedOutside.write_le (w := 8) hstage
      ⟨(xj, 8), by simp, Nat.le_refl xj,
        by simp [wordBytes, natToBytes_length]⟩
      (bs := wordBytes 8 k0) (by simp [wordBytes, natToBytes_length])

/-! ### The dead branches and the exhausted-list exit

Two branches the pinned blocks can take are excluded by the repaired hypotheses,
and the exit the body reaches when the list is exhausted is the `cleanup131`
compare's false edge into `cleanup134`, not a `while.body` head.
`FlatValidateBodyPrefix` is the model-cursor invariant that exit needs: the
shifted list's verdict is unchanged by the entries the body consumed, and the
cursor advanced by exactly those entries. -/

/-- **The `while.body` stop branch is dead.**  A listed position is a byte inside
the body, so the `%cmp1.not` compare of `%add = %pos0 + %len` against the loaded
position is true at every entry of the list: the `cleanup134` edge out of
`while.body` is never taken under the list contract. -/
theorem flatValidateBody_while_stop_dead
    {bs : List UInt8} {ps : List Nat} {pos0 k q : Nat}
    (hq : ps[k]? = some q)
    (hlist : ∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧
      (b = 0x5C ∨ IsControlB b = true))
    (hwidth : q < 2 ^ 32) (hbound : pos0 + bs.length < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 q) (BitVec.ofNat 64 (pos0 + bs.length)) = true := by
  have hmem : q ∈ ps := List.mem_of_getElem? hq
  obtain ⟨b, hb, -⟩ := hlist q hmem
  have hlt : q - pos0 < bs.length := lt_length_of_getElem?_eq_some hb
  have hq64 : q < 2 ^ 64 := by omega
  exact ult_ofNat64 q (pos0 + bs.length) hq64 hbound (by omega)

/-- **The not-a-backslash refusal branch is dead.**  The list contract's byte at a
listed position is the backslash or a control byte; a byte there that is not a
control byte is therefore the backslash, so `if.end8`'s refusal edge out of the
non-control case is never taken.  The simple-escape arm,
`flatValidateBody_arm_simple`, states its byte case as "not a control byte", never
as a byte disequality. -/
theorem flatValidateBody_not_backslash_dead
    {bs : List UInt8} {ps : List Nat} {pos0 q : Nat} {c : UInt8}
    (hq : q ∈ ps)
    (hlist : ∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧
      (b = 0x5C ∨ IsControlB b = true))
    (hb : bs[q - pos0]? = some c) (hctl : IsControlB c = false) :
    c = 0x5C := by
  obtain ⟨b, hb', hcase⟩ := hlist q hq
  rw [hb] at hb'
  have hcb : c = b := Option.some.inj hb'
  subst hcb
  rcases hcase with h | h
  · exact h
  · rw [h] at hctl
    exact Bool.noConfusion hctl

/-- **The model-cursor invariant carried by an accepted step.**  From the original
cursor `k0` the shifted list's verdict is the verdict from `k` — the entries the
body consumed neither changed it nor left part of it behind — and the cursor has
advanced by exactly `k - k0` plus the residual cursor.  `refl` holds it at the
origin, and each accepting arm's model law advances `k` by the entries the body
consumed, which is what makes it the induction's invariant. -/
def FlatValidateBodyPrefix (bs : List UInt8) (ps : List Nat) (pos0 k0 k : Nat) : Prop :=
  k0 ≤ k ∧
  validatePositions bs ((ps.drop k0).map fun q => q - pos0) =
    validatePositions bs ((ps.drop k).map fun q => q - pos0) ∧
  (validateCursor bs ((ps.drop k0).map fun q => q - pos0)).2 =
    (k - k0) + (validateCursor bs ((ps.drop k).map fun q => q - pos0)).2

/-- The `cleanup131` block's entry: the cursor word `%k.7` is the phi's selection
from the predecessor pair (`%inc` from the eight simple-escape leaves and
`NodeBlock21`, `%k.3` from `if.end106`), and every register the block and the
exhausted-list exit read is bound. -/
def FlatValidateBodyCleanupHead (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next : Nat) (sl j : Nat) (s : State) : Prop :=
  s.pc = "cleanup131" ∧
  s.mem = writeBytes mem0 next (wordBytes 4 sl) ∧ s.next = next + 4 ∧
  ((s.pre = some "if.end106" ∧ lookupName s.env "%k.3" = some (.int 64 (BitVec.ofNat 64 j))) ∨
   ((∃ p ∈ (["LeafBlock", "LeafBlock1", "LeafBlock3", "LeafBlock5", "LeafBlock11",
             "LeafBlock13", "LeafBlock17", "NodeBlock21"] : List String), s.pre = some p) ∧
    lookupName s.env "%inc" = some (.int 64 (BitVec.ofNat 64 j)))) ∧
  lookupName s.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) ∧
  lookupName s.env "%xj" = some (.ptr xj) ∧ lookupName s.env "%p" = some (.ptr p) ∧
  lookupName s.env "%xp" = some (.ptr xp) ∧
  lookupName s.env "%reason" = some (.ptr reason) ∧
  lookupName s.env "%off" = some (.ptr off) ∧
  lookupName s.env "%lo" = some (.ptr next) ∧
  lookupName s.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) ∧
  lookupName s.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
  lookupName s.env "%add" = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length)))

/-- The prefix holds at the origin. -/
theorem FlatValidateBodyPrefix.refl (bs : List UInt8) (ps : List Nat) (pos0 k : Nat) :
    FlatValidateBodyPrefix bs ps pos0 k k := by
  refine ⟨Nat.le_refl k, rfl, ?_⟩
  simp

/-- The `cleanup131` phi's incoming list, named so the dead-branch and exit proofs
can state which predecessor supplies the cursor. -/
private def cleanup131Incoming : List (String × Operand) :=
  [("LeafBlock", Operand.reg "%inc"), ("LeafBlock1", Operand.reg "%inc"),
   ("LeafBlock3", Operand.reg "%inc"), ("LeafBlock5", Operand.reg "%inc"),
   ("LeafBlock11", Operand.reg "%inc"), ("LeafBlock13", Operand.reg "%inc"),
   ("LeafBlock17", Operand.reg "%inc"), ("NodeBlock21", Operand.reg "%inc"),
   ("if.end106", Operand.reg "%k.3")]

private theorem flatValidateBodyCleanup131Instrs_eq :
    flatValidateBodyCleanup131Instrs =
      [Instr.phi "%k.7" (Ty.int 64) cleanup131Incoming,
       Instr.icmp "%cmp" .ult 64 (Operand.reg "%k.7") (Operand.reg "%nxp")] := rfl

private theorem cleanup131Incoming_sink :
    phiIncoming "if.end106" cleanup131Incoming = some (Operand.reg "%k.3") := by
  decide

private theorem cleanup131Incoming_inc {L : String}
    (hL : L ∈ (["LeafBlock", "LeafBlock1", "LeafBlock3", "LeafBlock5", "LeafBlock11",
      "LeafBlock13", "LeafBlock17", "NodeBlock21"] : List String)) :
    phiIncoming L cleanup131Incoming = some (Operand.reg "%inc") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The `cleanup131` continue edge.**  Under `j < ps.length` the block's compare
is true and the edge enters `while.body` with the phi's cursor bound and the
predecessor `cleanup131`; the one-step prefix lifts to every continuation's fuel.
The width hypothesis is the one the emitted `icmp` needs: both positions must be
below `2 ^ 64` for the compare to see the natural order. -/
theorem flatValidateBody_cleanup131_continue
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl j : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s)
    (hps : ps.length < 2 ^ 63)
    (hj : j < ps.length) :
    ∃ s', (∀ k', runFuel flatValidateCalls (1 + k') flatValidateBodyBody s
        = runFuel flatValidateCalls k' flatValidateBodyBody s') ∧
      FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl j s' := by
  obtain ⟨hpc, hmem, hnext, hdisj, hnxp, hxjv, hpv, hxpv, hreasonv, hoffv, hlov,
    hpos0v, hlenv, haddv⟩ := h
  have hsel : phiSelect s cleanup131Incoming = some (.int 64 (BitVec.ofNat 64 j)) := by
    rcases hdisj with ⟨hp, hv⟩ | ⟨⟨L, hL, hp⟩, hv⟩
    · refine phiSelect_eq hp cleanup131Incoming_sink ?_
      exact LeanLLVM.evalOperand_reg_of hv
    · refine phiSelect_eq hp (cleanup131Incoming_inc hL) ?_
      exact LeanLLVM.evalOperand_reg_of hv
  have hcmp : evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)
      = (1 : BitVec 1) :=
    icmp_ult_ofNat64 j ps.length (by omega) (by omega) hj
  let s1 : State := s.bind "%k.7" (.int 64 (BitVec.ofNat 64 j))
  let s2 : State := s1.bind "%cmp"
    (.int 1 (evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)))
  let s' : State := { s2 with pc := "while.body", pre := some "cleanup131" }
  have hcode : denoteCode flatValidateCalls flatValidateBodyCleanup131Instrs s = some s2 := by
    rw [flatValidateBodyCleanup131Instrs_eq]
    simp only [denoteCode, denoteRun, hsel, List.nil_append, State.bindAll]
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (x := BitVec.ofNat 64 j) (y := BitVec.ofNat 64 ps.length)
      (ha := by simp [evalOperand, State.bind])
      (hb := by
        have hb : lookupName s1.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
          simp only [s1, State.bind]
          rw [lookupName_cons_ne _ _ (by decide)]
          exact hnxp
        exact LeanLLVM.evalOperand_reg_of hb)]
  have hstep : step flatValidateCalls flatValidateBodyBody s = .jump s' := by
    rw [step_of s "cleanup131"
      ⟨"cleanup131", flatValidateBodyCleanup131Instrs,
        Term.condbr (Operand.reg "%cmp") "while.body" "cleanup134"⟩ s2 hpc
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup131 hcode]
    have hlook : evalOperand s2 (.reg "%cmp") = some (.int 1 (1 : BitVec 1)) := by
      simp [evalOperand, s2, s1, State.bind, hcmp]
    have hpc2 : s2.pc = "cleanup131" := by simp [s2, s1, State.bind, hpc]
    simp only [execTerm]
    rw [hlook]
    simp [s', hpc2]
  have hlook (n : String) (hn1 : "%cmp" ≠ n) (hn2 : "%k.7" ≠ n) :
      lookupName s'.env n = lookupName s.env n := by
    simp only [s', s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ hn1, lookupName_cons_ne _ _ hn2]
  refine ⟨s', ?_, ?_⟩
  · intro k'
    rw [show 1 + k' = k' + 1 from by omega]
    exact runFuel_jump_succ hstep k'
  · refine ⟨rfl, ?_, ?_, Or.inr ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      Nat.le_of_lt hj⟩
    · exact hmem
    · exact hnext
    · simp only [s', s2, s1, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
    · rw [hlook "%add" (by decide) (by decide)]; exact haddv
    · rw [hlook "%xp" (by decide) (by decide)]; exact hxpv
    · rw [hlook "%p" (by decide) (by decide)]; exact hpv
    · rw [hlook "%pos0" (by decide) (by decide)]; exact hpos0v
    · rw [hlook "%len" (by decide) (by decide)]; exact hlenv
    · rw [hlook "%nxp" (by decide) (by decide)]; exact hnxp
    · rw [hlook "%xj" (by decide) (by decide)]; exact hxjv
    · rw [hlook "%reason" (by decide) (by decide)]; exact hreasonv
    · rw [hlook "%off" (by decide) (by decide)]; exact hoffv
    · rw [hlook "%lo" (by decide) (by decide)]; exact hlov

/-- **The exhausted-list exit.**  At `%k.7 = ps.length` the `cleanup131` compare is
false and its edge enters `cleanup134`, whose two phis select the cursor and `1`,
whose store writes the cursor word at `%xj`, and whose `ret` returns `1`.  The
accept exit's residue is the prefix: the model's verdict from the original cursor
`k0` is the (empty-list) verdict at `j`, and the cursor has advanced by exactly
`j - k0`.  The width hypothesis makes the stored `ofNat 64 j` read back as `j`. -/
theorem flatValidateBody_cleanup131_exhausted
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl j k0 : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s)
    (hps : ps.length < 2 ^ 63)
    (hj : j = ps.length) (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 j) :
    ∃ M', runFuel flatValidateCalls 2 flatValidateBodyBody s
        = some (.ret (some (.int 32 1)) M') ∧
      M' = writeBytes s.mem xj (wordBytes 8 j) ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 (.int 32 1) M' := by
  obtain ⟨hpc, hmem, hnext, hdisj, hnxp, hxjv, hpv, hxpv, hreasonv, hoffv, hlov,
    hpos0v, hlenv, haddv⟩ := h
  have hj64 : j < 2 ^ 64 := by omega
  have hsel : phiSelect s cleanup131Incoming = some (.int 64 (BitVec.ofNat 64 j)) := by
    rcases hdisj with ⟨hp, hv⟩ | ⟨⟨L, hL, hp⟩, hv⟩
    · refine phiSelect_eq hp cleanup131Incoming_sink ?_
      exact LeanLLVM.evalOperand_reg_of hv
    · refine phiSelect_eq hp (cleanup131Incoming_inc hL) ?_
      exact LeanLLVM.evalOperand_reg_of hv
  have hult_self : ∀ (v : BitVec 64), evalICmp .ult v v = (0 : BitVec 1) := by
    intro v
    have hf : BitVec.ult v v = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact Nat.lt_irrefl _ ((BitVec.ult_iff_toNat_lt).1 hh)
    simp only [evalICmp, hf]
    rfl
  have hcmp : evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)
      = (0 : BitVec 1) := by
    rw [hj]
    exact hult_self _
  let vk : Value := .int 64 (BitVec.ofNat 64 j)
  let s1 : State := s.bind "%k.7" vk
  let s2 : State := s1.bind "%cmp"
    (.int 1 (evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)))
  have hcode : denoteCode flatValidateCalls flatValidateBodyCleanup131Instrs s = some s2 := by
    rw [flatValidateBodyCleanup131Instrs_eq]
    simp only [denoteCode, denoteRun, hsel, List.nil_append, State.bindAll]
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (x := BitVec.ofNat 64 j) (y := BitVec.ofNat 64 ps.length)
      (ha := by simp [evalOperand, State.bind])
      (hb := by
        have hb : lookupName s1.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
          simp only [s1, State.bind]
          rw [lookupName_cons_ne _ _ (by decide)]
          exact hnxp
        exact LeanLLVM.evalOperand_reg_of hb)]
  let s3 : State := { s2 with pc := "cleanup134", pre := some "cleanup131" }
  have hstep1 : step flatValidateCalls flatValidateBodyBody s = .jump s3 := by
    rw [step_of s "cleanup131"
      ⟨"cleanup131", flatValidateBodyCleanup131Instrs,
        Term.condbr (Operand.reg "%cmp") "while.body" "cleanup134"⟩ s2 hpc
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup131 hcode]
    have hlook : evalOperand s2 (.reg "%cmp") = some (.int 1 (0 : BitVec 1)) := by
      simp [evalOperand, s2, s1, State.bind, hcmp]
    have hpc2 : s2.pc = "cleanup131" := by simp [s2, s1, State.bind, hpc]
    simp only [execTerm]
    rw [hlook]
    simp [s3, hpc2]
  -- the cleanup134 block: two phis, the cursor store, the return
  have hlook34 (n : String) (hn1 : "%cmp" ≠ n) (hn2 : "%k.7" ≠ n) :
      lookupName s3.env n = lookupName s.env n := by
    simp only [s3, s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ hn1, lookupName_cons_ne _ _ hn2]
  have hk7_3 : lookupName s3.env "%k.7" = some vk := by
    simp only [s3, s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
  have hxj_3 : lookupName s3.env "%xj" = some (.ptr xj) := by
    rw [hlook34 "%xj" (by decide) (by decide)]; exact hxjv
  have hopk : evalOperand s3 (.reg "%k.7") = some vk := by
    simp [evalOperand, hk7_3, vk]
  have hopxj : evalOperand s3 (.reg "%xj") = some (.ptr xj) := by
    simp [evalOperand, hxj_3]
  have hsel1 : phiSelect s3
      [("entry", Operand.reg "%0"),
       ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
       ("while.body", Operand.reg "%k.0267"),
       ("cleanup131", Operand.reg "%k.7")] = some vk := by
    exact phiSelect_eq (p := "cleanup131") (by simp only [s3]) (by decide) hopk
  have hsel2 : phiSelect s3
      [("entry", Operand.imm (Const.int 32 0x00000001#32)),
       ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
       ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
       ("while.body", Operand.imm (Const.int 32 0x00000001#32))]
      = some (.int 32 (1 : BitVec 32)) := by
    have hinc : phiIncoming "cleanup131"
        [("entry", Operand.imm (Const.int 32 0x00000001#32)),
         ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
         ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
         ("while.body", Operand.imm (Const.int 32 0x00000001#32))] =
      some (Operand.imm (Const.int 32 0x00000001#32)) := by decide
    exact phiSelect_eq (p := "cleanup131") (by simp only [s3]) hinc
      (by simp [evalOperand, Const.toValue])
  let pd : List (String × Value) :=
    [("%inc.lcssa288.sink", vk), ("%retval.7", .int 32 (1 : BitVec 32))]
  let s4 : State := s3.bindAll pd
  let M' : Mem := writeBytes s.mem xj (wordBytes 8 j)
  let s5 : State := { s4 with mem := M' }
  have hopInc : evalOperand s4 (.reg "%inc.lcssa288.sink") = some vk := by
    have h : lookupName s4.env "%inc.lcssa288.sink" = some vk := by
      simp only [s4, s3, pd, State.bindAll, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
    simp [evalOperand, h]
  have hopXj4 : evalOperand s4 (.reg "%xj") = some (.ptr xj) := by
    have h : lookupName s4.env "%xj" = some (.ptr xj) := by
      simp only [s4, s3, s2, s1, pd, State.bindAll, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
        lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
      exact hxjv
    simp [evalOperand, h]
  have hs : storeValue s4 (.int 64) vk xj = some s5 := by
    simp only [storeValue, vk, s5, M', JsonEntrySteps.toNat_ofNat64 j hj64,
      Nat.reduceAdd, Nat.reduceDiv, wordBytes]
    simp [s4, s3, s2, s1, pd, State.bindAll, State.bind]
  have hstoreEval : evalInstr flatValidateCalls s4
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s5 :=
    LeanLLVM.Refinement.BlockSemantics.evalInstr_store hopInc hopXj4 hs
  have hstoreEval' : evalInstr flatValidateCalls
      ((s3.bind "%inc.lcssa288.sink" vk).bind "%retval.7" (.int 32 (1 : BitVec 32)))
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s5 := by
    simpa [s4, pd, State.bindAll] using hstoreEval
  have hcode2 : denoteCode flatValidateCalls flatValidateBodyCleanup134Instrs s3 = some s5 := by
    rw [show flatValidateBodyCleanup134Instrs =
        Instr.phi "%inc.lcssa288.sink" (Ty.int 64)
          [("entry", Operand.reg "%0"),
           ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
           ("while.body", Operand.reg "%k.0267"),
           ("cleanup131", Operand.reg "%k.7")] ::
        Instr.phi "%retval.7" (Ty.int 32)
          [("entry", Operand.imm (Const.int 32 0x00000001#32)),
           ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
           ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
           ("while.body", Operand.imm (Const.int 32 0x00000001#32))] ::
        [Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")]
        from rfl]
    simp only [denoteCode, denoteRun, hsel1, hsel2, hstoreEval',
      List.nil_append, List.cons_append, State.bindAll]
  have hstep2 : step flatValidateCalls flatValidateBodyBody s3
      = .ret (some (.int 32 1)) s5 := by
    rw [step_of s3 "cleanup134"
      ⟨"cleanup134", flatValidateBodyCleanup134Instrs,
        Term.ret (Ty.int 32) (some (Operand.reg "%retval.7"))⟩ s5 rfl
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup134 hcode2]
    have hRet : lookupName s5.env "%retval.7" = some (.int 32 (1 : BitVec 32)) := by
      simp only [s5, s4, s3, pd, State.bindAll, State.bind]
      rw [lookupName_cons_self]
    have hret : evalOperand s5 (.reg "%retval.7") = some (.int 32 (1 : BitVec 32)) := by
      simp [evalOperand, hRet]
    simp only [execTerm]
    rw [hret]
  have hrun : runFuel flatValidateCalls 2 flatValidateBodyBody s
      = some (.ret (some (.int 32 1)) M') := by
    simp only [runFuel, hstep1, hstep2, s5]
  refine ⟨M', hrun, ?_, ?_⟩
  · simp [M']
  · -- the accept exit
    obtain ⟨hk0j, hres, hcur⟩ := hprefix
    have hdrop : ps.drop j = [] := by rw [hj]; exact List.drop_length
    refine FlatValidateBodyExit.accept M' ?_ ?_ ?_
    · rw [hres, hdrop]
      simp [validatePositions]
    · have h1 : readBytes (writeBytes s.mem xj (wordBytes 8 j)) xj 8
          = some (wordBytes 8 j) := readBytes_writeBytes_same s.mem (wordBytes 8 j)
      have hcur0 : (validateCursor bs ((ps.drop j).map fun q => q - pos0)).2 = 0 := by
        rw [hdrop]; simp [validateCursor]
      have hc : k0 + (validateCursor bs ((ps.drop k0).map fun q => q - pos0)).2 = j := by
        rw [hcur, hcur0, hj]
        omega
      rw [hc]
      exact h1
    · -- frame
      have hstage : UnchangedOutside mem0 (writeBytes mem0 next (wordBytes 4 sl))
          [(xj, 8), (next, 4)] :=
        UnchangedOutside.write_le (w := 4) (UnchangedOutside.refl' mem0 _)
          ⟨(next, 4), by simp, Nat.le_refl next,
            by simp [wordBytes, natToBytes_length]⟩
          (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length])
      have hsm : s.mem = writeBytes mem0 next (wordBytes 4 sl) := hmem
      rw [show M' = writeBytes s.mem xj (wordBytes 8 j) from rfl, hsm]
      exact UnchangedOutside.write_le (w := 8) hstage
        ⟨(xj, 8), by simp, Nat.le_refl xj, by simp [wordBytes, natToBytes_length]⟩
        (bs := wordBytes 8 j) (by simp [wordBytes, natToBytes_length])

/-- The concrete `%inc` tie: at a `cleanup131` entry reached from one of the eight
simple-escape leaves, the head's cursor `j` is `k + 1`, the value the `if.end`
block wrote to `%inc` from the while-body cursor `k`.  (The `if.end106`
predecessor is excluded: its cursor is `%k.3`, the `\u`/pair advance, and the name
is bound by that predecessor, not by `%inc`.) -/
theorem flatValidateBody_cleanup131_inc_tie
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k j : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s)
    (hpre : s.pre ≠ some "if.end106")
    (hk : k + 1 < 2 ^ 64) (hj : j < 2 ^ 64)
    (hinc : lookupName s.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))) :
    j = k + 1 := by
  obtain ⟨-, -, -, hdisj, -, -, -, -, -, -, -, -, -, -⟩ := h
  rcases hdisj with ⟨hp, -⟩ | ⟨-, hv⟩
  · exact absurd hp hpre
  · rw [hv] at hinc
    injection hinc with h'
    have hval : BitVec.ofNat 64 j = BitVec.ofNat 64 (k + 1) := by
      injection h'
    have hh := congrArg BitVec.toNat hval
    rw [JsonEntrySteps.toNat_ofNat64 j hj,
      JsonEntrySteps.toNat_ofNat64 (k + 1) hk] at hh
    exact hh

/-! ### The simple-escape step of the model

The eight two-character escapes are the only accepting class whose body step is
stated: the model consumes one entry, advances its cursor by one, and the
invariant records it. -/

/-- Every simple escape's code unit is in the printable/latin range, so it is
neither a surrogate nor a noncharacter. -/
private theorem simpleEscape_byte_cases {c e : UInt8} (h : simpleEscape c = some e) :
    e = 0x22 ∨ e = 0x5C ∨ e = 0x2F ∨ e = 0x08 ∨ e = 0x0C ∨ e = 0x0A ∨
    e = 0x0D ∨ e = 0x09 := by
  unfold simpleEscape at h
  repeat' split at h
  all_goals first
    | (injection h with hb; subst hb; simp)
    | exact absurd h (by simp)

private theorem simpleEscape_not_surrogate {c e : UInt8} (h : simpleEscape c = some e) :
    IsSurrogateCp e.toNat = false := by
  rcases simpleEscape_byte_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem simpleEscape_not_noncharacter {c e : UInt8} (h : simpleEscape c = some e) :
    IsNoncharacter e.toNat = false := by
  rcases simpleEscape_byte_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem escapeAtCp_simple {bs : List UInt8} {q : Nat} {c1 e : UInt8}
    (hc1 : bs[q + 1]? = some c1) (hs : simpleEscape c1 = some e) :
    escapeAtCp bs q = some (e.toNat, 2) := by
  unfold escapeAtCp
  rw [hc1]
  simp [hs]

/-- The list head of the shifted list, from `ps[k]? = some q`. -/
theorem drop_map_eq_cons {ps : List Nat} {pos0 k q : Nat} (hq : ps[k]? = some q) :
    (ps.drop k).map (fun q => q - pos0) =
      (q - pos0) :: (ps.drop (k + 1)).map (fun q => q - pos0) := by
  obtain ⟨hklt, hk⟩ := List.getElem?_eq_some_iff.mp hq
  rw [List.drop_eq_getElem_cons hklt, hk]
  rfl

/-- One simple-escape step of the model's verdict. -/
theorem validatePositions_simple_step {bs : List UInt8} {ps : List Nat}
    {pos0 k q : Nat} {b c1 e : UInt8}
    (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1)
    (hs : simpleEscape c1 = some e) :
    validatePositions bs ((ps.drop k).map (fun q => q - pos0)) =
      validatePositions bs ((ps.drop (k + 1)).map (fun q => q - pos0)) := by
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb
    omega
  rw [drop_map_eq_cons hq]
  simp only [validatePositions, hlen, hb, hctl, escapeAtCp_simple hc1 hs,
    simpleEscape_not_surrogate hs, simpleEscape_not_noncharacter hs,
    Bool.false_eq_true, ite_false]
  rfl

/-- One simple-escape step of the model's cursor count. -/
theorem validateCursor_simple_step {bs : List UInt8} {ps : List Nat}
    {pos0 k q : Nat} {b c1 e : UInt8}
    (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1)
    (hs : simpleEscape c1 = some e) :
    (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 =
      1 + (validateCursor bs ((ps.drop (k + 1)).map (fun q => q - pos0))).2 := by
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb
    omega
  rw [drop_map_eq_cons hq]
  simp only [validateCursor, hlen, hb, hctl, escapeAtCp_simple hc1 hs,
    simpleEscape_not_surrogate hs, simpleEscape_not_noncharacter hs,
    Bool.false_eq_true, ite_false]
  rfl

/-- The prefix advances by one over an accepted simple escape. -/
theorem FlatValidateBodyPrefix.simple_step {bs : List UInt8} {ps : List Nat}
    {pos0 k0 k q : Nat} {b c1 e : UInt8}
    (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 k)
    (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1)
    (hs : simpleEscape c1 = some e) :
    FlatValidateBodyPrefix bs ps pos0 k0 (k + 1) := by
  obtain ⟨hk0k, hver, hcur⟩ := hprefix
  refine ⟨by omega, ?_, ?_⟩
  · rw [hver, validatePositions_simple_step hq hb hctl hc1 hs]
  · rw [hcur, validateCursor_simple_step hq hb hctl hc1 hs]
    omega

/-! ### The lowering tie and the trust boundary

`flatValidateBodyBody` is the first function of `validateSrc`, the committed text of
`probes/install/ir/json-tape-validate.ll`; the `#guard` in `JsonTapeValidateIR`
holds `(parseModule validateSrc).toOption.map (fun m => m.functions) =
some [flatValidateBodyBody, flatHex4Body]` at build time — `#guard` is an
elaboration-time evaluation, not a kernel check — so the theorems here are about
the fixture's text as build-time-tied to the AST the definitions name.

That fixture is the **lowered** emission: `kernel/json/tape_flat_walk.c` at
`dcfcb07` (source sha256 `67375b89…d58601`), clang 21.1.8, the recorded flags,
`opt -S -passes=lower-switch`, then extraction and textual normalisation by
`json-tape-validate.strip.tsv` (83 data rows) and
`json-tape-validate.rewrites.tsv` (no rows — this unit rewrites nothing).  The two
tables are data applied by the capture and derivation; they are not
kernel-checked.

The captured body's two `switch` instructions appear in the pinned fixture as
compare chains.  `switchLowering_i8` and `switchLowering_i32` say the recorded
emitted arm tables (`emittedSimpleDispatch`, `emittedSurrogateDispatch`) select
the same successor as the pinned lowered chains (`pinnedLoweredSuccessor`,
`pinnedLoweredSuccessor32`) at every switched value.  These theorems run over
`flatValidateBodyBody`'s own blocks; they do not read the emitted module.

**The trust boundary.**  The **build-time evaluator** checks that the parsed
fixture equals the pinned function literals (the `#guard`) and runs the witness
`#guard`s; it is not the kernel.  The **kernel** checks the proved execution and
refinement theorems — the arm tables against the pinned chains
(`switchLowering_i8`/`switchLowering_i32`), the callee run
`flatHex4_refines_proof` and the conditional reduction — while the unproved
`Prop` definitions (`flatValidateBody_refines`,
`FlatValidateBodyArmsObligation`) are not kernel-checked.
Neither checks that the
committed fixture is the normalisation of the captured emission (that is the
strip/rewrites derivation), nor that clang emits that module from the C source,
nor that `opt -passes=lower-switch` preserves the successor function for these
two switches.  Those rest on the recorded capture command, the source digest, and the
external `python3 probes/install/ir/check-switch-lowering.py flatv.fix.ll
flatv.low.ll rows.tsv` run (32 switches, 0 mismatched, exhaustive i8 domain; the
module header and `json-tape-validate.strip.tsv`'s header record it).  The emitted
switch module is therefore not a kernel-checked object, and nothing here claims
it is.

The entry and entry-stop steps proved above do not traverse either switch — they
leave `entry` and `cleanup134` — but the loop obligation and the unproved escape
arms would run the lowered fixture, so the tie is needed for the body they
describe. -/

/-- **The arms obligation implies the refinement.**  From the pinned entry block's
staging, case-split on whether the caller's cursor has reached the list's end: at
the head, the entry prefix, the loop obligation's run and the budget lift compose
to the refinement's run; at or past the end, the stop branch's two-step accept
exit is already at the refinement's fuel.  The remaining premise is exactly
`FlatValidateBodyArmsObligation`. -/
theorem flatValidateBody_refines_of_arms (h : FlatValidateBodyArmsObligation) :
    flatValidateBody_refines := by
  intro mem next bs ps p xp xj reason off pos0 k0
    hbs hxp hxj hpos hlist hwidth hk0 hpos0 hpos0len hps hnext
    hxjp hxjxp hxjr hxjo hxjn
    hrep hrexp hreo hren
    hofp hofxp hofn
    hnp hnxp
  by_cases hk : k0 < ps.length
  · obtain ⟨s', hstep, hhead, hfuel⟩ :=
      flatValidateBody_entry mem next bs ps p xp xj reason off pos0 k0
        hxj hk0 hps hxjn hk
    obtain ⟨v, M', hrun, hexit⟩ :=
      h mem bs ps p xp xj reason off pos0 next 0 k0 s' hhead
        ⟨hbs, hxp, hpos, hlist, hwidth, hk, hpos0, hpos0len, hps, hnext,
         hxjp, hxjxp, hxjr, hxjo, hxjn,
         hrep, hrexp, hreo, hren,
         hofp, hofxp, hofn,
         hnp, hnxp⟩
    refine ⟨v, M', ?_, hexit⟩
    refine runFuel_mono_le (flatValidateBody_budget_le (Nat.le_of_lt hk)) ?_
    rw [hfuel (flatValidateBodyLoopBudget (ps.length - k0))]
    exact hrun
  · have hle : ps.length ≤ k0 := Nat.le_of_not_lt hk
    obtain ⟨M', hrun, -, hexit⟩ :=
      flatValidateBody_entry_stop mem next bs ps p xp xj reason off pos0 k0
        hxj hk0 hps hxjn hle
    exact ⟨.int 32 1, M', hrun, hexit⟩

-- the budget instance, and the entry step the loop budget cannot absorb
example : flatValidateBodyLoopBudget (3 - 3) + 1 ≤ flatValidateBodyBudget 3 :=
  flatValidateBody_budget_le (by decide)
example : ¬ (1 + flatValidateBodyLoopBudget 0 ≤ flatValidateBodyLoopBudget 0) := by
  decide

/-- **`flat_hex4`'s refinement.**  The pinned callee, run from a staged state with
the four bytes at `%q` present, returns 1 with the code unit stored at `%out` when
the bytes are four hexadecimal digits, and returns 0 with the memory unchanged
otherwise.

This statement is proved by `flatHex4_refines_proof`, whose proof composes the
block steps of all 14 blocks of `flatHex4Body`; the contract's own arithmetic
is the digit tests, the two's-complement contribution and the shift/or packing. -/
def flatHex4_refines : Prop :=
  ∀ (mem : Mem) (next : Nat) (q out : Nat) (ds : List UInt8),
    readBytes mem q 4 = some ds →
    ∃ (v : Value) (M' : Mem),
      runFuel flatValidateCalls 32 flatHex4Body
        (stagedState flatHex4Body [.ptr q, .ptr out] mem next) =
        some (.ret (some v) M') ∧
      v = .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0)) ∧
      M' = match hex4 ds 0 with
           | some cp => writeBytes mem out (wordBytes 4 cp)
           | none => mem




/-! ### The witnesses

Each witness is checked twice, by the elaborator's evaluator: once on the model
(`validatePositions` / `validateCursor`), and once on the actual run of the pinned
body, reading the returned value and the three cells back out of the returned
memory.  The staged memory is the concrete `Mem` built from the empty list by the
writes at `p`, `xp`, `xj`, `next`, `reason`, `off`; the regions are chosen apart.

| # | body `bs` | `pos0` | staged `ps` | model list | model verdict | `*reason` | `*off` | `*xj` | ret |
|---|-----------|--------|-------------|-----------|---------------|-----------|--------|-------|-----|
| a | `[0x5C, 0x6E]` (`\n`) | 7 | `[7]` | `[0]` | `.ok` | — | — | 1 | 1 |
| b | `\uD800\uDC00` | 0 | `[0, 6]` | `[0, 6]` | `.ok` | — | — | 2 | 1 |
| c | `[0x01]` | 7 | `[7]` | `[0]` | `.refuse (.control 0)` | 9 | 7 | 1 | 0 |
| d | `[0x5C, 0x71]` (`\q`) | 0 | `[0]` | `[0]` | `.refuse (.badEscape 0)` | 6 | 0 | 1 | 0 |
| e | `\uD800` | 0 | `[0]` | `[0]` | `.refuse (.unpairedSurrogate 0)` | 8 | 0 | 1 | 0 |
| f | `\uFDD0` | 0 | `[0]` | `[0]` | `.refuse (.noncharacter 0)` | 16 | 0 | 1 | 0 |
| g | `\uD800\uZZZZ` | 0 | `[0, 6]` | `[0, 6]` | `.refuse (.unpairedSurrogate 0)` | 8 | 0 | 1 | 0 |

Witness (b) is the pair: the model consumes both entries, and the body's second
`flat_hex4` writes the slot at `next`.  Witness (g) is the malformed second
escape: the pair probe's `flat_hex4` returns 0, the block loads `%25` from the
materialized slot, and the run refuses with reason 8 exactly as the model does.
Witnesses (a) and (c) use `pos0 = 7` so the document offset is visibly `pos0`
and not the body-relative offset. -/

/-- The caller's memory for a witness: the body at `100`, the position list at
`200`, and the cursor word at `300`. -/
def witnessBodyMem (body : List UInt8) (ps : List Nat) : Mem :=
  writeBytes (writeBytes (writeBytes [] 100 body) 200 (positionsBytes 4 ps))
    300 (wordBytes 8 0)

/-- The pinned body's run on a witness: arguments at `p = 100`, `xp = 200`,
`xj = 300`, `reason = 400`, `off = 500`, the slot at `next = 1`, and the caller's
cursor `k0 = 0`. -/
def witnessRun (body : List UInt8) (pos0 : Nat) (ps : List Nat) : Option Outcome :=
  runFuel flatValidateCalls 200 flatValidateBodyBody
    (stagedState flatValidateBodyBody
      [.ptr 100, .int 64 (BitVec.ofNat 64 body.length), .ptr 200, .ptr 300,
       .int 64 (BitVec.ofNat 64 ps.length), .int 64 (BitVec.ofNat 64 pos0),
       .ptr 400, .ptr 500]
      (flatValidateBodyStagedMem (witnessBodyMem body ps) 1) 1)

/-- The model's verdict on a witness's shifted list. -/
def witnessModel (body : List UInt8) (pos0 : Nat) (ps : List Nat) : ValidateResult :=
  validatePositions body ((ps.drop 0).map fun q => q - pos0)

/-- The model's cursor on a witness's shifted list. -/
def witnessCursor (body : List UInt8) (pos0 : Nat) (ps : List Nat) : Nat :=
  (validateCursor body ((ps.drop 0).map fun q => q - pos0)).2

-- witness (a): the model, then the run
#guard decide (witnessModel [0x5C, 0x6E] 7 [7] = .ok)
#guard decide (witnessCursor [0x5C, 0x6E] 7 [7] = 1)
#guard (
  match witnessRun [0x5C, 0x6E] 7 [7] with
  | some (.ret (some (.int 32 1)) M') => decide (readBytes M' 300 8 = some (wordBytes 8 1))
  | _ => false)

-- witness (b): the joined pair
#guard decide (witnessModel [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
  0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] 0 [0, 6] = .ok)
#guard decide (witnessCursor [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
  0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] 0 [0, 6] = 2)
#guard (
  match witnessRun [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
      0x5C, 0x75, 0x44, 0x43, 0x30, 0x30] 0 [0, 6] with
  | some (.ret (some (.int 32 1)) M') => decide (readBytes M' 300 8 = some (wordBytes 8 2))
  | _ => false)

-- witness (c): a control byte
#guard decide (witnessModel [0x01] 7 [7] = .refuse (.control 0))
#guard decide (witnessCursor [0x01] 7 [7] = 1)
#guard (
  match witnessRun [0x01] 7 [7] with
  | some (.ret (some (.int 32 0)) M') =>
      decide (
      readBytes M' 400 4 = some (natToBytes 9 4) ∧
      readBytes M' 500 8 = some (wordBytes 8 7) ∧
      readBytes M' 300 8 = some (wordBytes 8 1)
      )
  | _ => false)

-- witness (d): a malformed escape
#guard decide (witnessModel [0x5C, 0x71] 0 [0] = .refuse (.badEscape 0))
#guard decide (witnessCursor [0x5C, 0x71] 0 [0] = 1)
#guard (
  match witnessRun [0x5C, 0x71] 0 [0] with
  | some (.ret (some (.int 32 0)) M') =>
      decide (
      readBytes M' 400 4 = some (natToBytes 6 4) ∧
      readBytes M' 500 8 = some (wordBytes 8 0) ∧
      readBytes M' 300 8 = some (wordBytes 8 1)
      )
  | _ => false)

-- witness (e): a lone high surrogate
#guard decide (witnessModel [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] 0 [0]
  = .refuse (.unpairedSurrogate 0))
#guard decide (witnessCursor [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] 0 [0] = 1)
#guard (
  match witnessRun [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30] 0 [0] with
  | some (.ret (some (.int 32 0)) M') =>
      decide (
      readBytes M' 400 4 = some (natToBytes 8 4) ∧
      readBytes M' 500 8 = some (wordBytes 8 0) ∧
      readBytes M' 300 8 = some (wordBytes 8 1)
      )
  | _ => false)

-- witness (f): a noncharacter
#guard decide (witnessModel [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] 0 [0]
  = .refuse (.noncharacter 0))
#guard decide (witnessCursor [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] 0 [0] = 1)
#guard (
  match witnessRun [0x5C, 0x75, 0x46, 0x44, 0x44, 0x30] 0 [0] with
  | some (.ret (some (.int 32 0)) M') =>
      decide (
      readBytes M' 400 4 = some (natToBytes 16 4) ∧
      readBytes M' 500 8 = some (wordBytes 8 0) ∧
      readBytes M' 300 8 = some (wordBytes 8 1)
      )
  | _ => false)

-- witness (g): the malformed second escape of a pair
#guard decide (witnessModel [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
  0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A] 0 [0, 6]
  = .refuse (.unpairedSurrogate 0))
#guard decide (witnessCursor [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
  0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A] 0 [0, 6] = 1)
#guard (
  match witnessRun [0x5C, 0x75, 0x44, 0x38, 0x30, 0x30,
      0x5C, 0x75, 0x5A, 0x5A, 0x5A, 0x5A] 0 [0, 6] with
  | some (.ret (some (.int 32 0)) M') =>
      decide (
      readBytes M' 400 4 = some (natToBytes 8 4) ∧
      readBytes M' 500 8 = some (wordBytes 8 0) ∧
      readBytes M' 300 8 = some (wordBytes 8 1)
      )
  | _ => false)

/-- The witness tuple satisfies every hypothesis of `flatValidateBody_refines`:
witness (a)'s three staging reads, its list premises, the widths, and the fourteen
region pairs, with `p = 100`, `xp = 200`, `xj = 300`, `reason = 400`,
`off = 500`, `next = 1`, `pos0 = 7`, and `k0 = 0`. -/
theorem witness_hyps :
    readBytes (witnessBodyMem [0x5C, 0x6E] [7]) 100 2 = some [0x5C, 0x6E] ∧
    readBytes (witnessBodyMem [0x5C, 0x6E] [7]) 200 4 = some (positionsBytes 4 [7]) ∧
    readBytes (witnessBodyMem [0x5C, 0x6E] [7]) 300 8 = some (wordBytes 8 0) ∧
    (∀ q ∈ ([7] : List Nat), (7 : Nat) ≤ q) ∧
    (∀ q ∈ ([7] : List Nat), ∃ b, ([0x5C, 0x6E] : List UInt8)[q - 7]? = some b ∧
      (b = 0x5C ∨ IsControlB b = true)) ∧
    (∀ q ∈ ([7] : List Nat), q < 2 ^ 32) ∧
    (0 : Nat) < 2 ^ 64 ∧ (7 : Nat) < 2 ^ 64 ∧
    (7 : Nat) + ([0x5C, 0x6E] : List UInt8).length < 2 ^ 64 ∧
    ([7] : List Nat).length < 2 ^ 63 ∧ (1 : Nat) + 4 < 2 ^ 64 ∧
    RegionsApart 300 8 100 2 ∧
    RegionsApart 300 8 200 4 ∧
    RegionsApart 300 8 400 4 ∧ RegionsApart 300 8 500 8 ∧
    RegionsApart 300 8 1 4 ∧
    RegionsApart 400 4 100 2 ∧
    RegionsApart 400 4 200 4 ∧
    RegionsApart 400 4 500 8 ∧ RegionsApart 400 4 1 4 ∧
    RegionsApart 500 8 100 2 ∧
    RegionsApart 500 8 200 4 ∧ RegionsApart 500 8 1 4 ∧
    RegionsApart 1 4 100 2 ∧
    RegionsApart 1 4 200 4 := by
  refine ⟨?_, ?_, ?_, by decide, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide, by unfold RegionsApart; decide, by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide, by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide, by unfold RegionsApart; decide,
    by unfold RegionsApart; decide, by unfold RegionsApart; decide⟩
  · rw [witnessBodyMem]
    rw [readBytes_writeBytes_below _ _ 2 100 300 (by decide)]
    rw [readBytes_writeBytes_below _ _ 2 100 200 (by decide)]
    exact readBytes_writeBytes_same [] _
  · rw [witnessBodyMem]
    rw [readBytes_writeBytes_below _ _ 4 200 300 (by decide)]
    exact readBytes_writeBytes_same _ _
  · rw [witnessBodyMem]
    exact readBytes_writeBytes_same _ _
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨0x5C, by decide, Or.inl rfl⟩

-- non-triviality witness: the entry instance at the witness tuple
example :=
  flatValidateBody_entry (witnessBodyMem [0x5C, 0x6E] [7]) 1 [0x5C, 0x6E] [7]
    100 200 300 400 500 7 0
    witness_hyps.2.2.1 (by decide) (by decide)
    (by unfold RegionsApart; decide) (by decide)


-- non-triviality witnesses for the dead branches and the cleanup131 transition

/-- The `while.body` stop compare at the witness body's one position: the list
contract holds (`\n` at position 7) and the compare is true there. -/
example :
    BitVec.ult (BitVec.ofNat 64 7) (BitVec.ofNat 64 (7 + ([0x5C, 0x6E] : List UInt8).length))
      = true :=
  flatValidateBody_while_stop_dead (bs := [0x5C, 0x6E]) (ps := [7]) (k := 0) (pos0 := 7)
    (q := 7) (by decide)
    (by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨0x5C, by decide, Or.inl rfl⟩)
    (by decide) (by decide)

/-- The not-a-backslash branch at the same position: the byte is the backslash. -/
example :
    (0x5C : UInt8) = 0x5C :=
  flatValidateBody_not_backslash_dead (bs := [0x5C, 0x6E]) (ps := [7]) (pos0 := 7)
    (q := 7) (c := 0x5C) (by simp)
    (by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨0x5C, by decide, Or.inl rfl⟩)
    (by decide) (by decide)

/-- The direct `cleanup131` state of the exhausted-list exit: cursor `%k.7 = j`,
the `%inc` incoming at the `NodeBlock21` predecessor, and the scratch regions the
exit's frame names. -/
def cleanupWitnessState (ps : List Nat) (j : Nat) (bs : List UInt8) : State :=
  { env := [("%inc", .int 64 (BitVec.ofNat 64 j)),
            ("%k.3", .int 64 (BitVec.ofNat 64 j)),
            ("%nxp", .int 64 (BitVec.ofNat 64 ps.length)),
            ("%xj", .ptr 300), ("%p", .ptr 100), ("%xp", .ptr 200),
            ("%reason", .ptr 400), ("%off", .ptr 500), ("%lo", .ptr 0),
            ("%pos0", .int 64 (BitVec.ofNat 64 7)),
            ("%len", .int 64 (BitVec.ofNat 64 bs.length)),
            ("%add", .int 64 (BitVec.ofNat 64 (7 + bs.length)))],
    mem := writeBytes [] 0 (wordBytes 4 0), next := 4, pc := "cleanup131",
    pre := some "NodeBlock21" }

/-- The direct state satisfies the `cleanup131` head. -/
private theorem cleanupWitnessState_head (ps : List Nat) (j : Nat) (bs : List UInt8) :
    FlatValidateBodyCleanupHead [] bs ps 100 200 300 400 500 7 0 0 j
      (cleanupWitnessState ps j bs) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cleanupWitnessState, lookupName]

/-- The prefix holds at the origin on the witness body. -/
example : FlatValidateBodyPrefix [0x5C, 0x6E] [7] 7 0 0 :=
  FlatValidateBodyPrefix.refl _ _ _ 0

/-- The exhausted exit instance: the witness head at `j = ps.length = 1`, the
prefix at the origin, and the cursor scratch apart from the staged slot. -/
example : ∃ M' : Mem,
    runFuel flatValidateCalls 2 flatValidateBodyBody (cleanupWitnessState [7] 1 [0x5C, 0x6E])
        = some (.ret (some (.int 32 1)) M') ∧
      M' = writeBytes (cleanupWitnessState [7] 1 [0x5C, 0x6E]).mem 300 (wordBytes 8 1) ∧
      FlatValidateBodyExit [] 0 [0x5C, 0x6E] [7] 7 400 500 300 1 (.int 32 1) M' :=
  flatValidateBody_cleanup131_exhausted (mem0 := []) (bs := [0x5C, 0x6E]) (ps := [7])
    (p := 100) (xp := 200) (xj := 300) (reason := 400) (off := 500) (pos0 := 7)
    (next := 0) (sl := 0) (j := 1) (k0 := 1) (s := cleanupWitnessState [7] 1 [0x5C, 0x6E])
    (cleanupWitnessState_head [7] 1 [0x5C, 0x6E]) (by decide) (by decide)
    (FlatValidateBodyPrefix.refl _ _ _ 1)

/-- The continue instance: the same head at `j = 1` with a two-entry list, so the
compare is true and the edge enters `while.body`. -/
example : ∃ s' : State,
    (∀ k', runFuel flatValidateCalls (1 + k') flatValidateBodyBody
        (cleanupWitnessState [7, 9] 1 [0x5C, 0x6E])
      = runFuel flatValidateCalls k' flatValidateBodyBody s') ∧
      FlatValidateBodyHead [] [0x5C, 0x6E] [7, 9] 100 200 300 400 500 7 0 0 1 s' :=
  flatValidateBody_cleanup131_continue (mem0 := []) (bs := [0x5C, 0x6E]) (ps := [7, 9])
    (p := 100) (xp := 200) (xj := 300) (reason := 400) (off := 500) (pos0 := 7)
    (next := 0) (sl := 0) (j := 1) (s := cleanupWitnessState [7, 9] 1 [0x5C, 0x6E])
    (cleanupWitnessState_head [7, 9] 1 [0x5C, 0x6E]) (by decide) (by decide)

-- non-triviality witness: the stop instance on the empty list at cursor zero
example :=
  flatValidateBody_entry_stop (witnessBodyMem [0x5C, 0x6E] []) 1 [0x5C, 0x6E] []
    100 200 300 400 500 7 0
    (by simpa [witnessBodyMem, wordBytes, natToBytes_length]
      using readBytes_writeBytes_same _ (wordBytes 8 0) (addr := 300))
    (by decide) (by decide) (by unfold RegionsApart; decide) (by decide)

/-- **The list contract is load-bearing.**  For the body `An` and the single
position `0`, the model accepts — a control-free, escape-free body — while the
list contract's escape-position premise fails: the byte at the position is not a
backslash.  The body's own read of that byte is what refuses it (reason 6), which
is why the premise is not a convenience. -/
theorem list_contract_load_bearing :
    validatePositions [0x41, 0x6E] [0] = .ok ∧
    ¬ (∀ q ∈ ([0] : List Nat), ∃ b, ([0x41, 0x6E] : List UInt8)[q - 0]? = some b ∧
        (b = 0x5C ∨ IsControlB b = true)) := by
  refine ⟨by simp [validatePositions, IsControlB, escapeAtCp, simpleEscape,
    IsSurrogateCp, IsNoncharacter], ?_⟩
  intro h
  obtain ⟨b, hb, hcase⟩ := h 0 (by simp)
  have hb' : b = 0x41 := by simpa using hb.symm
  subst hb'
  rcases hcase with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **The 32-bit position bound is load-bearing.**  A document position at `2 ^
32` truncates in the emitted `zext i32`: the four bytes the body loads are the
low four bytes of the position, so the body reads the body's first byte rather
than the entry's. -/
theorem position_bound_load_bearing :
    natToBytes (2 ^ 32) 4 = natToBytes 0 4 := by decide

/-- **The no-overflow bound is load-bearing.**  `pos0 = 2 ^ 64 - 1` and a
two-byte body wrap `%add = pos0 + len` to `1` in the emitted `i64` arithmetic. -/
theorem no_overflow_bound_load_bearing :
    BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 2 = (1 : BitVec 64) := by decide


/-! ### The lowering correspondence

The fixture is the lowered emission, and the two `switch` instructions of the
emitted body became compare chains in it.  The arm tables below are read from the
captured emission; `pinnedDispatchNext` evaluates a pinned block's own `icmp`
against the switched value and returns the successor its terminator names, and
`pinnedLoweredSuccessor` / `pinnedLoweredSuccessor32` walk the pinned chains from
`NodeBlock27` and `NodeBlock33`.  The two theorems say the emitted tables and the
pinned chains select the same successor for every switched value.  The emitted
module itself is not committed: the tables' tie to it is the capture command, the
source digest, and `check-switch-lowering.py`'s 32-switch, 0-mismatched run, not
a kernel-checked object. -/

/-- The emitted simple-escape dispatch's arm table: the eight two-character
escapes and `\u`, with the refusal default. -/
def emittedSimpleDispatch (c : UInt8) : String :=
  if c = 0x22 ∨ c = 0x2F ∨ c = 0x5C ∨ c = 0x62 ∨ c = 0x66 ∨ c = 0x6E ∨
      c = 0x72 ∨ c = 0x74 then "cleanup131"
  else if c = 0x75 then "lor.lhs.false47"
  else "cleanup134.sink.split"

/-- The emitted surrogate-class dispatch on `%22 = cp & 0xFFFFFC00`: the high
surrogate's pair attempt, the low surrogate's refusal, and the noncharacter
test's block. -/
def emittedSurrogateDispatch (v : BitVec 32) : String :=
  if v = 0x0000D800#32 then "if.then61"
  else if v = 0x0000DC00#32 then "cleanup134.sink.split"
  else "if.end106"

/-- The chain's arm targets: a successor in this list is an arm, not another
compare node. -/
def pinnedChainTarget (s : String) : Bool :=
  s == "cleanup131" || s == "cleanup134.sink.split" ||
  s == "lor.lhs.false47" || s == "if.then61" || s == "if.end106"

/-- A pinned compare block's successor at the switched value: its one `icmp` read
against the value, and the successor its terminator names. -/
def pinnedDispatchNext (w : Nat) (v : BitVec w) (b : Block) : Option String :=
  match b.instrs, b.term with
  | [Instr.icmp _ pred _ (Operand.reg _) (Operand.imm (Const.int w'' k))],
    Term.condbr (Operand.reg _) t f =>
      if w'' = w then
        match pred with
        | .eq =>
            if v = BitVec.ofNat w k.toNat then some t else some f
        | .slt =>
            if BitVec.slt v (BitVec.ofNat w k.toNat) then some t else some f
        | .ult =>
            if BitVec.ult v (BitVec.ofNat w k.toNat) then some t else some f
        | .ugt =>
            if BitVec.ult (BitVec.ofNat w k.toNat) v then some t else some f
        | _ => none
      else none
  | _, _ => none

/-- The pinned lowered chain from `name`, walked for at most `fuel` compare
nodes.  A successor that is an arm's target is the selected arm; anything else is
another compare node. -/
def pinnedLoweredSuccessorFrom (w : Nat) (v : BitVec w) : Nat → String → Option String
  | 0, _ => none
  | n + 1, name =>
      match flatValidateBodyBody.findBlock name with
      | none => none
      | some b =>
          match pinnedDispatchNext w v b with
          | none => none
          | some next =>
              if pinnedChainTarget next then some next
              else pinnedLoweredSuccessorFrom w v n next

/-- One step of the walk, at a successor fuel. -/
theorem pinnedLoweredSuccessorFrom_succ (w : Nat) (v : BitVec w) (n : Nat)
    (name : String) :
    pinnedLoweredSuccessorFrom w v (n + 1) name =
      (match flatValidateBodyBody.findBlock name with
       | none => none
       | some b =>
           match pinnedDispatchNext w v b with
           | none => none
           | some next =>
               if pinnedChainTarget next then some next
               else pinnedLoweredSuccessorFrom w v n next) := rfl

/-- The i8 switch's pinned chain, from `NodeBlock27`. -/
def pinnedLoweredSuccessor (v : UInt8) : Option String :=
  pinnedLoweredSuccessorFrom 8 v.toBitVec 8 "NodeBlock27"

/-- The i32 switch's pinned chain, from `NodeBlock33`. -/
def pinnedLoweredSuccessor32 (v : BitVec 32) : Option String :=
  pinnedLoweredSuccessorFrom 32 v 3 "NodeBlock33"

/-- The pinned chain answers the emitted i8 table for every bit pattern. -/
theorem switchLowering_i8 (v : UInt8) :
    pinnedLoweredSuccessor v = some (emittedSimpleDispatch v) := by
  obtain ⟨b⟩ := v
  have aux : ∀ b : BitVec 8,
      pinnedLoweredSuccessorFrom 8 b 8 "NodeBlock27" =
        some (emittedSimpleDispatch (UInt8.ofBitVec b)) := by
    decide
  exact aux b

private theorem findBlock_nodeBlock33 :
    flatValidateBodyBody.findBlock "NodeBlock33" = some
      { name := "NodeBlock33",
        instrs := [Instr.icmp "%Pivot34" (IPred.slt) 32 (Operand.reg "%22")
          (Operand.imm (Const.int 32 0x0000dc00#32))],
        term := Term.condbr (Operand.reg "%Pivot34") "LeafBlock29" "LeafBlock31" } := by
  decide

private theorem findBlock_leafBlock29 :
    flatValidateBodyBody.findBlock "LeafBlock29" = some
      { name := "LeafBlock29",
        instrs := [Instr.icmp "%SwitchLeaf30" (IPred.eq) 32 (Operand.reg "%22")
          (Operand.imm (Const.int 32 0x0000d800#32))],
        term := Term.condbr (Operand.reg "%SwitchLeaf30") "if.then61" "if.end106" } := by
  decide

private theorem findBlock_leafBlock31 :
    flatValidateBodyBody.findBlock "LeafBlock31" = some
      { name := "LeafBlock31",
        instrs := [Instr.icmp "%SwitchLeaf32" (IPred.eq) 32 (Operand.reg "%22")
          (Operand.imm (Const.int 32 0x0000dc00#32))],
        term := Term.condbr (Operand.reg "%SwitchLeaf32")
          "cleanup134.sink.split" "if.end106" } := by
  decide

private theorem dispatch_nodeBlock33 (v : BitVec 32) :
    pinnedDispatchNext 32 v
      { name := "NodeBlock33",
        instrs := [Instr.icmp "%Pivot34" (IPred.slt) 32 (Operand.reg "%22")
          (Operand.imm (Const.int 32 0x0000dc00#32))],
        term := Term.condbr (Operand.reg "%Pivot34") "LeafBlock29" "LeafBlock31" } =
    (if BitVec.slt v 0x0000DC00#32 then some "LeafBlock29" else some "LeafBlock31") := by
  simp [pinnedDispatchNext]

private theorem dispatch_leafBlock29 (v : BitVec 32) :
    pinnedDispatchNext 32 v
      { name := "LeafBlock29",
        instrs := [Instr.icmp "%SwitchLeaf30" (IPred.eq) 32 (Operand.reg "%22")
          (Operand.imm (Const.int 32 0x0000d800#32))],
        term := Term.condbr (Operand.reg "%SwitchLeaf30") "if.then61" "if.end106" } =
    (if v = 0x0000D800#32 then some "if.then61" else some "if.end106") := by
  simp [pinnedDispatchNext]

private theorem dispatch_leafBlock31 (v : BitVec 32) :
    pinnedDispatchNext 32 v
      { name := "LeafBlock31",
        instrs := [Instr.icmp "%SwitchLeaf32" (IPred.eq) 32 (Operand.reg "%22")
          (Operand.imm (Const.int 32 0x0000dc00#32))],
        term := Term.condbr (Operand.reg "%SwitchLeaf32")
          "cleanup134.sink.split" "if.end106" } =
    (if v = 0x0000DC00#32 then some "cleanup134.sink.split" else some "if.end106") := by
  simp [pinnedDispatchNext]

/-- The pinned chain answers the emitted i32 table for every value. -/
theorem switchLowering_i32 (v : BitVec 32) :
    pinnedLoweredSuccessor32 v = some (emittedSurrogateDispatch v) := by
  have c29 : pinnedChainTarget "LeafBlock29" = false := by decide
  have c31 : pinnedChainTarget "LeafBlock31" = false := by decide
  have c61 : pinnedChainTarget "if.then61" = true := by decide
  have c106 : pinnedChainTarget "if.end106" = true := by decide
  have cSink : pinnedChainTarget "cleanup134.sink.split" = true := by decide
  unfold pinnedLoweredSuccessor32 emittedSurrogateDispatch
  rw [pinnedLoweredSuccessorFrom_succ, findBlock_nodeBlock33]
  dsimp only
  rw [dispatch_nodeBlock33]
  by_cases hlt : BitVec.slt v 0x0000DC00#32 = true
  · simp only [if_pos hlt, c29]
    rw [pinnedLoweredSuccessorFrom_succ, findBlock_leafBlock29]
    dsimp only
    rw [dispatch_leafBlock29]
    by_cases h8 : v = 0x0000D800#32
    · subst h8
      simp [c61]
    · have h12 : v ≠ 0x0000DC00#32 := by
        intro hv
        subst hv
        exact absurd hlt (by decide)
      simp only [if_neg h8, c106]
      simp [h8, h12]
  · have hlt' : BitVec.slt v 0x0000DC00#32 = false := by
      cases h : BitVec.slt v 0x0000DC00#32 <;> simp_all
    have hlt'' : ¬ (BitVec.slt v 0x0000DC00#32 = true) := by
      rw [hlt']
      simp
    simp only [if_neg hlt'', c31]
    rw [pinnedLoweredSuccessorFrom_succ, findBlock_leafBlock31]
    dsimp only
    rw [dispatch_leafBlock31]
    by_cases h12 : v = 0x0000DC00#32
    · subst h12
      simp [cSink]
    · have h8 : v ≠ 0x0000D800#32 := by
        intro hv
        subst hv
        exact absurd hlt' (by decide)
      simp only [if_neg h12, c106, cSink]
      simp [h8, h12]


-- the recorded tables are not degenerate
example : emittedSimpleDispatch 0x75 = "lor.lhs.false47" := by decide
example : emittedSimpleDispatch 0x41 = "cleanup134.sink.split" := by decide
example : emittedSurrogateDispatch 0x0000DC00#32 = "cleanup134.sink.split" := by decide


-- The private block and dispatch lemmas above are `decide`/`simp` facts about
-- the pinned blocks.  They are used by `switchLowering_i32` and by the `cleanup131`
-- theorems above; each pin records its own theorem’s footprint.

/-! ### Axiom footprints -/

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.validateCursor_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validateCursor_fst

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.readBytes_flatValidateBodyStagedMem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms readBytes_flatValidateBodyStagedMem

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_stopped_unreachable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_stopped_unreachable

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_refines

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyArmsObligation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FlatValidateBodyArmsObligation

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatHex4_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatHex4_refines

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.witness_hyps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms witness_hyps

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.list_contract_load_bearing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms list_contract_load_bearing

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.switchLowering_i8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms switchLowering_i8

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.switchLowering_i32' depends on axioms: [propext] -/
#guard_msgs in
#print axioms switchLowering_i32

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.pinnedLoweredSuccessorFrom_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pinnedLoweredSuccessorFrom_succ
/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.position_bound_load_bearing' does not depend on any axioms -/
#guard_msgs in
#print axioms position_bound_load_bearing
/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.no_overflow_bound_load_bearing' does not depend on any axioms -/
#guard_msgs in
#print axioms no_overflow_bound_load_bearing

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_entry

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_entry_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_entry_stop

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_budget_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_budget_le

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_refines_of_arms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_refines_of_arms

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_while_stop_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_while_stop_dead

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_not_backslash_dead' depends on axioms: [propext] -/
#guard_msgs in
#print axioms flatValidateBody_not_backslash_dead

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyPrefix.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FlatValidateBodyPrefix.refl

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_cleanup131_continue' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_cleanup131_continue

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_cleanup131_exhausted' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_cleanup131_exhausted

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_cleanup131_inc_tie' depends on axioms: [propext] -/
#guard_msgs in
#print axioms flatValidateBody_cleanup131_inc_tie

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyPrefix.simple_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FlatValidateBodyPrefix.simple_step

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.validatePositions_simple_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validatePositions_simple_step

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.validateCursor_simple_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms validateCursor_simple_step

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.drop_map_eq_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms drop_map_eq_cons

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FlatValidateBodyPrefix

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBodyArmBound' does not depend on any axioms -/
#guard_msgs in
#print axioms flatValidateBodyArmBound


theorem flatValidateBody_cleanup131_exhausted_ge
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl j k0 : Nat} {s : State}
    (h : FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s)
    (hps : ps.length < 2 ^ 63)
    (hle : ps.length ≤ j) (hj64 : j < 2 ^ 64)
    (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 j) :
    ∃ M', runFuel flatValidateCalls 2 flatValidateBodyBody s
        = some (.ret (some (.int 32 1)) M') ∧
      M' = writeBytes s.mem xj (wordBytes 8 j) ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 (.int 32 1) M' := by
  obtain ⟨hpc, hmem, hnext, hdisj, hnxp, hxjv, hpv, hxpv, hreasonv, hoffv, hlov,
    hpos0v, hlenv, haddv⟩ := h
  have hsel : phiSelect s cleanup131Incoming = some (.int 64 (BitVec.ofNat 64 j)) := by
    rcases hdisj with ⟨hp, hv⟩ | ⟨⟨L, hL, hp⟩, hv⟩
    · refine phiSelect_eq hp cleanup131Incoming_sink ?_
      exact LeanLLVM.evalOperand_reg_of hv
    · refine phiSelect_eq hp (cleanup131Incoming_inc hL) ?_
      exact LeanLLVM.evalOperand_reg_of hv
  have hult_self : ∀ (v : BitVec 64), evalICmp .ult v v = (0 : BitVec 1) := by
    intro v
    have hf : BitVec.ult v v = false := by
      rw [Bool.eq_false_iff]
      intro hh
      exact Nat.lt_irrefl _ ((BitVec.ult_iff_toNat_lt).1 hh)
    simp only [evalICmp, hf]
    rfl
  have hcmp : evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)
      = (0 : BitVec 1) :=
    icmp_ult_ofNat64_false j ps.length hj64 (by omega) (by omega)
  let vk : Value := .int 64 (BitVec.ofNat 64 j)
  let s1 : State := s.bind "%k.7" vk
  let s2 : State := s1.bind "%cmp"
    (.int 1 (evalICmp .ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 ps.length)))
  have hcode : denoteCode flatValidateCalls flatValidateBodyCleanup131Instrs s = some s2 := by
    rw [flatValidateBodyCleanup131Instrs_eq]
    simp only [denoteCode, denoteRun, hsel, List.nil_append, State.bindAll]
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp (x := BitVec.ofNat 64 j) (y := BitVec.ofNat 64 ps.length)
      (ha := by simp [evalOperand, State.bind])
      (hb := by
        have hb : lookupName s1.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
          simp only [s1, State.bind]
          rw [lookupName_cons_ne _ _ (by decide)]
          exact hnxp
        exact LeanLLVM.evalOperand_reg_of hb)]
  let s3 : State := { s2 with pc := "cleanup134", pre := some "cleanup131" }
  have hstep1 : step flatValidateCalls flatValidateBodyBody s = .jump s3 := by
    rw [step_of s "cleanup131"
      ⟨"cleanup131", flatValidateBodyCleanup131Instrs,
        Term.condbr (Operand.reg "%cmp") "while.body" "cleanup134"⟩ s2 hpc
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup131 hcode]
    have hlook : evalOperand s2 (.reg "%cmp") = some (.int 1 (0 : BitVec 1)) := by
      simp [evalOperand, s2, s1, State.bind, hcmp]
    have hpc2 : s2.pc = "cleanup131" := by simp [s2, s1, State.bind, hpc]
    simp only [execTerm]
    rw [hlook]
    simp [s3, hpc2]
  -- the cleanup134 block: two phis, the cursor store, the return
  have hlook34 (n : String) (hn1 : "%cmp" ≠ n) (hn2 : "%k.7" ≠ n) :
      lookupName s3.env n = lookupName s.env n := by
    simp only [s3, s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ hn1, lookupName_cons_ne _ _ hn2]
  have hk7_3 : lookupName s3.env "%k.7" = some vk := by
    simp only [s3, s2, s1, State.bind]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
  have hxj_3 : lookupName s3.env "%xj" = some (.ptr xj) := by
    rw [hlook34 "%xj" (by decide) (by decide)]; exact hxjv
  have hopk : evalOperand s3 (.reg "%k.7") = some vk := by
    simp [evalOperand, hk7_3, vk]
  have hopxj : evalOperand s3 (.reg "%xj") = some (.ptr xj) := by
    simp [evalOperand, hxj_3]
  have hsel1 : phiSelect s3
      [("entry", Operand.reg "%0"),
       ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
       ("while.body", Operand.reg "%k.0267"),
       ("cleanup131", Operand.reg "%k.7")] = some vk := by
    exact phiSelect_eq (p := "cleanup131") (by simp only [s3]) (by decide) hopk
  have hsel2 : phiSelect s3
      [("entry", Operand.imm (Const.int 32 0x00000001#32)),
       ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
       ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
       ("while.body", Operand.imm (Const.int 32 0x00000001#32))]
      = some (.int 32 (1 : BitVec 32)) := by
    have hinc : phiIncoming "cleanup131"
        [("entry", Operand.imm (Const.int 32 0x00000001#32)),
         ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
         ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
         ("while.body", Operand.imm (Const.int 32 0x00000001#32))] =
      some (Operand.imm (Const.int 32 0x00000001#32)) := by decide
    exact phiSelect_eq (p := "cleanup131") (by simp only [s3]) hinc
      (by simp [evalOperand, Const.toValue])
  let pd : List (String × Value) :=
    [("%inc.lcssa288.sink", vk), ("%retval.7", .int 32 (1 : BitVec 32))]
  let s4 : State := s3.bindAll pd
  let M' : Mem := writeBytes s.mem xj (wordBytes 8 j)
  let s5 : State := { s4 with mem := M' }
  have hopInc : evalOperand s4 (.reg "%inc.lcssa288.sink") = some vk := by
    have h : lookupName s4.env "%inc.lcssa288.sink" = some vk := by
      simp only [s4, s3, pd, State.bindAll, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
    simp [evalOperand, h]
  have hopXj4 : evalOperand s4 (.reg "%xj") = some (.ptr xj) := by
    have h : lookupName s4.env "%xj" = some (.ptr xj) := by
      simp only [s4, s3, s2, s1, pd, State.bindAll, State.bind]
      rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide),
        lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
      exact hxjv
    simp [evalOperand, h]
  have hs : storeValue s4 (.int 64) vk xj = some s5 := by
    simp only [storeValue, vk, s5, M', JsonEntrySteps.toNat_ofNat64 j hj64,
      Nat.reduceAdd, Nat.reduceDiv, wordBytes]
    simp [s4, s3, s2, s1, pd, State.bindAll, State.bind]
  have hstoreEval : evalInstr flatValidateCalls s4
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s5 :=
    LeanLLVM.Refinement.BlockSemantics.evalInstr_store hopInc hopXj4 hs
  have hstoreEval' : evalInstr flatValidateCalls
      ((s3.bind "%inc.lcssa288.sink" vk).bind "%retval.7" (.int 32 (1 : BitVec 32)))
      (.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")) = some s5 := by
    simpa [s4, pd, State.bindAll] using hstoreEval
  have hcode2 : denoteCode flatValidateCalls flatValidateBodyCleanup134Instrs s3 = some s5 := by
    rw [show flatValidateBodyCleanup134Instrs =
        Instr.phi "%inc.lcssa288.sink" (Ty.int 64)
          [("entry", Operand.reg "%0"),
           ("cleanup134.sink.split", Operand.reg "%inc.lcssa288.sink.ph"),
           ("while.body", Operand.reg "%k.0267"),
           ("cleanup131", Operand.reg "%k.7")] ::
        Instr.phi "%retval.7" (Ty.int 32)
          [("entry", Operand.imm (Const.int 32 0x00000001#32)),
           ("cleanup134.sink.split", Operand.imm (Const.int 32 0x00000000#32)),
           ("cleanup131", Operand.imm (Const.int 32 0x00000001#32)),
           ("while.body", Operand.imm (Const.int 32 0x00000001#32))] ::
        [Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")]
        from rfl]
    simp only [denoteCode, denoteRun, hsel1, hsel2, hstoreEval',
      List.nil_append, List.cons_append, State.bindAll]
  have hstep2 : step flatValidateCalls flatValidateBodyBody s3
      = .ret (some (.int 32 1)) s5 := by
    rw [step_of s3 "cleanup134"
      ⟨"cleanup134", flatValidateBodyCleanup134Instrs,
        Term.ret (Ty.int 32) (some (Operand.reg "%retval.7"))⟩ s5 rfl
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup134 hcode2]
    have hRet : lookupName s5.env "%retval.7" = some (.int 32 (1 : BitVec 32)) := by
      simp only [s5, s4, s3, pd, State.bindAll, State.bind]
      rw [lookupName_cons_self]
    have hret : evalOperand s5 (.reg "%retval.7") = some (.int 32 (1 : BitVec 32)) := by
      simp [evalOperand, hRet]
    simp only [execTerm]
    rw [hret]
  have hrun : runFuel flatValidateCalls 2 flatValidateBodyBody s
      = some (.ret (some (.int 32 1)) M') := by
    simp only [runFuel, hstep1, hstep2, s5]
  refine ⟨M', hrun, ?_, ?_⟩
  · simp [M']
  · -- the accept exit
    obtain ⟨hk0j, hres, hcur⟩ := hprefix
    have hdrop : ps.drop j = [] := List.drop_eq_nil_of_le hle
    refine FlatValidateBodyExit.accept M' ?_ ?_ ?_
    · rw [hres, hdrop]
      simp [validatePositions]
    · have h1 : readBytes (writeBytes s.mem xj (wordBytes 8 j)) xj 8
          = some (wordBytes 8 j) := readBytes_writeBytes_same s.mem (wordBytes 8 j)
      have hcur0 : (validateCursor bs ((ps.drop j).map fun q => q - pos0)).2 = 0 := by
        rw [hdrop]; simp [validateCursor]
      have hc : k0 + (validateCursor bs ((ps.drop k0).map fun q => q - pos0)).2 = j := by
        rw [hcur, hcur0]
        omega
      rw [hc]
      exact h1
    · -- frame
      have hstage : UnchangedOutside mem0 (writeBytes mem0 next (wordBytes 4 sl))
          [(xj, 8), (next, 4)] :=
        UnchangedOutside.write_le (w := 4) (UnchangedOutside.refl' mem0 _)
          ⟨(next, 4), by simp, Nat.le_refl next,
            by simp [wordBytes, natToBytes_length]⟩
          (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length])
      have hsm : s.mem = writeBytes mem0 next (wordBytes 4 sl) := hmem
      rw [show M' = writeBytes s.mem xj (wordBytes 8 j) from rfl, hsm]
      exact UnchangedOutside.write_le (w := 8) hstage
        ⟨(xj, 8), by simp, Nat.le_refl xj, by simp [wordBytes, natToBytes_length]⟩
        (bs := wordBytes 8 j) (by simp [wordBytes, natToBytes_length])



/-- The loop-run invariant: from a head at cursor `k`, under the arm hypotheses
and the prefix, the body reaches the model's exit within the loop budget for the
remaining entries. -/
def FlatValidateBodyLoopRun : Prop :=
  ∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next sl k k0 : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
    FlatValidateBodyPrefix bs ps pos0 k0 k →
    ∃ (v : Value) (M' : Mem),
      runFuel flatValidateCalls (flatValidateBodyLoopBudget (ps.length - k)) flatValidateBodyBody s
        = some (.ret (some v) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 v M'

/-- The per-arm outcome the loop induction consumes: a refusal exit at the
caller's cursor, or the cleanup131 head an accepted step produced, at a cursor
past `k` but no more than one entry beyond the list. -/
def FlatValidateBodyArmOutcome
    (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next k0 k : Nat) (s : State) : Prop :=
  (∃ (n : Nat) (M' : Mem),
      n ≤ flatValidateBodyArmBound ∧
      runFuel flatValidateCalls n flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 (.int 32 0) M') ∨
  (∃ (n j : Nat) (s' : State) (sl : Nat),
      n ≤ flatValidateBodyArmBound ∧ k < j ∧ j ≤ ps.length + 1 ∧
      (∀ f, runFuel flatValidateCalls (n + f) flatValidateBodyBody s =
        runFuel flatValidateCalls f flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s' ∧
      FlatValidateBodyPrefix bs ps pos0 k0 j)

/-- The arm hypotheses carry the list-length bound. -/
theorem FlatValidateBodyArmHyps.len_lt
    {mem : Mem} {next : Nat} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 k : Nat}
    (h : FlatValidateBodyArmHyps mem next bs ps p xp xj reason off pos0 k) :
    ps.length < 2 ^ 63 := by
  unfold FlatValidateBodyArmHyps at h
  obtain ⟨_, _, _, _, _, _, _, _, h9, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  exact h9

/-- The arm hypotheses carry the cursor bound. -/
theorem FlatValidateBodyArmHyps.cursor_lt
    {mem : Mem} {next : Nat} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 k : Nat}
    (h : FlatValidateBodyArmHyps mem next bs ps p xp xj reason off pos0 k) :
    k < ps.length := by
  unfold FlatValidateBodyArmHyps at h
  obtain ⟨_, _, _, _, _, h6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  exact h6

/-- The arm hypotheses are monotone in the cursor: only the cursor bound
mentions `k`. -/
theorem FlatValidateBodyArmHyps.mono
    {mem : Mem} {next : Nat} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 k j : Nat}
    (h : FlatValidateBodyArmHyps mem next bs ps p xp xj reason off pos0 k)
    (hj : j < ps.length) :
    FlatValidateBodyArmHyps mem next bs ps p xp xj reason off pos0 j := by
  unfold FlatValidateBodyArmHyps at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24⟩ := h
  exact ⟨a1, a2, a3, a4, a5, hj, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24⟩

private theorem flatValidateBody_loopRun_aux
    (hstep : ∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
        (p xp xj reason off pos0 next sl k k0 : Nat) (s : State),
        FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
        FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
        FlatValidateBodyPrefix bs ps pos0 k0 k →
        k < ps.length →
        FlatValidateBodyArmOutcome mem0 bs ps p xp xj reason off pos0 next k0 k s)
    (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next k0 : Nat) (N : Nat) :
    ∀ (sl k : Nat) (s : State), ps.length - k = N →
      FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
      FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
      FlatValidateBodyPrefix bs ps pos0 k0 k →
      ∃ (v : Value) (M' : Mem),
        runFuel flatValidateCalls (flatValidateBodyLoopBudget (ps.length - k))
          flatValidateBodyBody s = some (.ret (some v) M') ∧
        FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 v M' := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro sl k s hN hhead hhyps hprefix
    by_cases hk : k < ps.length
    · rcases hstep mem0 bs ps p xp xj reason off pos0 next sl k k0 s
        hhead hhyps hprefix hk with
        ⟨n, M', hn, hrun, hexit⟩ | ⟨n, j, s1, sl', hn, hkj, hjn, hrun, hclean, hpref⟩
      · have hn64 : n ≤ 64 := by simpa [flatValidateBodyArmBound] using hn
        refine ⟨.int 32 0, M', ?_, hexit⟩
        exact runFuel_mono_le (by unfold flatValidateBodyLoopBudget; omega) hrun
      · by_cases hjlt : j < ps.length
        · obtain ⟨s2, hcont, hhead2⟩ :=
            flatValidateBody_cleanup131_continue hclean hhyps.len_lt hjlt
          have hhyps2 := FlatValidateBodyArmHyps.mono hhyps hjlt
          have hN2 : ps.length - j < N := by omega
          obtain ⟨v, M', hrun2, hexit2⟩ :=
            ih (ps.length - j) hN2 sl' j s2 rfl hhead2 hhyps2 hpref
          have hn64 : n ≤ 64 := by simpa [flatValidateBodyArmBound] using hn
          have hXR : n + (1 + flatValidateBodyLoopBudget (ps.length - j)) ≤
              flatValidateBodyLoopBudget (ps.length - k) := by
            unfold flatValidateBodyLoopBudget; omega
          refine ⟨v, M', ?_, hexit2⟩
          have h1 : runFuel flatValidateCalls
              (n + (1 + flatValidateBodyLoopBudget (ps.length - j)))
              flatValidateBodyBody s =
              runFuel flatValidateCalls (1 + flatValidateBodyLoopBudget (ps.length - j))
                flatValidateBodyBody s1 := hrun _
          have h2 : runFuel flatValidateCalls
              (1 + flatValidateBodyLoopBudget (ps.length - j))
              flatValidateBodyBody s1 =
              runFuel flatValidateCalls (flatValidateBodyLoopBudget (ps.length - j))
                flatValidateBodyBody s2 := hcont _
          have hcompose : runFuel flatValidateCalls
              (n + 1 + flatValidateBodyLoopBudget (ps.length - j))
              flatValidateBodyBody s = some (.ret (some v) M') := by
            rw [show n + 1 + flatValidateBodyLoopBudget (ps.length - j) =
                n + (1 + flatValidateBodyLoopBudget (ps.length - j)) from by omega,
              h1, h2]
            exact hrun2
          rw [show flatValidateBodyLoopBudget (ps.length - k) =
              (n + 1 + flatValidateBodyLoopBudget (ps.length - j)) +
                (flatValidateBodyLoopBudget (ps.length - k) -
                  (n + 1 + flatValidateBodyLoopBudget (ps.length - j))) from by
            unfold flatValidateBodyLoopBudget; omega]
          exact runFuel_mono hcompose
        · have hle : ps.length ≤ j := by omega
          have hj64 : j < 2 ^ 64 := by
            have := hhyps.len_lt
            omega
          obtain ⟨M', hrun2, -, hexit2⟩ :=
            flatValidateBody_cleanup131_exhausted_ge hclean hhyps.len_lt hle
              hj64 hpref
          have hn64 : n ≤ 64 := by simpa [flatValidateBodyArmBound] using hn
          have hXR2 : n + 2 ≤ flatValidateBodyLoopBudget (ps.length - k) := by
            unfold flatValidateBodyLoopBudget; omega
          refine ⟨.int 32 1, M', ?_, hexit2⟩
          have h1 : runFuel flatValidateCalls (n + 2) flatValidateBodyBody s =
              runFuel flatValidateCalls 2 flatValidateBodyBody s1 := hrun 2
          have hcompose : runFuel flatValidateCalls (n + 2) flatValidateBodyBody s
              = some (.ret (some (.int 32 1)) M') := by
            rw [h1]; exact hrun2
          rw [show flatValidateBodyLoopBudget (ps.length - k) =
              (n + 2) + (flatValidateBodyLoopBudget (ps.length - k) - (n + 2)) from by
            unfold flatValidateBodyLoopBudget; omega]
          exact runFuel_mono hcompose
    · exact absurd hhyps.cursor_lt hk

/-- **The induction.**  From a per-head arm outcome, strong induction on
`ps.length - k` composes the arm, the `cleanup131` continue edge and the
generalized exhausted exit into the loop-run invariant. -/
theorem flatValidateBody_loopRun_of_step
    (hstep : ∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
        (p xp xj reason off pos0 next sl k k0 : Nat) (s : State),
        FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
        FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k →
        FlatValidateBodyPrefix bs ps pos0 k0 k →
        k < ps.length →
        FlatValidateBodyArmOutcome mem0 bs ps p xp xj reason off pos0 next k0 k s) :
    FlatValidateBodyLoopRun := by
  intro mem0 bs ps p xp xj reason off pos0 next sl k k0 s hhead hhyps hprefix
  exact flatValidateBody_loopRun_aux hstep mem0 bs ps p xp xj reason off pos0 next k0
    (ps.length - k) sl k s rfl hhead hhyps hprefix



/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_cleanup131_exhausted_ge' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_cleanup131_exhausted_ge

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyArmHyps.len_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FlatValidateBodyArmHyps.len_lt

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyArmHyps.cursor_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FlatValidateBodyArmHyps.cursor_lt

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyArmHyps.mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FlatValidateBodyArmHyps.mono

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_loopRun_of_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_loopRun_of_step

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyLoopRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FlatValidateBodyLoopRun

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.FlatValidateBodyArmOutcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FlatValidateBodyArmOutcome


private theorem n8_step_of (s : State) (name : String) (b : Block) (s' : State)
    (hpc : s.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some b)
    (hbody : denoteCode flatValidateCalls b.instrs s = some s') :
    step flatValidateCalls flatValidateBodyBody s = execTerm s' b.term := by
  simp [step, hpc, hfind, hbody]

private theorem n8_runFuel_jump_succ {s e : State}
    (hstep : step flatValidateCalls flatValidateBodyBody s = .jump e) (k : Nat) :
    runFuel flatValidateCalls (k + 1) flatValidateBodyBody s
      = runFuel flatValidateCalls k flatValidateBodyBody e := by
  simp [runFuel, hstep]

private theorem n8_ofNat64_add (x y : Nat) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat)
      = BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem n8_ofNat64_sub {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 x - BitVec.ofNat 64 y).toNat)
      = BitVec.ofNat 64 (x - y) := by
  have hx' : (BitVec.ofNat 64 x).toNat = x := JsonEntrySteps.toNat_ofNat64 x hx
  have hy' : (BitVec.ofNat 64 y).toNat = y := JsonEntrySteps.toNat_ofNat64 y (by omega)
  rw [BitVec.toNat_sub, hx', hy']
  have hyx : x - y < 2 ^ 64 := by omega
  rw [show (2 ^ 64 - y + x) = (x - y) + 2 ^ 64 from by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hyx]

/-! ### list and memory helpers -/

private theorem n8_bytesToNat_natToBytes_four (q : Nat) (h : q < 2 ^ 32) :
    bytesToNat (natToBytes q 4) = q := by
  rw [natToBytes_toNat, show (256 : Nat) ^ 4 = 2 ^ 32 from by decide, Nat.mod_eq_of_lt h]

private theorem n8_bytesToNat_single (b : UInt8) : bytesToNat [b] = b.toNat := by
  simp [bytesToNat]

private theorem n8_readBytes_writeBytes_apart {m : Mem} {ws : List UInt8} {n addr start : Nat}
    (h : RegionsApart start ws.length addr n) :
    readBytes (writeBytes m start ws) addr n = readBytes m addr n := by
  rcases h with h | h
  · exact JsonEntrySteps.readBytes_writeBytes_above m ws n addr start h
  · exact readBytes_writeBytes_below m ws n addr start h

private theorem n8_positionsBytes_length (w : Nat) (ps : List Nat) :
    (positionsBytes w ps).length = w * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      show (natToBytes p w ++ positionsBytes w ps).length = w * (ps.length + 1)
      rw [List.length_append, natToBytes_length, ih, Nat.mul_succ]
      omega

private theorem n8_positionsBytes_append (w : Nat) (a b : List Nat) :
    positionsBytes w (a ++ b) = positionsBytes w a ++ positionsBytes w b := by
  simp [positionsBytes, List.map_append, List.flatten_append]

private theorem n8_readBytes_positionsBytes {m : Mem} {xp nps : Nat} {ps : List Nat}
    (h : readBytes m xp (4 * nps) = some (positionsBytes 4 ps)) (hn : nps = ps.length)
    {k : Nat} (hk : k < ps.length) :
    readBytes m (xp + 4 * k) 4 = some (natToBytes (ps[k]'hk) 4) := by
  subst hn
  have hstream : positionsBytes 4 ps =
      positionsBytes 4 (ps.take k) ++ positionsBytes 4 (ps.drop k) := by
    conv => lhs; rw [← List.take_append_drop k ps]
    rw [n8_positionsBytes_append]
  have hlen : (positionsBytes 4 (ps.take k)).length = 4 * k := by
    rw [n8_positionsBytes_length, List.length_take]
    omega
  have htail : readBytes m (xp + 4 * k) (4 * ps.length - 4 * k) =
      some (positionsBytes 4 (ps.drop k)) := by
    have hfull : readBytes m xp (4 * k + (4 * ps.length - 4 * k)) =
        some (positionsBytes 4 ps) := by
      rw [show 4 * k + (4 * ps.length - 4 * k) = 4 * ps.length from by omega]
      exact h
    obtain ⟨_, h2⟩ := readBytes_split m xp (4 * k) (4 * ps.length - 4 * k) hfull
    rw [hstream, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append] at h2
    exact h2
  have hdrop : ps.drop k = ps[k]'hk :: ps.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hsplit : positionsBytes 4 (ps.drop k) =
      natToBytes (ps[k]'hk) 4 ++ positionsBytes 4 (ps.drop (k + 1)) := by
    rw [hdrop]
    rfl
  have hfour : readBytes m (xp + 4 * k) (4 + (4 * ps.length - 4 * k - 4)) =
      some (natToBytes (ps[k]'hk) 4 ++ positionsBytes 4 (ps.drop (k + 1))) := by
    rw [show 4 + (4 * ps.length - 4 * k - 4) = 4 * ps.length - 4 * k from by omega]
    rw [htail, hsplit]
  obtain ⟨h1, _⟩ := readBytes_split m (xp + 4 * k) 4 (4 * ps.length - 4 * k - 4) hfour
  have htake : (natToBytes (ps[k]'hk) 4 ++ positionsBytes 4 (ps.drop (k + 1))).take 4
      = natToBytes (ps[k]'hk) 4 := by
    simp [natToBytes_length]
  simpa only [htake] using h1

private theorem n8_readBytes_byte_of {m : Mem} {bs : List UInt8} {p i : Nat} {b : UInt8}
    (h : readBytes m p bs.length = some bs) (hb : bs[i]? = some b) :
    readBytes m (p + i) 1 = some [b] := by
  have hi : i < bs.length := lt_length_of_getElem?_eq_some hb
  have hb' : bs[i]'hi = b := by
    rw [List.getElem?_eq_getElem hi] at hb
    exact Option.some.inj hb
  have h1 : readBytes m p (i + (bs.length - i)) = some bs := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt hi)]
    exact h
  obtain ⟨-, h2⟩ := readBytes_split m p i (bs.length - i) h1
  have hdrop : bs.drop i = b :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, hb']
  rw [hdrop] at h2
  have h3 : 1 + (bs.length - i - 1) = bs.length - i := by omega
  have h4 : readBytes m (p + i) (1 + (bs.length - i - 1))
      = some (b :: bs.drop (i + 1)) := by
    rw [h3]; exact h2
  obtain ⟨h5, -⟩ := readBytes_split m (p + i) 1 (bs.length - i - 1) h4
  simpa using h5

private theorem n8_loadValue_i32_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 4 = some bs) :
    loadValue m (.int 32) a = some (.int 32 (BitVec.ofNat 32 (bytesToNat bs))) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl,
    show (32 = 0) = False from by decide, ite_false, hr]

private theorem n8_loadValue_i8_of_readBytes {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 1 = some bs) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 (bytesToNat bs))) := by
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl,
    show (8 = 0) = False from by decide, ite_false, hr]

private theorem n8_lookupName_append_of_not_mem (ds : List (String × Value)) (env : Env)
    (n : String) (h : n ∉ ds.map (·.1)) : lookupName (ds ++ env) n = lookupName env n := by
  induction ds with
  | nil => rfl
  | cons x rest ih =>
      obtain ⟨k, v⟩ := x
      have hk : k ≠ n := by
        intro hh
        exact h (by simp [hh])
      have h' : n ∉ rest.map (·.1) := by
        intro hm
        exact h (by simp [hm])
      rw [List.cons_append, lookupName_cons_ne _ _ hk]
      exact ih h'

@[simp] private theorem n8_withEnv_env (env : Env) (s : State) : (withEnv env s).env = env := rfl

/-! ### generic instruction steps (record-update conclusions) -/

private theorem n8_evalInstr_binop_imm (env : Env) (s : State) (d src : String)
    (op : BinOp) (w : Nat) (x c : BitVec w) (r : Nat) (z : BitVec w)
    (h : lookupName env src = some (.int w x))
    (hr : evalBinopNat op w x.toNat c.toNat = some r)
    (hz : BitVec.ofNat w r = z) :
    evalInstr flatValidateCalls (withEnv env s)
      (.binop d op w (.reg src) (.imm (.int w c)))
      = some (withEnv ((d, .int w z) :: env) s) := by
  have hb := LeanLLVM.Refinement.BlockSemantics.evalInstr_binop
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (op := op) (w := w)
    (a := .reg src) (b := .imm (.int w c)) (x := x) (y := c) (r := r)
    (JsonEntrySteps.evalOperand_reg_of env s src (.int w x) h)
    (JsonEntrySteps.evalOperand_lit_of (withEnv env s) w c)
    (by simpa [JsonEntrySteps.withEnv] using hr)
  rw [hb, hz]
  rfl

private theorem n8_evalInstr_binop_reg (env : Env) (s : State) (d a b : String)
    (op : BinOp) (w : Nat) (x y : BitVec w) (r : Nat) (z : BitVec w)
    (ha : lookupName env a = some (.int w x))
    (hb : lookupName env b = some (.int w y))
    (hr : evalBinopNat op w x.toNat y.toNat = some r)
    (hz : BitVec.ofNat w r = z) :
    evalInstr flatValidateCalls (withEnv env s)
      (.binop d op w (.reg a) (.reg b))
      = some (withEnv ((d, .int w z) :: env) s) := by
  have hb' := LeanLLVM.Refinement.BlockSemantics.evalInstr_binop
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (op := op) (w := w)
    (a := .reg a) (b := .reg b) (x := x) (y := y) (r := r)
    (JsonEntrySteps.evalOperand_reg_of env s a (.int w x) ha)
    (JsonEntrySteps.evalOperand_reg_of env s b (.int w y) hb)
    (by simpa [JsonEntrySteps.withEnv] using hr)
  rw [hb', hz]
  rfl

private theorem n8_evalInstr_icmp_imm (env : Env) (s : State) (d : String)
    (pred : IPred) (w : Nat) (src : String) (x c : BitVec w) (bit : BitVec 1)
    (h : lookupName env src = some (.int w x))
    (hbit : evalICmp pred x c = bit) :
    evalInstr flatValidateCalls (withEnv env s)
      (.icmp d pred w (.reg src) (.imm (.int w c)))
      = some (withEnv ((d, .int 1 bit) :: env) s) := by
  have hb := LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (pred := pred) (w := w)
    (a := .reg src) (b := .imm (.int w c)) (x := x) (y := c)
    (JsonEntrySteps.evalOperand_reg_of env s src (.int w x) h)
    (JsonEntrySteps.evalOperand_lit_of (withEnv env s) w c)
  rw [hb, hbit]
  rfl

private theorem n8_evalInstr_icmp_reg (env : Env) (s : State) (d : String)
    (pred : IPred) (w : Nat) (a b : String) (x y : BitVec w) (bit : BitVec 1)
    (ha : lookupName env a = some (.int w x))
    (hb : lookupName env b = some (.int w y))
    (hbit : evalICmp pred x y = bit) :
    evalInstr flatValidateCalls (withEnv env s) (.icmp d pred w (.reg a) (.reg b))
      = some (withEnv ((d, .int 1 bit) :: env) s) := by
  have hb' := LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (pred := pred) (w := w)
    (a := .reg a) (b := .reg b) (x := x) (y := y)
    (JsonEntrySteps.evalOperand_reg_of env s a (.int w x) ha)
    (JsonEntrySteps.evalOperand_reg_of env s b (.int w y) hb)
  rw [hb', hbit]
  rfl

private theorem n8_evalInstr_gep_reg (env : Env) (s : State) (d base off : String)
    (elem : Ty) (a : Nat) (idx : BitVec 64) (r : Nat)
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : idx.toNat < 2 ^ 63)
    (hr : a + idx.toNat * elem.sizeBytes = r) :
    evalInstr flatValidateCalls (withEnv env s) (.gep d elem (.reg base) (.reg off))
      = some (withEnv ((d, .ptr r) :: env) s) := by
  have hg := LeanLLVM.evalInstr_gep
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (elemTy := elem)
    (base := .reg base) (off := .reg off) (a := a) (w := 64) (n := idx)
    (JsonEntrySteps.evalOperand_reg_of env s base (.ptr a) hb)
    (JsonEntrySteps.evalOperand_reg_of env s off (.int 64 idx) ho)
    (by simpa [JsonEntrySteps.withEnv] using hpos)
  rw [hg, BitVec.signExtend_eq, hr]
  rfl

private theorem n8_evalInstr_load_i32 (env : Env) (s : State) (d p : String)
    (a : Nat) (v : BitVec 32)
    (hp : lookupName env p = some (.ptr a))
    (hv : loadValue s.mem (.int 32) a = some (.int 32 v)) :
    evalInstr flatValidateCalls (withEnv env s) (.load d (.int 32) (.reg p))
      = some (withEnv ((d, .int 32 v) :: env) s) := by
  have hl := LeanLLVM.Refinement.BlockSemantics.evalInstr_load
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (ty := .int 32)
    (p := .reg p) (a := a) (v := .int 32 v)
    (JsonEntrySteps.evalOperand_reg_of env s p (.ptr a) hp)
    hv
  rw [hl]
  rfl

private theorem n8_evalInstr_load_i8 (env : Env) (s : State) (d p : String)
    (a : Nat) (v : BitVec 8)
    (hp : lookupName env p = some (.ptr a))
    (hv : loadValue s.mem (.int 8) a = some (.int 8 v)) :
    evalInstr flatValidateCalls (withEnv env s) (.load d (.int 8) (.reg p))
      = some (withEnv ((d, .int 8 v) :: env) s) := by
  have hl := LeanLLVM.Refinement.BlockSemantics.evalInstr_load
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (ty := .int 8)
    (p := .reg p) (a := a) (v := .int 8 v)
    (JsonEntrySteps.evalOperand_reg_of env s p (.ptr a) hp)
    hv
  rw [hl]
  rfl

private theorem n8_evalInstr_zext (env : Env) (s : State) (d src : String)
    (wIn wOut : Nat) (x : BitVec wIn) (z : BitVec wOut)
    (h : lookupName env src = some (.int wIn x))
    (hz : BitVec.ofNat wOut x.toNat = z) :
    evalInstr flatValidateCalls (withEnv env s) (.zext d wIn wOut (.reg src))
      = some (withEnv ((d, .int wOut z) :: env) s) := by
  have hz' := LeanLLVM.Refinement.BlockSemantics.evalInstr_zext
    (calls := flatValidateCalls) (s := withEnv env s) (d := d) (wIn := wIn) (wOut := wOut)
    (v := .reg src) (x := x)
    (JsonEntrySteps.evalOperand_reg_of env s src (.int wIn x) h)
  rw [hz', hz]
  rfl

/-! ### the `%inc` tie -/

private theorem n8_icmp_ult8_false {b : UInt8} (h : IsControlB b = false) :
    evalICmp .ult (BitVec.ofNat 8 b.toNat) (0x20#8) = (0 : BitVec 1) := by
  unfold IsControlB at h
  simp only [decide_eq_false_iff_not] at h
  have h31 : (31 : UInt8).toNat = 31 := by decide
  rw [UInt8.le_iff_toNat_le, h31] at h
  have hb : b.toNat < 256 := b.toNat_lt
  have hge : 32 ≤ b.toNat := by omega
  simp only [evalICmp]
  rw [BitVec.ult, BitVec.toNat_ofNat, show (0x20#8 : BitVec 8).toNat = 32 from by decide,
    Nat.mod_eq_of_lt hb, decide_eq_false (Nat.not_lt.mpr hge)]
  rfl

/-! ### the five prefix block steps -/

private theorem n8_ult_ofNat64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : x < y) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact decide_eq_true h

private theorem n8_whileBody_step
    {bs : List UInt8} {ps : List Nat} {xp pos0 : Nat} {k : Nat} (t : State)
    (hpc : t.pc = "while.body")
    (hpre : (t.pre = some "entry" ∧ lookupName t.env "%0" = some (.int 64 (BitVec.ofNat 64 k))) ∨
             (t.pre = some "cleanup131" ∧ lookupName t.env "%k.7" = some (.int 64 (BitVec.ofNat 64 k))))
    (hadd : lookupName t.env "%add" = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))))
    (hxp : lookupName t.env "%xp" = some (.ptr xp))
    (hread : readBytes t.mem xp (4 * ps.length) = some (positionsBytes 4 ps))
    (hlist : ∀ q ∈ ps, ∃ b, bs[q - pos0]? = some b ∧
      (b = 0x5C ∨ IsControlB b = true))
    {q : Nat} (hq : ps[k]? = some q) (hq32 : q < 2 ^ 32)
    (hkps : k < ps.length) (hps63 : ps.length < 2 ^ 63)
    (hpos0len : pos0 + bs.length < 2 ^ 64) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "if.end" ∧ s'.pre = some "while.body" ∧ s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp1.not", .int 1 (1 : BitVec 1)),
                ("%conv", .int 64 (BitVec.ofNat 64 q)),
                ("%1", .int 32 (BitVec.ofNat 32 q)),
                ("%arrayidx", .ptr (xp + 4 * k)),
                ("%k.0267", .int 64 (BitVec.ofNat 64 k))] ++ t.env := by
  have hk64 : k < 2 ^ 64 := by omega
  have hread4 : readBytes t.mem (xp + 4 * k) 4 = some (natToBytes q 4) := by
    have h := n8_readBytes_positionsBytes hread rfl hkps
    rwa [show ps[k]'hkps = q from by
      rw [List.getElem?_eq_getElem hkps] at hq
      exact Option.some.inj hq] at h
  have hload : loadValue t.mem (.int 32) (xp + 4 * k)
      = some (.int 32 (BitVec.ofNat 32 q)) := by
    rw [n8_loadValue_i32_of_readBytes hread4]
    rw [n8_bytesToNat_natToBytes_four q hq32]
  let env0 : Env := t.env
  let vk : Value := .int 64 (BitVec.ofNat 64 k)
  let v1 : Value := .int 32 (BitVec.ofNat 32 q)
  let vc : Value := .int 64 (BitVec.ofNat 64 q)
  let env1 : Env := ("%k.0267", vk) :: env0
  let env2 : Env := ("%arrayidx", .ptr (xp + 4 * k)) :: env1
  let env3 : Env := ("%1", v1) :: env2
  let env4 : Env := ("%conv", vc) :: env3
  let env5 : Env := ("%cmp1.not", .int 1 (1 : BitVec 1)) :: env4
  have hgepI : evalInstr flatValidateCalls (withEnv env1 t)
      (.gep "%arrayidx" (Ty.int 32) (.reg "%xp") (.reg "%k.0267"))
      = some (withEnv env2 t) := by
    have hxpl : lookupName env1 "%xp" = some (.ptr xp) := by
      simp only [env1, env0]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact hxp
    have hkl : lookupName env1 "%k.0267" = some vk := by
      simp [env1, lookupName_cons_self, vk]
    refine n8_evalInstr_gep_reg env1 t "%arrayidx" "%xp" "%k.0267" (Ty.int 32) xp
      (BitVec.ofNat 64 k) (xp + 4 * k) hxpl ?_ ?_ ?_
    · simpa [vk] using hkl
    · rw [JsonEntrySteps.toNat_ofNat64 k hk64]; omega
    · rw [JsonEntrySteps.toNat_ofNat64 k hk64]; simp [Ty.sizeBytes]; omega
  have hloadI : evalInstr flatValidateCalls (withEnv env2 t)
      (.load "%1" (Ty.int 32) (.reg "%arrayidx")) = some (withEnv env3 t) := by
    have hal : lookupName env2 "%arrayidx" = some (.ptr (xp + 4 * k)) := by
      simp [env2, lookupName_cons_self]
    exact n8_evalInstr_load_i32 env2 t "%1" "%arrayidx" (xp + 4 * k)
      (BitVec.ofNat 32 q) hal hload
  have hzextI : evalInstr flatValidateCalls (withEnv env3 t)
      (.zext "%conv" 32 64 (.reg "%1")) = some (withEnv env4 t) := by
    have h1l : lookupName env3 "%1" = some v1 := by
      simp [env3, lookupName_cons_self, v1]
    refine n8_evalInstr_zext env3 t "%conv" "%1" 32 64 (BitVec.ofNat 32 q)
      (BitVec.ofNat 64 q) ?_ ?_
    · simpa [v1] using h1l
    · rw [JsonEntrySteps.toNat_ofNat32 q hq32]
  have hcmp : evalICmp .ugt (BitVec.ofNat 64 (pos0 + bs.length))
      (BitVec.ofNat 64 q) = (1 : BitVec 1) := by
    have hdead := flatValidateBody_while_stop_dead (bs := bs) (ps := ps) (pos0 := pos0)
      (k := k) (q := q) hq hlist (by omega) hpos0len
    simp only [evalICmp]
    rw [hdead]
    rfl
  have hicmpI : evalInstr flatValidateCalls (withEnv env4 t)
      (.icmp "%cmp1.not" (IPred.ugt) 64 (Operand.reg "%add") (Operand.reg "%conv"))
      = some (withEnv env5 t) := by
    have haddl : lookupName env4 "%add"
        = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
      simp only [env4, env3, env2, env1, env0]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      exact hadd
    refine n8_evalInstr_icmp_imm env4 t "%cmp1.not" (IPred.ugt) 64 "%add"
      (BitVec.ofNat 64 (pos0 + bs.length)) (BitVec.ofNat 64 q) (1 : BitVec 1) haddl ?_
    rw [hcmp]
  have hrest : denoteCode flatValidateCalls
      [Instr.gep "%arrayidx" (Ty.int 32) (Operand.reg "%xp") (Operand.reg "%k.0267"),
       Instr.load "%1" (Ty.int 32) (Operand.reg "%arrayidx"),
       Instr.zext "%conv" 32 64 (Operand.reg "%1"),
       Instr.icmp "%cmp1.not" (IPred.ugt) 64 (Operand.reg "%add")
         (Operand.reg "%conv")] (withEnv env1 t)
      = some (withEnv env5 t) := by
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hgepI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hloadI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hzextI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hcode : denoteCode flatValidateCalls flatValidateBodyWhileBodyInstrs t
      = some (withEnv env5 t) := by
    rw [show flatValidateBodyWhileBodyInstrs =
        Instr.phi "%k.0267" (Ty.int 64) [("cleanup131", Operand.reg "%k.7"),
          ("entry", Operand.reg "%0")] ::
         [Instr.gep "%arrayidx" (Ty.int 32) (Operand.reg "%xp") (Operand.reg "%k.0267"),
          Instr.load "%1" (Ty.int 32) (Operand.reg "%arrayidx"),
          Instr.zext "%conv" 32 64 (Operand.reg "%1"),
          Instr.icmp "%cmp1.not" (IPred.ugt) 64 (Operand.reg "%add")
            (Operand.reg "%conv")] from rfl]
    rcases hpre with ⟨hp, hv⟩ | ⟨hp, hv⟩
    · have hsel := JsonEntrySteps.denoteCode_phi1 (calls := flatValidateCalls)
        (env := env0) (s := t) (d := "%k.0267") (ty := Ty.int 64)
        (inc := [("cleanup131", Operand.reg "%k.7"), ("entry", Operand.reg "%0")])
        (is := [Instr.gep "%arrayidx" (Ty.int 32) (Operand.reg "%xp") (Operand.reg "%k.0267"),
         Instr.load "%1" (Ty.int 32) (Operand.reg "%arrayidx"),
         Instr.zext "%conv" 32 64 (Operand.reg "%1"),
         Instr.icmp "%cmp1.not" (IPred.ugt) 64 (Operand.reg "%add")
           (Operand.reg "%conv")])
        (p := "entry") (op := Operand.reg "%0") (v := vk)
        (hpre := hp) (hinc := by decide)
        (hop := by
          simpa [env0, vk] using
            (JsonEntrySteps.evalOperand_reg_of env0 t "%0" vk hv (by simp [vk])))
        (hst := by decide)
      exact hsel.trans hrest
    · have hsel := JsonEntrySteps.denoteCode_phi1 (calls := flatValidateCalls)
        (env := env0) (s := t) (d := "%k.0267") (ty := Ty.int 64)
        (inc := [("cleanup131", Operand.reg "%k.7"), ("entry", Operand.reg "%0")])
        (is := [Instr.gep "%arrayidx" (Ty.int 32) (Operand.reg "%xp") (Operand.reg "%k.0267"),
         Instr.load "%1" (Ty.int 32) (Operand.reg "%arrayidx"),
         Instr.zext "%conv" 32 64 (Operand.reg "%1"),
         Instr.icmp "%cmp1.not" (IPred.ugt) 64 (Operand.reg "%add")
           (Operand.reg "%conv")])
        (p := "cleanup131") (op := Operand.reg "%k.7") (v := vk)
        (hpre := hp) (hinc := by decide)
        (hop := by
          simpa [env0, vk] using
            (JsonEntrySteps.evalOperand_reg_of env0 t "%k.7" vk hv (by simp [vk])))
        (hst := by decide)
      exact hsel.trans hrest
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env5 t)
        (Term.condbr (Operand.reg "%cmp1.not") "if.end" "cleanup134") :=
    n8_step_of t "while.body"
      ⟨"while.body", flatValidateBodyWhileBodyInstrs,
        Term.condbr (Operand.reg "%cmp1.not") "if.end" "cleanup134"⟩
      (withEnv env5 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_while_body hcode
  have hlook : evalOperand (withEnv env5 t) (.reg "%cmp1.not")
      = some (.int 1 (1 : BitVec 1)) := by
    refine LeanLLVM.evalOperand_reg_of (s := withEnv env5 t) ?_
    simp [env5, lookupName_cons_self]
  let s' : State := { withEnv env5 t with pc := "if.end", pre := some (withEnv env5 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, hlook, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env5 t).pc = some "while.body"
    show some t.pc = some "while.body"
    rw [hpc]
  · rfl

private theorem n8_ifEnd_step
    {bs : List UInt8} {p pos0 : Nat} {k : Nat} {q : Nat} {b : UInt8} (t : State)
    (hpc : t.pc = "if.end")
    (hk : lookupName t.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)))
    (hconv : lookupName t.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hpos0 : lookupName t.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)))
    (hp : lookupName t.env "%p" = some (.ptr p))
    (hbytes : readBytes t.mem p bs.length = some bs)
    (hb : bs[q - pos0]? = some b)
    (hpos0q : pos0 ≤ q) (hq32 : q < 2 ^ 32) (hctl : IsControlB b = false) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "if.end8" ∧ s'.pre = some "if.end" ∧ s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp5", .int 1 (0 : BitVec 1)),
                ("%2", .int 8 (BitVec.ofNat 8 b.toNat)),
                ("%arrayidx3", .ptr (p + (q - pos0))),
                ("%sub", .int 64 (BitVec.ofNat 64 (q - pos0))),
                ("%inc", .int 64 (BitVec.ofNat 64 (k + 1)))] ++ t.env := by
  have hbyte : readBytes t.mem (p + (q - pos0)) 1 = some [b] :=
    n8_readBytes_byte_of hbytes hb
  have hload : loadValue t.mem (.int 8) (p + (q - pos0))
      = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    rw [n8_loadValue_i8_of_readBytes hbyte, n8_bytesToNat_single]
  let env0 : Env := t.env
  let vinc : Value := .int 64 (BitVec.ofNat 64 (k + 1))
  let vsub : Value := .int 64 (BitVec.ofNat 64 (q - pos0))
  let v2 : Value := .int 8 (BitVec.ofNat 8 b.toNat)
  let env1 : Env := ("%inc", vinc) :: env0
  let env2 : Env := ("%sub", vsub) :: env1
  let env3 : Env := ("%arrayidx3", .ptr (p + (q - pos0))) :: env2
  let env4 : Env := ("%2", v2) :: env3
  let env5 : Env := ("%cmp5", .int 1 (0 : BitVec 1)) :: env4
  have hincI : evalInstr flatValidateCalls (withEnv env0 t)
      (.binop "%inc" (BinOp.add) 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000001#64)))
      = some (withEnv env1 t) := by
    refine n8_evalInstr_binop_imm env0 t "%inc" "%k.0267" (BinOp.add) 64
      (BitVec.ofNat 64 k) 0x1#64 ((BitVec.ofNat 64 k + 0x1#64).toNat)
      (BitVec.ofNat 64 (k + 1)) ?_ ?_ ?_
    · simpa [env0] using hk
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_add k 1
  have hsubI : evalInstr flatValidateCalls (withEnv env1 t)
      (.binop "%sub" (BinOp.sub) 64 (Operand.reg "%conv") (Operand.reg "%pos0"))
      = some (withEnv env2 t) := by
    have hconv1 : lookupName env1 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
      simp only [env1, env0, lookupName_cons_ne]; exact hconv
    have hpos01 : lookupName env1 "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
      simp only [env1, env0, lookupName_cons_ne]; exact hpos0
    refine n8_evalInstr_binop_reg env1 t "%sub" "%conv" "%pos0" (BinOp.sub) 64
      (BitVec.ofNat 64 q) (BitVec.ofNat 64 pos0)
      ((BitVec.ofNat 64 q - BitVec.ofNat 64 pos0).toNat)
      (BitVec.ofNat 64 (q - pos0)) hconv1 hpos01 ?_ ?_
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_sub hpos0q (by omega)
  have hgepI : evalInstr flatValidateCalls (withEnv env2 t)
      (.gep "%arrayidx3" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%sub"))
      = some (withEnv env3 t) := by
    have hp2 : lookupName env2 "%p" = some (.ptr p) := by
      simp only [env2, env1, env0, lookupName_cons_ne]; exact hp
    have hsub2 : lookupName env2 "%sub" = some vsub := by
      simp [env2, lookupName_cons_self, vsub]
    refine n8_evalInstr_gep_reg env2 t "%arrayidx3" "%p" "%sub" (Ty.int 8) p
      (BitVec.ofNat 64 (q - pos0)) (p + (q - pos0)) hp2 ?_ ?_ ?_
    · simpa [vsub] using hsub2
    · rw [JsonEntrySteps.toNat_ofNat64 (q - pos0) (by omega)]; omega
    · rw [JsonEntrySteps.toNat_ofNat64 (q - pos0) (by omega)]; simp [Ty.sizeBytes]
  have hloadI : evalInstr flatValidateCalls (withEnv env3 t)
      (.load "%2" (Ty.int 8) (Operand.reg "%arrayidx3")) = some (withEnv env4 t) := by
    have ha3 : lookupName env3 "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
      simp [env3, lookupName_cons_self]
    exact n8_evalInstr_load_i8 env3 t "%2" "%arrayidx3" (p + (q - pos0))
      (BitVec.ofNat 8 b.toNat) ha3 hload
  have hctl' : evalICmp .ult (BitVec.ofNat 8 b.toNat) (0x20#8) = (0 : BitVec 1) :=
    n8_icmp_ult8_false hctl
  have hicmpI : evalInstr flatValidateCalls (withEnv env4 t)
      (.icmp "%cmp5" (IPred.ult) 8 (Operand.reg "%2") (Operand.imm (Const.int 8 0x20#8)))
      = some (withEnv env5 t) := by
    have h2l : lookupName env4 "%2" = some v2 := by
      simp [env4, lookupName_cons_self, v2]
    refine n8_evalInstr_icmp_imm env4 t "%cmp5" (IPred.ult) 8 "%2"
      (BitVec.ofNat 8 b.toNat) (0x20#8) (0 : BitVec 1) ?_ ?_
    · simpa [v2] using h2l
    · exact hctl'
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEndInstrs t
      = some (withEnv env5 t) := by
    rw [show flatValidateBodyIfEndInstrs =
        [Instr.binop "%inc" (BinOp.add) 64 (Operand.reg "%k.0267")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.binop "%sub" (BinOp.sub) 64 (Operand.reg "%conv") (Operand.reg "%pos0"),
         Instr.gep "%arrayidx3" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%sub"),
         Instr.load "%2" (Ty.int 8) (Operand.reg "%arrayidx3"),
         Instr.icmp "%cmp5" (IPred.ult) 8 (Operand.reg "%2")
           (Operand.imm (Const.int 8 0x20#8))] from rfl]
    show denoteCode flatValidateCalls
        [Instr.binop "%inc" (BinOp.add) 64 (Operand.reg "%k.0267")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.binop "%sub" (BinOp.sub) 64 (Operand.reg "%conv") (Operand.reg "%pos0"),
         Instr.gep "%arrayidx3" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%sub"),
         Instr.load "%2" (Ty.int 8) (Operand.reg "%arrayidx3"),
         Instr.icmp "%cmp5" (IPred.ult) 8 (Operand.reg "%2")
           (Operand.imm (Const.int 8 0x20#8))] (withEnv env0 t) = some (withEnv env5 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hincI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hsubI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hgepI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hloadI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env5 t)
        (Term.condbr (Operand.reg "%cmp5") "cleanup134.sink.split" "if.end8") :=
    n8_step_of t "if.end"
      ⟨"if.end", flatValidateBodyIfEndInstrs,
        Term.condbr (Operand.reg "%cmp5") "cleanup134.sink.split" "if.end8"⟩
      (withEnv env5 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_if_end hcode
  have hlook : evalOperand (withEnv env5 t) (.reg "%cmp5")
      = some (.int 1 (0 : BitVec 1)) := by
    refine LeanLLVM.evalOperand_reg_of (s := withEnv env5 t) ?_
    simp [env5, lookupName_cons_self]
  let s' : State := { withEnv env5 t with pc := "if.end8", pre := some (withEnv env5 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, hlook, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env5 t).pc = some "if.end"
    show some t.pc = some "if.end"
    rw [hpc]
  · rfl


private theorem n8_ifEnd8_step {b : UInt8} (t : State)
    (hpc : t.pc = "if.end8")
    (h2 : lookupName t.env "%2" = some (.int 8 (BitVec.ofNat 8 b.toNat)))
    (hb : b = 0x5C) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "lor.lhs.false" ∧ s'.pre = some "if.end8" ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp11.not", .int 1 (1 : BitVec 1))] ++ t.env := by
  subst hb
  let env1 : Env := ("%cmp11.not", .int 1 (1 : BitVec 1)) :: t.env
  have hbit : evalICmp .eq (BitVec.ofNat 8 (0x5C : UInt8).toNat) (0x5C#8) = (1 : BitVec 1) := by
    decide
  have hicmpI : evalInstr flatValidateCalls (withEnv t.env t)
      (.icmp "%cmp11.not" (IPred.eq) 8 (Operand.reg "%2") (Operand.imm (Const.int 8 0x5C#8)))
      = some (withEnv env1 t) :=
    n8_evalInstr_icmp_imm t.env t "%cmp11.not" (IPred.eq) 8 "%2"
      (BitVec.ofNat 8 (0x5C : UInt8).toNat) (0x5C#8) (1 : BitVec 1) h2 hbit
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd8Instrs t
      = some (withEnv env1 t) := by
    rw [show flatValidateBodyIfEnd8Instrs =
        [Instr.icmp "%cmp11.not" (IPred.eq) 8 (Operand.reg "%2")
          (Operand.imm (Const.int 8 0x5C#8))] from rfl]
    show denoteCode flatValidateCalls
        [Instr.icmp "%cmp11.not" (IPred.eq) 8 (Operand.reg "%2")
          (Operand.imm (Const.int 8 0x5C#8))] (withEnv t.env t) = some (withEnv env1 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env1 t)
        (Term.condbr (Operand.reg "%cmp11.not") "lor.lhs.false" "cleanup134.sink.split") :=
    n8_step_of t "if.end8"
      ⟨"if.end8", flatValidateBodyIfEnd8Instrs,
        Term.condbr (Operand.reg "%cmp11.not") "lor.lhs.false" "cleanup134.sink.split"⟩
      (withEnv env1 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_if_end8 hcode
  have hlook : evalOperand (withEnv env1 t) (.reg "%cmp11.not")
      = some (.int 1 (1 : BitVec 1)) := by
    refine LeanLLVM.evalOperand_reg_of (s := withEnv env1 t) ?_
    simp [env1, lookupName_cons_self]
  let s' : State := { withEnv env1 t with pc := "lor.lhs.false", pre := some (withEnv env1 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, hlook, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env1 t).pc = some "if.end8"
    show some t.pc = some "if.end8"
    rw [hpc]
  · rfl

private theorem n8_lorLhsFalse_step {bs : List UInt8} {pos0 q : Nat} (t : State)
    (hpc : t.pc = "lor.lhs.false")
    (hsub : lookupName t.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen : lookupName t.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hq32 : q < 2 ^ 32) (hbs64 : bs.length < 2 ^ 64)
    {c1 : UInt8} (hc1 : bs[q - pos0 + 1]? = some c1) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "if.end17" ∧ s'.pre = some "lor.lhs.false" ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp14.not", .int 1 (1 : BitVec 1)),
                ("%add13", .int 64 (BitVec.ofNat 64 (q - pos0 + 1)))] ++ t.env := by
  let env1 : Env := ("%add13", .int 64 (BitVec.ofNat 64 (q - pos0 + 1))) :: t.env
  let env2 : Env := ("%cmp14.not", .int 1 (1 : BitVec 1)) :: env1
  have haddI : evalInstr flatValidateCalls (withEnv t.env t)
      (.binop "%add13" (BinOp.add) 64 (Operand.reg "%sub")
        (Operand.imm (Const.int 64 0x0000000000000001#64)))
      = some (withEnv env1 t) := by
    refine n8_evalInstr_binop_imm t.env t "%add13" "%sub" (BinOp.add) 64
      (BitVec.ofNat 64 (q - pos0)) 0x1#64 ((BitVec.ofNat 64 (q - pos0) + 0x1#64).toNat)
      (BitVec.ofNat 64 (q - pos0 + 1)) hsub ?_ ?_
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_add (q - pos0) 1
  have hlt : q - pos0 + 1 < bs.length := lt_length_of_getElem?_eq_some hc1
  have hcmp : evalICmp .ult (BitVec.ofNat 64 (q - pos0 + 1)) (BitVec.ofNat 64 bs.length)
      = (1 : BitVec 1) := by
    simp only [evalICmp]
    rw [n8_ult_ofNat64 (q - pos0 + 1) bs.length (by omega) hbs64 hlt]
    rfl
  have hicmpI : evalInstr flatValidateCalls (withEnv env1 t)
      (.icmp "%cmp14.not" (IPred.ult) 64 (Operand.reg "%add13") (Operand.reg "%len"))
      = some (withEnv env2 t) := by
    have hlen1 : lookupName env1 "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
      simp only [env1]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact hlen
    have hadd1 : lookupName env1 "%add13"
        = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
      simp [env1, lookupName_cons_self]
    exact n8_evalInstr_icmp_reg env1 t "%cmp14.not" (IPred.ult) 64 "%add13" "%len"
      (BitVec.ofNat 64 (q - pos0 + 1)) (BitVec.ofNat 64 bs.length) (1 : BitVec 1)
      hadd1 hlen1 hcmp
  have hcode : denoteCode flatValidateCalls flatValidateBodyLorLhsFalseInstrs t
      = some (withEnv env2 t) := by
    rw [show flatValidateBodyLorLhsFalseInstrs =
        [Instr.binop "%add13" (BinOp.add) 64 (Operand.reg "%sub")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.icmp "%cmp14.not" (IPred.ult) 64 (Operand.reg "%add13")
           (Operand.reg "%len")] from rfl]
    show denoteCode flatValidateCalls
        [Instr.binop "%add13" (BinOp.add) 64 (Operand.reg "%sub")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.icmp "%cmp14.not" (IPred.ult) 64 (Operand.reg "%add13")
           (Operand.reg "%len")] (withEnv t.env t) = some (withEnv env2 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ haddI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env2 t)
        (Term.condbr (Operand.reg "%cmp14.not") "if.end17" "cleanup134.sink.split") :=
    n8_step_of t "lor.lhs.false"
      ⟨"lor.lhs.false", flatValidateBodyLorLhsFalseInstrs,
        Term.condbr (Operand.reg "%cmp14.not") "if.end17" "cleanup134.sink.split"⟩
      (withEnv env2 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_lor_lhs_false hcode
  have hlook : evalOperand (withEnv env2 t) (.reg "%cmp14.not")
      = some (.int 1 (1 : BitVec 1)) := by
    refine LeanLLVM.evalOperand_reg_of (s := withEnv env2 t) ?_
    simp [env2, lookupName_cons_self]
  let s' : State := { withEnv env2 t with pc := "if.end17", pre := some (withEnv env2 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, hlook, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env2 t).pc = some "lor.lhs.false"
    show some t.pc = some "lor.lhs.false"
    rw [hpc]
  · rfl

private theorem n8_ifEnd17_step {bs : List UInt8} {p pos0 q : Nat} (t : State)
    (hpc : t.pc = "if.end17")
    (hp : lookupName t.env "%p" = some (.ptr p))
    (hadd13 : lookupName t.env "%add13" = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))))
    (hbytes : readBytes t.mem p bs.length = some bs)
    (hq32 : q < 2 ^ 32)
    {c1 : UInt8} (hc1 : bs[q - pos0 + 1]? = some c1) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "NodeBlock27" ∧ s'.pre = some "if.end17" ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%3", .int 8 (BitVec.ofNat 8 c1.toNat)),
                ("%arrayidx19", .ptr (p + (q - pos0 + 1)))] ++ t.env := by
  have hbyte : readBytes t.mem (p + (q - pos0 + 1)) 1 = some [c1] :=
    n8_readBytes_byte_of hbytes hc1
  have hload : loadValue t.mem (.int 8) (p + (q - pos0 + 1))
      = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
    rw [n8_loadValue_i8_of_readBytes hbyte, n8_bytesToNat_single]
  let env1 : Env := ("%arrayidx19", .ptr (p + (q - pos0 + 1))) :: t.env
  let env2 : Env := ("%3", .int 8 (BitVec.ofNat 8 c1.toNat)) :: env1
  have hgepI : evalInstr flatValidateCalls (withEnv t.env t)
      (.gep "%arrayidx19" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%add13"))
      = some (withEnv env1 t) := by
    refine n8_evalInstr_gep_reg t.env t "%arrayidx19" "%p" "%add13" (Ty.int 8) p
      (BitVec.ofNat 64 (q - pos0 + 1)) (p + (q - pos0 + 1)) hp hadd13 ?_ ?_
    · rw [JsonEntrySteps.toNat_ofNat64 (q - pos0 + 1) (by omega)]; omega
    · rw [JsonEntrySteps.toNat_ofNat64 (q - pos0 + 1) (by omega)]; simp [Ty.sizeBytes]
  have hloadI : evalInstr flatValidateCalls (withEnv env1 t)
      (.load "%3" (Ty.int 8) (Operand.reg "%arrayidx19")) = some (withEnv env2 t) := by
    have ha19 : lookupName env1 "%arrayidx19" = some (.ptr (p + (q - pos0 + 1))) := by
      simp [env1, lookupName_cons_self]
    exact n8_evalInstr_load_i8 env1 t "%3" "%arrayidx19" (p + (q - pos0 + 1))
      (BitVec.ofNat 8 c1.toNat) ha19 hload
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd17Instrs t
      = some (withEnv env2 t) := by
    rw [show flatValidateBodyIfEnd17Instrs =
        [Instr.gep "%arrayidx19" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%add13"),
         Instr.load "%3" (Ty.int 8) (Operand.reg "%arrayidx19")] from rfl]
    show denoteCode flatValidateCalls
        [Instr.gep "%arrayidx19" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%add13"),
         Instr.load "%3" (Ty.int 8) (Operand.reg "%arrayidx19")] (withEnv t.env t)
        = some (withEnv env2 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hgepI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hloadI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env2 t) (Term.br "NodeBlock27") :=
    n8_step_of t "if.end17"
      ⟨"if.end17", flatValidateBodyIfEnd17Instrs, Term.br "NodeBlock27"⟩
      (withEnv env2 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_if_end17 hcode
  let s' : State := { withEnv env2 t with pc := "NodeBlock27", pre := some (withEnv env2 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env2 t).pc = some "if.end17"
    show some t.pc = some "if.end17"
    rw [hpc]
  · rfl


private theorem n8_prefix_to_switch
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b c1 : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1) :
    ∃ t : State, (∀ j, runFuel flatValidateCalls (5 + j) flatValidateBodyBody s
        = runFuel flatValidateCalls j flatValidateBodyBody t) ∧
      t.pc = "NodeBlock27" ∧ t.mem = s.mem ∧ t.next = s.next ∧
      lookupName t.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) ∧
      lookupName t.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName t.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) ∧
      lookupName t.env "%xj" = some (.ptr xj) ∧
      lookupName t.env "%p" = some (.ptr p) ∧
      lookupName t.env "%xp" = some (.ptr xp) ∧
      lookupName t.env "%reason" = some (.ptr reason) ∧
      lookupName t.env "%off" = some (.ptr off) ∧
      lookupName t.env "%lo" = some (.ptr next) ∧
      lookupName t.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) ∧
      lookupName t.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName t.env "%add" = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hqle : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbs_s : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (ws := wordBytes 4 sl) (n := bs.length)
      (by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  have hxp_s : readBytes s.mem xp (4 * ps.length) = some (positionsBytes 4 ps) := by
    rw [hmem, n8_readBytes_writeBytes_apart (ws := wordBytes 4 sl) (n := 4 * ps.length)
      (by simpa [wordBytes, natToBytes_length] using hnxp2)]
    exact hxp0
  obtain ⟨s1, hstep1, h1pc, h1pre, h1mem, h1next, h1env⟩ :=
    n8_whileBody_step s hpc hpre hadd hxpv hxp_s hlist hq hqle hklt hpslt hpos0len
  have s1k : lookupName s1.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s1conv : lookupName s1.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s1add : lookupName s1.env "%add"
      = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hadd
  have s1p : lookupName s1.env "%p" = some (.ptr p) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have s1pos0 : lookupName s1.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have s1len : lookupName s1.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlenv
  obtain ⟨s2, hstep2, h2pc, h2pre, h2mem, h2next, h2env⟩ :=
    n8_ifEnd_step (bs := bs) (p := p) (q := q) (b := b) s1 h1pc s1k s1conv s1pos0 s1p
      (by rw [h1mem]; exact hbs_s) hb hpos0q hqle hctl
  have s2inc : lookupName s2.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s2sub : lookupName s2.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s2two : lookupName s2.env "%2" = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s2len : lookupName s2.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s1len
  have s2p : lookupName s2.env "%p" = some (.ptr p) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s1p
  have hb5 : b = 0x5C :=
    flatValidateBody_not_backslash_dead (List.mem_of_getElem? hq) hlist hb hctl
  obtain ⟨s3, hstep3, h3pc, h3pre, h3mem, h3next, h3env⟩ :=
    n8_ifEnd8_step (b := b) s2 h2pc s2two hb5
  have s3sub : lookupName s3.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2sub
  have s3len : lookupName s3.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2len
  have s3p : lookupName s3.env "%p" = some (.ptr p) := by
    rw [h3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2p
  have hbs64 : bs.length < 2 ^ 64 := by omega
  obtain ⟨s4, hstep4, h4pc, h4pre, h4mem, h4next, h4env⟩ :=
    n8_lorLhsFalse_step (bs := bs) (pos0 := pos0) (q := q) s3 h3pc s3sub s3len hqle hbs64 hc1
  have s4p : lookupName s4.env "%p" = some (.ptr p) := by
    rw [h4env, h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s1p
  have s4add13 : lookupName s4.env "%add13"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
    rw [h4env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbsmem : readBytes s4.mem p bs.length = some bs := by
    rw [h4mem, h3mem, h2mem, h1mem]; exact hbs_s
  obtain ⟨s5, hstep5, h5pc, h5pre, h5mem, h5next, h5env⟩ :=
    n8_ifEnd17_step (bs := bs) (p := p) (pos0 := pos0) (q := q) s4 h4pc s4p s4add13 hbsmem hqle hc1
  have s5three : lookupName s5.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
    rw [h5env]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_self]
  have s5inc : lookupName s5.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [h5env, h4env, h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s5xj : lookupName s5.env "%xj" = some (.ptr xj) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxjv
  have s5nxp : lookupName s5.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hnxpv
  have s5p : lookupName s5.env "%p" = some (.ptr p) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have s5xp : lookupName s5.env "%xp" = some (.ptr xp) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxpv
  have s5reason : lookupName s5.env "%reason" = some (.ptr reason) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hreasonv
  have s5off : lookupName s5.env "%off" = some (.ptr off) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hoffv
  have s5lo : lookupName s5.env "%lo" = some (.ptr next) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlov
  have s5pos0 : lookupName s5.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have s5len : lookupName s5.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlenv
  have s5add : lookupName s5.env "%add"
      = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hadd
  refine ⟨s5, ?_, h5pc, by rw [h5mem, h4mem, h3mem, h2mem, h1mem],
    by rw [h5next, h4next, h3next, h2next, h1next], s5three, s5inc, s5nxp, s5xj,
    s5p, s5xp, s5reason, s5off, s5lo, s5pos0, s5len, s5add⟩
  · intro j
    rw [show 5 + j = (4 + j) + 1 from by omega, n8_runFuel_jump_succ hstep1]
    rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hstep2]
    rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hstep3]
    rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hstep4]
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep5]


private def n8_jmp (t : State) (dd : String) (bit : BitVec 1) (pc pre : String) : State :=
  { t with pc := pc, pre := some pre, env := (dd, .int 1 bit) :: t.env }

private theorem n8_chainStep_one (t : State) (name dd src tgt1 tgt2 : String)
    (w : Nat) (pred : IPred) (kk v : BitVec w) (b : Block)
    (hpc : t.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some b)
    (hinstrs : b.instrs = [Instr.icmp dd pred w (.reg src) (.imm (.int w kk))])
    (hterm : b.term = Term.condbr (.reg dd) tgt1 tgt2)
    (hval : lookupName t.env src = some (.int w v))
    (hbit : evalICmp pred v kk = (1 : BitVec 1)) :
    step flatValidateCalls flatValidateBodyBody t =
      .jump (n8_jmp t dd (1 : BitVec 1) tgt1 name) := by
  have hop := LeanLLVM.evalOperand_reg_of (s := t) hval
  have hopLit : evalOperand t (.imm (.int w kk)) = some (.int w kk) := rfl
  have hinstr : evalInstr flatValidateCalls t (.icmp dd pred w (.reg src) (.imm (.int w kk)))
      = some (t.bind dd (.int 1 (1 : BitVec 1))) := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp hop hopLit, hbit]
  have hcode : denoteCode flatValidateCalls b.instrs t
      = some (t.bind dd (.int 1 (1 : BitVec 1))) := by
    rw [hinstrs, JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hinstr]
    rfl
  have hstep : step flatValidateCalls flatValidateBodyBody t
      = execTerm (t.bind dd (.int 1 (1 : BitVec 1))) b.term :=
    n8_step_of t name b (t.bind dd (.int 1 (1 : BitVec 1))) hpc hfind hcode
  rw [hstep, hterm]
  have hlook : evalOperand (t.bind dd (.int 1 (1 : BitVec 1))) (.reg dd)
      = some (.int 1 (1 : BitVec 1)) := by
    simp [evalOperand, State.bind]
  simp only [execTerm, hlook]
  simp [n8_jmp, State.bind, hpc]

private theorem n8_chainStep_zero (t : State) (name dd src tgt1 tgt2 : String)
    (w : Nat) (pred : IPred) (kk v : BitVec w) (b : Block)
    (hpc : t.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some b)
    (hinstrs : b.instrs = [Instr.icmp dd pred w (.reg src) (.imm (.int w kk))])
    (hterm : b.term = Term.condbr (.reg dd) tgt1 tgt2)
    (hval : lookupName t.env src = some (.int w v))
    (hbit : evalICmp pred v kk = (0 : BitVec 1)) :
    step flatValidateCalls flatValidateBodyBody t =
      .jump (n8_jmp t dd (0 : BitVec 1) tgt2 name) := by
  have hop := LeanLLVM.evalOperand_reg_of (s := t) hval
  have hopLit : evalOperand t (.imm (.int w kk)) = some (.int w kk) := rfl
  have hinstr : evalInstr flatValidateCalls t (.icmp dd pred w (.reg src) (.imm (.int w kk)))
      = some (t.bind dd (.int 1 (0 : BitVec 1))) := by
    rw [LeanLLVM.Refinement.BlockSemantics.evalInstr_icmp hop hopLit, hbit]
  have hcode : denoteCode flatValidateCalls b.instrs t
      = some (t.bind dd (.int 1 (0 : BitVec 1))) := by
    rw [hinstrs, JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hinstr]
    rfl
  have hstep : step flatValidateCalls flatValidateBodyBody t
      = execTerm (t.bind dd (.int 1 (0 : BitVec 1))) b.term :=
    n8_step_of t name b (t.bind dd (.int 1 (0 : BitVec 1))) hpc hfind hcode
  rw [hstep, hterm]
  have hlook : evalOperand (t.bind dd (.int 1 (0 : BitVec 1))) (.reg dd)
      = some (.int 1 (0 : BitVec 1)) := by
    simp [evalOperand, State.bind]
  simp only [execTerm, hlook]
  simp [n8_jmp, State.bind, hpc]

private def n8_chainCells : List String :=
  ["%Pivot28", "%Pivot10", "%Pivot8", "%Pivot", "%Pivot26", "%Pivot16", "%Pivot24",
   "%Pivot22", "%SwitchLeaf", "%SwitchLeaf2", "%SwitchLeaf4", "%SwitchLeaf6",
   "%SwitchLeaf12", "%SwitchLeaf14", "%SwitchLeaf18"]

private theorem n8_not_mem_map_of_forall {ds : List (String × Value)} {n : String}
    (h : ∀ x ∈ ds, x.1 ∈ n8_chainCells) (hn : n ∉ n8_chainCells) :
    n ∉ ds.map (·.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨x, hx, hx'⟩ := hm
  exact hn (hx' ▸ h x hx)

private theorem n8_chain_to_cleanup {c1 e : UInt8} (hs : simpleEscape c1 = some e)
    (t : State) (hpc : t.pc = "NodeBlock27")
    (h3 : lookupName t.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat))) :
    ∃ (s' : State) (ds : List (String × Value)) (L : String),
      L ∈ (["LeafBlock", "LeafBlock1", "LeafBlock3", "LeafBlock5", "LeafBlock11",
            "LeafBlock13", "LeafBlock17", "NodeBlock21"] : List String) ∧
      (∀ x ∈ ds, x.1 ∈ n8_chainCells) ∧
      s'.pc = "cleanup131" ∧ s'.pre = some L ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = ds ++ t.env ∧
      (∀ k', runFuel flatValidateCalls (4 + k') flatValidateBodyBody t
        = runFuel flatValidateCalls k' flatValidateBodyBody s') := by
  rcases simpleEscape_literal hs with hc | hc | hc | hc | hc | hc | hc | hc
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x22 : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 1 "NodeBlock9" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_one (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x22 : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x22 : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock9" := rfl
    let t2 : State := n8_jmp t1 "%Pivot10" 1 "NodeBlock" "NodeBlock9"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_one (t := t1) (name := "NodeBlock9") (dd := "%Pivot10") (src := "%3")
        (tgt1 := "NodeBlock") (tgt2 := "NodeBlock7") (w := 8) (pred := .slt)
        (kk := 0x5c#8) (v := (BitVec.ofNat 8 (0x22 : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock9)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x22 : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock" := rfl
    let t3 : State := n8_jmp t2 "%Pivot" 1 "LeafBlock" "NodeBlock"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_one (t := t2) (name := "NodeBlock") (dd := "%Pivot") (src := "%3")
        (tgt1 := "LeafBlock") (tgt2 := "LeafBlock1") (w := 8) (pred := .slt)
        (kk := 0x2f#8) (v := (BitVec.ofNat 8 (0x22 : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x22 : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf" 1 "cleanup131" "LeafBlock"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock") (dd := "%SwitchLeaf") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x22#8) (v := (BitVec.ofNat 8 (0x22 : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf", .int 1 (1 : BitVec 1)), ("%Pivot", .int 1 (1 : BitVec 1)), ("%Pivot10", .int 1 (1 : BitVec 1)), ("%Pivot28", .int 1 (1 : BitVec 1))], "LeafBlock", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x5c : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 1 "NodeBlock9" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_one (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x5c : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x5c : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock9" := rfl
    let t2 : State := n8_jmp t1 "%Pivot10" 0 "NodeBlock7" "NodeBlock9"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_zero (t := t1) (name := "NodeBlock9") (dd := "%Pivot10") (src := "%3")
        (tgt1 := "NodeBlock") (tgt2 := "NodeBlock7") (w := 8) (pred := .slt)
        (kk := 0x5c#8) (v := (BitVec.ofNat 8 (0x5c : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock9)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x5c : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock7" := rfl
    let t3 : State := n8_jmp t2 "%Pivot8" 1 "LeafBlock3" "NodeBlock7"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_one (t := t2) (name := "NodeBlock7") (dd := "%Pivot8") (src := "%3")
        (tgt1 := "LeafBlock3") (tgt2 := "LeafBlock5") (w := 8) (pred := .slt)
        (kk := 0x62#8) (v := (BitVec.ofNat 8 (0x5c : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock7)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x5c : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock3" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf4" 1 "cleanup131" "LeafBlock3"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock3") (dd := "%SwitchLeaf4") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x5c#8) (v := (BitVec.ofNat 8 (0x5c : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock3)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf4", .int 1 (1 : BitVec 1)), ("%Pivot8", .int 1 (1 : BitVec 1)), ("%Pivot10", .int 1 (0 : BitVec 1)), ("%Pivot28", .int 1 (1 : BitVec 1))], "LeafBlock3", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x2f : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 1 "NodeBlock9" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_one (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x2f : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x2f : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock9" := rfl
    let t2 : State := n8_jmp t1 "%Pivot10" 1 "NodeBlock" "NodeBlock9"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_one (t := t1) (name := "NodeBlock9") (dd := "%Pivot10") (src := "%3")
        (tgt1 := "NodeBlock") (tgt2 := "NodeBlock7") (w := 8) (pred := .slt)
        (kk := 0x5c#8) (v := (BitVec.ofNat 8 (0x2f : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock9)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x2f : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock" := rfl
    let t3 : State := n8_jmp t2 "%Pivot" 0 "LeafBlock1" "NodeBlock"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_zero (t := t2) (name := "NodeBlock") (dd := "%Pivot") (src := "%3")
        (tgt1 := "LeafBlock") (tgt2 := "LeafBlock1") (w := 8) (pred := .slt)
        (kk := 0x2f#8) (v := (BitVec.ofNat 8 (0x2f : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x2f : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock1" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf2" 1 "cleanup131" "LeafBlock1"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock1") (dd := "%SwitchLeaf2") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x2f#8) (v := (BitVec.ofNat 8 (0x2f : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock1)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf2", .int 1 (1 : BitVec 1)), ("%Pivot", .int 1 (0 : BitVec 1)), ("%Pivot10", .int 1 (1 : BitVec 1)), ("%Pivot28", .int 1 (1 : BitVec 1))], "LeafBlock1", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x62 : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 1 "NodeBlock9" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_one (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x62 : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x62 : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock9" := rfl
    let t2 : State := n8_jmp t1 "%Pivot10" 0 "NodeBlock7" "NodeBlock9"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_zero (t := t1) (name := "NodeBlock9") (dd := "%Pivot10") (src := "%3")
        (tgt1 := "NodeBlock") (tgt2 := "NodeBlock7") (w := 8) (pred := .slt)
        (kk := 0x5c#8) (v := (BitVec.ofNat 8 (0x62 : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock9)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x62 : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock7" := rfl
    let t3 : State := n8_jmp t2 "%Pivot8" 0 "LeafBlock5" "NodeBlock7"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_zero (t := t2) (name := "NodeBlock7") (dd := "%Pivot8") (src := "%3")
        (tgt1 := "LeafBlock3") (tgt2 := "LeafBlock5") (w := 8) (pred := .slt)
        (kk := 0x62#8) (v := (BitVec.ofNat 8 (0x62 : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock7)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x62 : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock5" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf6" 1 "cleanup131" "LeafBlock5"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock5") (dd := "%SwitchLeaf6") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x62#8) (v := (BitVec.ofNat 8 (0x62 : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock5)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf6", .int 1 (1 : BitVec 1)), ("%Pivot8", .int 1 (0 : BitVec 1)), ("%Pivot10", .int 1 (0 : BitVec 1)), ("%Pivot28", .int 1 (1 : BitVec 1))], "LeafBlock5", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x66 : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 0 "NodeBlock25" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_zero (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x66 : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x66 : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock25" := rfl
    let t2 : State := n8_jmp t1 "%Pivot26" 1 "NodeBlock15" "NodeBlock25"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_one (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
        (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
        (kk := 0x72#8) (v := (BitVec.ofNat 8 (0x66 : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x66 : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock15" := rfl
    let t3 : State := n8_jmp t2 "%Pivot16" 1 "LeafBlock11" "NodeBlock15"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_one (t := t2) (name := "NodeBlock15") (dd := "%Pivot16") (src := "%3")
        (tgt1 := "LeafBlock11") (tgt2 := "LeafBlock13") (w := 8) (pred := .slt)
        (kk := 0x6e#8) (v := (BitVec.ofNat 8 (0x66 : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock15)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x66 : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock11" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf12" 1 "cleanup131" "LeafBlock11"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock11") (dd := "%SwitchLeaf12") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x66 : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock11)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf12", .int 1 (1 : BitVec 1)), ("%Pivot16", .int 1 (1 : BitVec 1)), ("%Pivot26", .int 1 (1 : BitVec 1)), ("%Pivot28", .int 1 (0 : BitVec 1))], "LeafBlock11", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x6e : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 0 "NodeBlock25" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_zero (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x6e : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x6e : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock25" := rfl
    let t2 : State := n8_jmp t1 "%Pivot26" 1 "NodeBlock15" "NodeBlock25"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_one (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
        (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
        (kk := 0x72#8) (v := (BitVec.ofNat 8 (0x6e : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x6e : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock15" := rfl
    let t3 : State := n8_jmp t2 "%Pivot16" 0 "LeafBlock13" "NodeBlock15"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_zero (t := t2) (name := "NodeBlock15") (dd := "%Pivot16") (src := "%3")
        (tgt1 := "LeafBlock11") (tgt2 := "LeafBlock13") (w := 8) (pred := .slt)
        (kk := 0x6e#8) (v := (BitVec.ofNat 8 (0x6e : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock15)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x6e : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock13" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf14" 1 "cleanup131" "LeafBlock13"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock13") (dd := "%SwitchLeaf14") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x6e#8) (v := (BitVec.ofNat 8 (0x6e : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock13)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf14", .int 1 (1 : BitVec 1)), ("%Pivot16", .int 1 (0 : BitVec 1)), ("%Pivot26", .int 1 (1 : BitVec 1)), ("%Pivot28", .int 1 (0 : BitVec 1))], "LeafBlock13", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x72 : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 0 "NodeBlock25" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_zero (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x72 : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x72 : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock25" := rfl
    let t2 : State := n8_jmp t1 "%Pivot26" 0 "NodeBlock23" "NodeBlock25"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_zero (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
        (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
        (kk := 0x72#8) (v := (BitVec.ofNat 8 (0x72 : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x72 : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock23" := rfl
    let t3 : State := n8_jmp t2 "%Pivot24" 1 "LeafBlock17" "NodeBlock23"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_one (t := t2) (name := "NodeBlock23") (dd := "%Pivot24") (src := "%3")
        (tgt1 := "LeafBlock17") (tgt2 := "NodeBlock21") (w := 8) (pred := .slt)
        (kk := 0x74#8) (v := (BitVec.ofNat 8 (0x72 : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock23)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x72 : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "LeafBlock17" := rfl
    let t4 : State := n8_jmp t3 "%SwitchLeaf18" 1 "cleanup131" "LeafBlock17"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "LeafBlock17") (dd := "%SwitchLeaf18") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
        (kk := 0x72#8) (v := (BitVec.ofNat 8 (0x72 : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock17)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%SwitchLeaf18", .int 1 (1 : BitVec 1)), ("%Pivot24", .int 1 (1 : BitVec 1)), ("%Pivot26", .int 1 (0 : BitVec 1)), ("%Pivot28", .int 1 (0 : BitVec 1))], "LeafBlock17", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]
  · subst hc
    let t0 : State := t
    have h3_0 : lookupName t0.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x74 : UInt8).toNat)) := h3
    let t1 : State := n8_jmp t0 "%Pivot28" 0 "NodeBlock25" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t0 = .jump t1 :=
      n8_chainStep_zero (t := t0) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x74 : UInt8).toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_0) (hbit := by decide)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x74 : UInt8).toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_0
    have hpc1 : t1.pc = "NodeBlock25" := rfl
    let t2 : State := n8_jmp t1 "%Pivot26" 0 "NodeBlock23" "NodeBlock25"
    have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
      n8_chainStep_zero (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
        (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
        (kk := 0x72#8) (v := (BitVec.ofNat 8 (0x74 : UInt8).toNat)) (hpc := hpc1)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
    have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x74 : UInt8).toNat)) := by
      simp only [t2, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_1
    have hpc2 : t2.pc = "NodeBlock23" := rfl
    let t3 : State := n8_jmp t2 "%Pivot24" 0 "NodeBlock21" "NodeBlock23"
    have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
      n8_chainStep_zero (t := t2) (name := "NodeBlock23") (dd := "%Pivot24") (src := "%3")
        (tgt1 := "LeafBlock17") (tgt2 := "NodeBlock21") (w := 8) (pred := .slt)
        (kk := 0x74#8) (v := (BitVec.ofNat 8 (0x74 : UInt8).toNat)) (hpc := hpc2)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock23)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
    have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x74 : UInt8).toNat)) := by
      simp only [t3, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3_2
    have hpc3 : t3.pc = "NodeBlock21" := rfl
    let t4 : State := n8_jmp t3 "%Pivot22" 1 "cleanup131" "NodeBlock21"
    have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
      n8_chainStep_one (t := t3) (name := "NodeBlock21") (dd := "%Pivot22") (src := "%3")
        (tgt1 := "cleanup131") (tgt2 := "LeafBlock19") (w := 8) (pred := .slt)
        (kk := 0x75#8) (v := (BitVec.ofNat 8 (0x74 : UInt8).toNat)) (hpc := hpc3)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock21)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
    refine ⟨t4, [("%Pivot22", .int 1 (1 : BitVec 1)), ("%Pivot24", .int 1 (0 : BitVec 1)), ("%Pivot26", .int 1 (0 : BitVec 1)), ("%Pivot28", .int 1 (0 : BitVec 1))], "NodeBlock21", by decide, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [n8_chainCells]
    · intro k'
      rw [show 4 + k' = (3 + k') + 1 from by omega, n8_runFuel_jump_succ hs1]
      rw [show 3 + k' = (2 + k') + 1 from by omega, n8_runFuel_jump_succ hs2]
      rw [show 2 + k' = (1 + k') + 1 from by omega, n8_runFuel_jump_succ hs3]
      rw [show 1 + k' = k' + 1 from by omega, n8_runFuel_jump_succ hs4]

private theorem n8_cleanupHead_of_chain
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl j : Nat} {t : State} {s' : State} {ds : List (String × Value)}
    {L : String}
    (hL : L ∈ (["LeafBlock", "LeafBlock1", "LeafBlock3", "LeafBlock5", "LeafBlock11",
            "LeafBlock13", "LeafBlock17", "NodeBlock21"] : List String))
    (hcells : ∀ x ∈ ds, x.1 ∈ n8_chainCells)
    (hpc : s'.pc = "cleanup131") (hpre : s'.pre = some L)
    (hmem : t.mem = writeBytes mem0 next (wordBytes 4 sl)) (hnext : t.next = next + 4)
    (hmem' : s'.mem = t.mem) (hnext' : s'.next = t.next)
    (henv : s'.env = ds ++ t.env)
    (hinc : lookupName t.env "%inc" = some (.int 64 (BitVec.ofNat 64 j)))
    (hnxp : lookupName t.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)))
    (hxjv : lookupName t.env "%xj" = some (.ptr xj))
    (hpv : lookupName t.env "%p" = some (.ptr p))
    (hxpv : lookupName t.env "%xp" = some (.ptr xp))
    (hreasonv : lookupName t.env "%reason" = some (.ptr reason))
    (hoffv : lookupName t.env "%off" = some (.ptr off))
    (hlov : lookupName t.env "%lo" = some (.ptr next))
    (hpos0v : lookupName t.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)))
    (hlenv : lookupName t.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hadd : lookupName t.env "%add" = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length)))) :
    FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl j s' := by
  have lk : ∀ {n : String} {v : Value}, n ∉ n8_chainCells → lookupName t.env n = some v →
      lookupName s'.env n = some v := by
    intro n v hn hv
    rw [henv, n8_lookupName_append_of_not_mem ds t.env n
      (n8_not_mem_map_of_forall hcells hn)]
    exact hv
  exact ⟨hpc, by rw [hmem', hmem], by rw [hnext', hnext],
    Or.inr ⟨⟨L, hL, hpre⟩, lk (by decide) hinc⟩,
    lk (by decide) hnxp, lk (by decide) hxjv, lk (by decide) hpv, lk (by decide) hxpv,
    lk (by decide) hreasonv, lk (by decide) hoffv, lk (by decide) hlov,
    lk (by decide) hpos0v, lk (by decide) hlenv, lk (by decide) hadd⟩

theorem flatValidateBody_arm_simple
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k k0 : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 k)
    {q : Nat} {b c1 e : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1)
    (hsimple : simpleEscape c1 = some e) :
    ∃ n s', n ≤ flatValidateBodyArmBound ∧
      (∀ k', runFuel flatValidateCalls (n + k') flatValidateBodyBody s
        = runFuel flatValidateCalls k' flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl (k + 1) s' := by
  obtain ⟨t, hrun1, htpc, htmem, htnext, ht3, htinc, htnxp, htxj, htp, htxp,
    htreason, htoff, htlo, htpos0, htlen, htadd⟩ :=
    n8_prefix_to_switch hhead hhyps hq hb hctl hc1
  obtain ⟨s', ds, L, hL, hcells, hpc, hpre, hmem, hnext, henv, hrun2⟩ :=
    n8_chain_to_cleanup hsimple t htpc ht3
  have hmem0 : s.mem = writeBytes mem0 next (wordBytes 4 sl) := by
    obtain ⟨-, hm, -, -⟩ := hhead; exact hm
  have hnext0 : s.next = next + 4 := by
    obtain ⟨-, -, hn, -⟩ := hhead; exact hn
  refine ⟨9, s', by unfold flatValidateBodyArmBound; omega, ?_, ?_⟩
  · intro k'
    rw [show 9 + k' = 5 + (4 + k') from by omega, hrun1 (4 + k'), hrun2 k']
  · exact n8_cleanupHead_of_chain hL hcells hpc hpre
      (by rw [htmem]; exact hmem0) (by rw [htnext]; exact hnext0) hmem hnext henv
      htinc htnxp htxj htp htxp htreason htoff htlo htpos0 htlen htadd

theorem flatValidateBody_arm_simple_exit
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k k0 : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 k)
    {q : Nat} {b c1 e : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1)
    (hsimple : simpleEscape c1 = some e)
    (hlast : k + 1 = ps.length) :
    ∃ n M', n ≤ flatValidateBodyArmBound + 2 ∧
      runFuel flatValidateCalls n flatValidateBodyBody s = some (.ret (some (.int 32 1)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k0 (.int 32 1) M' := by
  obtain ⟨n0, s1, hn0, hrun1, hhead'⟩ :=
    flatValidateBody_arm_simple hhead hhyps hprefix hq hb hctl hc1 hsimple
  have hprefix' : FlatValidateBodyPrefix bs ps pos0 k0 (k + 1) :=
    FlatValidateBodyPrefix.simple_step hprefix hq hb hctl hc1 hsimple
  have hps63 : ps.length < 2 ^ 63 := hhyps.len_lt
  obtain ⟨M', hrun2, -, hexit⟩ :=
    flatValidateBody_cleanup131_exhausted (mem0 := mem0) (bs := bs) (ps := ps)
      (p := p) (xp := xp) (xj := xj) (reason := reason) (off := off) (pos0 := pos0)
      (next := next) (sl := sl) (j := k + 1) (k0 := k0) (s := s1)
      hhead' hps63 hlast hprefix'
  refine ⟨n0 + 2, M', by omega, ?_, hexit⟩
  rw [hrun1 2]
  exact hrun2





/-! # Route lemmas (P32–P35)

These lemmas follow the validator's control path from the entry head to
`lor.lhs.false47`: the three-block prefix, the truncated `lor.lhs.false` step,
the length gate at `lor.lhs.false47`, and the five-block switch walk that
reaches it.  They consume the prefix, block and chain vocabulary declared
above — `n8_whileBody_step`, `n8_ifEnd_step`, `n8_ifEnd8_step`,
`n8_lorLhsFalse_step`, `n8_chainStep_one`, `n8_chainStep_zero`, `n8_jmp`,
`n8_chainCells`, `n8_lookupName_append_of_not_mem`, `n8_step_of`,
`n8_evalInstr_binop_imm`, `n8_evalInstr_icmp_reg`, `n8_ofNat64_add`,
`n8_ult_ofNat64`, `n8_runFuel_jump_succ`, `n8_readBytes_writeBytes_apart`,
`n8_readBytes_byte_of`, `n8_loadValue_i32_of_readBytes`,
`n8_loadValue_i8_of_readBytes`, `n8_bytesToNat_natToBytes_four`,
`n8_bytesToNat_single`, `n8_withEnv_env`, `withEnv` — and their proofs are
derived from the bodies of `n8_prefix_to_switch`, `n8_lorLhsFalse_step` and
`n8_chain_to_cleanup`. -/

/-! ## P32 — the three-block prefix to `lor.lhs.false` -/

private theorem n8_prefix_to_lor
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) :
    ∃ t : State, (∀ j, runFuel flatValidateCalls (3 + j) flatValidateBodyBody s
        = runFuel flatValidateCalls j flatValidateBodyBody t) ∧
      t.pc = "lor.lhs.false" ∧ t.mem = s.mem ∧ t.next = s.next ∧
      lookupName t.env "%2" = some (.int 8 (BitVec.ofNat 8 b.toNat)) ∧
      lookupName t.env "%arrayidx3" = some (.ptr (p + (q - pos0))) ∧
      lookupName t.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName t.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName t.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName t.env "%p" = some (.ptr p) ∧
      lookupName t.env "%xp" = some (.ptr xp) ∧
      lookupName t.env "%xj" = some (.ptr xj) ∧
      lookupName t.env "%reason" = some (.ptr reason) ∧
      lookupName t.env "%off" = some (.ptr off) ∧
      lookupName t.env "%lo" = some (.ptr next) ∧
      lookupName t.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) ∧
      lookupName t.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName t.env "%add" = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) ∧
      lookupName t.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hqle : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbs_s : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (ws := wordBytes 4 sl) (n := bs.length)
      (by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  have hxp_s : readBytes s.mem xp (4 * ps.length) = some (positionsBytes 4 ps) := by
    rw [hmem, n8_readBytes_writeBytes_apart (ws := wordBytes 4 sl) (n := 4 * ps.length)
      (by simpa [wordBytes, natToBytes_length] using hnxp2)]
    exact hxp0
  obtain ⟨s1, hstep1, h1pc, h1pre, h1mem, h1next, h1env⟩ :=
    n8_whileBody_step s hpc hpre hadd hxpv hxp_s hlist hq hqle hklt hpslt hpos0len
  have s1k : lookupName s1.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s1conv : lookupName s1.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s1add : lookupName s1.env "%add"
      = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hadd
  have s1p : lookupName s1.env "%p" = some (.ptr p) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have s1pos0 : lookupName s1.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have s1len : lookupName s1.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlenv
  obtain ⟨s2, hstep2, h2pc, h2pre, h2mem, h2next, h2env⟩ :=
    n8_ifEnd_step (bs := bs) (p := p) (q := q) (b := b) s1 h1pc s1k s1conv s1pos0 s1p
      (by rw [h1mem]; exact hbs_s) hb hpos0q hqle hctl
  have hb5 : b = 0x5C :=
    flatValidateBody_not_backslash_dead (List.mem_of_getElem? hq) hlist hb hctl
  obtain ⟨s3, hstep3, h3pc, h3pre, h3mem, h3next, h3env⟩ :=
    n8_ifEnd8_step (b := b) s2 h2pc (by
      rw [h2env]
      simp only [List.cons_append, List.nil_append]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      rw [lookupName_cons_self]) hb5
  have s3two : lookupName s3.env "%2" = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    rw [h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s3a3 : lookupName s3.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s3sub : lookupName s3.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s3inc : lookupName s3.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s3conv : lookupName s3.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s3p : lookupName s3.env "%p" = some (.ptr p) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have s3xp : lookupName s3.env "%xp" = some (.ptr xp) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxpv
  have s3xj : lookupName s3.env "%xj" = some (.ptr xj) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxjv
  have s3reason : lookupName s3.env "%reason" = some (.ptr reason) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hreasonv
  have s3off : lookupName s3.env "%off" = some (.ptr off) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hoffv
  have s3lo : lookupName s3.env "%lo" = some (.ptr next) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlov
  have s3pos0 : lookupName s3.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have s3len : lookupName s3.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlenv
  have s3add : lookupName s3.env "%add"
      = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hadd
  have s3nxp : lookupName s3.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    rw [h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hnxpv
  refine ⟨s3, ?_, h3pc, by rw [h3mem, h2mem, h1mem],
    by rw [h3next, h2next, h1next], s3two, s3a3, s3sub, s3conv, s3inc, s3p, s3xp,
    s3xj, s3reason, s3off, s3lo, s3pos0, s3len, s3add, s3nxp⟩
  · intro j
    rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hstep1]
    rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hstep2]
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep3]

/-! ## P33 — the truncated `lor.lhs.false` step -/

private theorem n8_lorLhsFalse_truncated_step {bs : List UInt8} {pos0 q : Nat} (t : State)
    (hpc : t.pc = "lor.lhs.false")
    (hsub : lookupName t.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen : lookupName t.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hq32 : q < 2 ^ 32) (hbs64 : bs.length < 2 ^ 64)
    (htr : bs[q - pos0 + 1]? = none) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some "lor.lhs.false" ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp14.not", .int 1 (0#1)),
                ("%add13", .int 64 (BitVec.ofNat 64 (q - pos0 + 1)))] ++ t.env := by
  let env1 : Env := ("%add13", .int 64 (BitVec.ofNat 64 (q - pos0 + 1))) :: t.env
  let env2 : Env := ("%cmp14.not", .int 1 (0#1)) :: env1
  have haddI : evalInstr flatValidateCalls (withEnv t.env t)
      (.binop "%add13" (BinOp.add) 64 (Operand.reg "%sub")
        (Operand.imm (Const.int 64 0x0000000000000001#64)))
      = some (withEnv env1 t) := by
    refine n8_evalInstr_binop_imm t.env t "%add13" "%sub" (BinOp.add) 64
      (BitVec.ofNat 64 (q - pos0)) 0x1#64 ((BitVec.ofNat 64 (q - pos0) + 0x1#64).toNat)
      (BitVec.ofNat 64 (q - pos0 + 1)) hsub ?_ ?_
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_add (q - pos0) 1
  have hle : bs.length ≤ q - pos0 + 1 := by
    by_contra hlt
    have hlt' : q - pos0 + 1 < bs.length := Nat.lt_of_not_le hlt
    rw [List.getElem?_eq_getElem hlt'] at htr
    cases htr
  have hcmp : evalICmp .ult (BitVec.ofNat 64 (q - pos0 + 1)) (BitVec.ofNat 64 bs.length)
      = (0 : BitVec 1) := by
    simp only [evalICmp]
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbs64]
    rw [decide_eq_false (by omega)]
    rfl
  have hicmpI : evalInstr flatValidateCalls (withEnv env1 t)
      (.icmp "%cmp14.not" (IPred.ult) 64 (Operand.reg "%add13") (Operand.reg "%len"))
      = some (withEnv env2 t) := by
    have hlen1 : lookupName env1 "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
      simp only [env1]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact hlen
    have hadd1 : lookupName env1 "%add13"
        = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
      simp [env1, lookupName_cons_self]
    exact n8_evalInstr_icmp_reg env1 t "%cmp14.not" (IPred.ult) 64 "%add13" "%len"
      (BitVec.ofNat 64 (q - pos0 + 1)) (BitVec.ofNat 64 bs.length) (0 : BitVec 1)
      hadd1 hlen1 hcmp
  have hcode : denoteCode flatValidateCalls flatValidateBodyLorLhsFalseInstrs t
      = some (withEnv env2 t) := by
    rw [show flatValidateBodyLorLhsFalseInstrs =
        [Instr.binop "%add13" (BinOp.add) 64 (Operand.reg "%sub")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.icmp "%cmp14.not" (IPred.ult) 64 (Operand.reg "%add13")
           (Operand.reg "%len")] from rfl]
    show denoteCode flatValidateCalls
        [Instr.binop "%add13" (BinOp.add) 64 (Operand.reg "%sub")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.icmp "%cmp14.not" (IPred.ult) 64 (Operand.reg "%add13")
           (Operand.reg "%len")] (withEnv t.env t) = some (withEnv env2 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ haddI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env2 t)
        (Term.condbr (Operand.reg "%cmp14.not") "if.end17" "cleanup134.sink.split") :=
    n8_step_of t "lor.lhs.false"
      ⟨"lor.lhs.false", flatValidateBodyLorLhsFalseInstrs,
        Term.condbr (Operand.reg "%cmp14.not") "if.end17" "cleanup134.sink.split"⟩
      (withEnv env2 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_lor_lhs_false hcode
  have hlook : evalOperand (withEnv env2 t) (.reg "%cmp14.not")
      = some (.int 1 (0 : BitVec 1)) := by
    refine LeanLLVM.evalOperand_reg_of (s := withEnv env2 t) ?_
    simp [env2, lookupName_cons_self]
  let s' : State :=
    { withEnv env2 t with pc := "cleanup134.sink.split", pre := some (withEnv env2 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, hlook, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env2 t).pc = some "lor.lhs.false"
    show some t.pc = some "lor.lhs.false"
    rw [hpc]
  · rfl

/-! ## P34 — the `lor.lhs.false47` length gate -/

private theorem n8_lorLhsFalse47_step {bs : List UInt8} {pos0 q : Nat} (t : State)
    (hpc : t.pc = "lor.lhs.false47")
    (hsub : lookupName t.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen : lookupName t.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)))
    (hq32 : q < 2 ^ 32) (hbs64 : bs.length < 2 ^ 64) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pre = some "lor.lhs.false47" ∧ s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp49", .int 1
                   (if bs.length < q - pos0 + 6 then 1#1 else 0#1)),
                ("%add48", .int 64 (BitVec.ofNat 64 (q - pos0 + 6)))] ++ t.env ∧
      ((bs.length < q - pos0 + 6 ∧ s'.pc = "cleanup134.sink.split") ∨
       (q - pos0 + 6 ≤ bs.length ∧ s'.pc = "if.end52")) := by
  let env1 : Env := ("%add48", .int 64 (BitVec.ofNat 64 (q - pos0 + 6))) :: t.env
  let env2 : Env :=
    ("%cmp49", .int 1 (if bs.length < q - pos0 + 6 then 1#1 else 0#1)) :: env1
  have haddI : evalInstr flatValidateCalls (withEnv t.env t)
      (.binop "%add48" (BinOp.add) 64 (Operand.reg "%sub")
        (Operand.imm (Const.int 64 0x0000000000000006#64)))
      = some (withEnv env1 t) := by
    refine n8_evalInstr_binop_imm t.env t "%add48" "%sub" (BinOp.add) 64
      (BitVec.ofNat 64 (q - pos0)) 0x6#64 ((BitVec.ofNat 64 (q - pos0) + 0x6#64).toNat)
      (BitVec.ofNat 64 (q - pos0 + 6)) hsub ?_ ?_
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_add (q - pos0) 6
  have hcmp : evalICmp .ugt (BitVec.ofNat 64 (q - pos0 + 6)) (BitVec.ofNat 64 bs.length)
      = (if bs.length < q - pos0 + 6 then 1#1 else 0#1) := by
    simp only [evalICmp]
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs64, Nat.mod_eq_of_lt (by omega)]
    by_cases h : bs.length < q - pos0 + 6 <;> simp [h]
  have hicmpI : evalInstr flatValidateCalls (withEnv env1 t)
      (.icmp "%cmp49" (IPred.ugt) 64 (Operand.reg "%add48") (Operand.reg "%len"))
      = some (withEnv env2 t) := by
    have hlen1 : lookupName env1 "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
      simp only [env1]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact hlen
    have hadd1 : lookupName env1 "%add48"
        = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 6))) := by
      simp [env1, lookupName_cons_self]
    exact n8_evalInstr_icmp_reg env1 t "%cmp49" (IPred.ugt) 64 "%add48" "%len"
      (BitVec.ofNat 64 (q - pos0 + 6)) (BitVec.ofNat 64 bs.length)
      (if bs.length < q - pos0 + 6 then 1#1 else 0#1) hadd1 hlen1 hcmp
  have hcode : denoteCode flatValidateCalls flatValidateBodyLorLhsFalse47Instrs t
      = some (withEnv env2 t) := by
    rw [show flatValidateBodyLorLhsFalse47Instrs =
        [Instr.binop "%add48" (BinOp.add) 64 (Operand.reg "%sub")
           (Operand.imm (Const.int 64 0x0000000000000006#64)),
         Instr.icmp "%cmp49" (IPred.ugt) 64 (Operand.reg "%add48")
           (Operand.reg "%len")] from rfl]
    show denoteCode flatValidateCalls
        [Instr.binop "%add48" (BinOp.add) 64 (Operand.reg "%sub")
           (Operand.imm (Const.int 64 0x0000000000000006#64)),
         Instr.icmp "%cmp49" (IPred.ugt) 64 (Operand.reg "%add48")
           (Operand.reg "%len")] (withEnv t.env t) = some (withEnv env2 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ haddI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env2 t)
        (Term.condbr (Operand.reg "%cmp49") "cleanup134.sink.split" "if.end52") :=
    n8_step_of t "lor.lhs.false47"
      ⟨"lor.lhs.false47", flatValidateBodyLorLhsFalse47Instrs,
        Term.condbr (Operand.reg "%cmp49") "cleanup134.sink.split" "if.end52"⟩
      (withEnv env2 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_lor_lhs_false47 hcode
  by_cases hbit : bs.length < q - pos0 + 6
  · have hlook : evalOperand (withEnv env2 t) (.reg "%cmp49")
        = some (.int 1 (1#1)) := by
      refine LeanLLVM.evalOperand_reg_of (s := withEnv env2 t) ?_
      simp only [env2, withEnv, lookupName_cons_self]
      rw [if_pos hbit]
    let s' : State :=
      { withEnv env2 t with pc := "cleanup134.sink.split", pre := some (withEnv env2 t).pc }
    have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
      rw [hstep0]
      simp [execTerm, hlook, s']
    refine ⟨s', hstep, ?_, rfl, rfl, rfl, Or.inl ⟨hbit, rfl⟩⟩
    · show some (withEnv env2 t).pc = some "lor.lhs.false47"
      show some t.pc = some "lor.lhs.false47"
      rw [hpc]
  · have hlook : evalOperand (withEnv env2 t) (.reg "%cmp49")
        = some (.int 1 (0#1)) := by
      refine LeanLLVM.evalOperand_reg_of (s := withEnv env2 t) ?_
      simp only [env2, withEnv, lookupName_cons_self]
      rw [if_neg hbit]
    let s' : State :=
      { withEnv env2 t with pc := "if.end52", pre := some (withEnv env2 t).pc }
    have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
      rw [hstep0]
      simp [execTerm, hlook, s']
    refine ⟨s', hstep, ?_, rfl, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩
    · show some (withEnv env2 t).pc = some "lor.lhs.false47"
      show some t.pc = some "lor.lhs.false47"
      rw [hpc]

/-! ## P35 — the five-block switch walk to `lor.lhs.false47` -/

private theorem n8_chain_to_lor47 (t : State)
    (hpc : t.pc = "NodeBlock27")
    (h3 : lookupName t.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat))) :
    ∃ (s' : State) (ds : List (String × Value)),
      (∀ j, runFuel flatValidateCalls (5 + j) flatValidateBodyBody t
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "lor.lhs.false47" ∧ s'.pre = some "LeafBlock19" ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧ s'.env = ds ++ t.env ∧
      (∀ x ∈ ds, x.1 ∈ "%Pivot28" :: "%Pivot26" :: "%Pivot24" :: "%Pivot22" ::
        "%SwitchLeaf20" :: n8_chainCells) ∧
      lookupName s'.env "%3" = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) ∧
      lookupName s'.env "%sub" = lookupName t.env "%sub" ∧
      lookupName s'.env "%len" = lookupName t.env "%len" ∧
      lookupName s'.env "%conv" = lookupName t.env "%conv" ∧
      lookupName s'.env "%inc" = lookupName t.env "%inc" ∧
      lookupName s'.env "%arrayidx3" = lookupName t.env "%arrayidx3" ∧
      lookupName s'.env "%p" = lookupName t.env "%p" ∧
      lookupName s'.env "%xp" = lookupName t.env "%xp" ∧
      lookupName s'.env "%xj" = lookupName t.env "%xj" ∧
      lookupName s'.env "%reason" = lookupName t.env "%reason" ∧
      lookupName s'.env "%off" = lookupName t.env "%off" ∧
      lookupName s'.env "%lo" = lookupName t.env "%lo" ∧
      lookupName s'.env "%pos0" = lookupName t.env "%pos0" ∧
      lookupName s'.env "%add" = lookupName t.env "%add" ∧
      lookupName s'.env "%nxp" = lookupName t.env "%nxp" := by
  let t1 : State := n8_jmp t "%Pivot28" 0 "NodeBlock25" "NodeBlock27"
  have hs1 : step flatValidateCalls flatValidateBodyBody t = .jump t1 :=
    n8_chainStep_zero (t := t) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
      (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
      (kk := 0x66#8) (v := (BitVec.ofNat 8 (0x75 : UInt8).toNat)) (hpc := hpc)
      (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
      (hinstrs := by rfl) (hterm := by rfl) (hval := h3) (hbit := by decide)
  have h3_1 : lookupName t1.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    simp only [t1, n8_jmp]
    rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  have hpc1 : t1.pc = "NodeBlock25" := rfl
  let t2 : State := n8_jmp t1 "%Pivot26" 0 "NodeBlock23" "NodeBlock25"
  have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
    n8_chainStep_zero (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
      (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
      (kk := 0x72#8) (v := (BitVec.ofNat 8 (0x75 : UInt8).toNat)) (hpc := hpc1)
      (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
      (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1) (hbit := by decide)
  have h3_2 : lookupName t2.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    simp only [t2, t1, n8_jmp]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  have hpc2 : t2.pc = "NodeBlock23" := rfl
  let t3 : State := n8_jmp t2 "%Pivot24" 0 "NodeBlock21" "NodeBlock23"
  have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
    n8_chainStep_zero (t := t2) (name := "NodeBlock23") (dd := "%Pivot24") (src := "%3")
      (tgt1 := "LeafBlock17" ) (tgt2 := "NodeBlock21") (w := 8) (pred := .slt)
      (kk := 0x74#8) (v := (BitVec.ofNat 8 (0x75 : UInt8).toNat)) (hpc := hpc2)
      (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock23)
      (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2) (hbit := by decide)
  have h3_3 : lookupName t3.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    simp only [t3, t2, t1, n8_jmp]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  have hpc3 : t3.pc = "NodeBlock21" := rfl
  let t4 : State := n8_jmp t3 "%Pivot22" 0 "LeafBlock19" "NodeBlock21"
  have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
    n8_chainStep_zero (t := t3) (name := "NodeBlock21") (dd := "%Pivot22") (src := "%3")
      (tgt1 := "cleanup131") (tgt2 := "LeafBlock19") (w := 8) (pred := .slt)
      (kk := 0x75#8) (v := (BitVec.ofNat 8 (0x75 : UInt8).toNat)) (hpc := hpc3)
      (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock21)
      (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3) (hbit := by decide)
  have h3_4 : lookupName t4.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    simp only [t4, t3, t2, t1, n8_jmp]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  have hpc4 : t4.pc = "LeafBlock19" := rfl
  let t5 : State := n8_jmp t4 "%SwitchLeaf20" 1 "lor.lhs.false47" "LeafBlock19"
  have hs5 : step flatValidateCalls flatValidateBodyBody t4 = .jump t5 :=
    n8_chainStep_one (t := t4) (name := "LeafBlock19") (dd := "%SwitchLeaf20") (src := "%3")
      (tgt1 := "lor.lhs.false47") (tgt2 := "cleanup134.sink.split") (w := 8) (pred := .eq)
      (kk := 0x75#8) (v := (BitVec.ofNat 8 (0x75 : UInt8).toNat)) (hpc := hpc4)
      (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock19)
      (hinstrs := by rfl) (hterm := by rfl) (hval := h3_4) (hbit := by decide)
  refine ⟨t5, [("%SwitchLeaf20", .int 1 (1 : BitVec 1)),
                ("%Pivot22", .int 1 (0 : BitVec 1)),
                ("%Pivot24", .int 1 (0 : BitVec 1)),
                ("%Pivot26", .int 1 (0 : BitVec 1)),
                ("%Pivot28", .int 1 (0 : BitVec 1))],
    ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [show 5 + j = (4 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
    rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
    rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
    rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs4]
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs5]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [t5, t4, t3, t2, t1, n8_jmp]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact h3
  all_goals
    (simp only [t5, t4, t3, t2, t1, n8_jmp]
     repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)

set_option maxRecDepth 100000 in
/-! ### the `\u` chain: a local straight-line block evaluator for the `\u` chain

The `\u` arm's blocks are straight-line runs of at most twelve instructions
whose operands are already-bound registers and literals.  This kit is a local
restatement of the generic block vocabulary: the states are written at an
environment builder (`n8uStateAt` / `n8uCells`), so a block's statement names
the cells it writes, and one chain step per instruction shape computes the
block's `denoteCode`.  It exists because the target module does not import the
pipeline's `BlockEval`, and the arm proofs must stay inside this file's import
set.

The `n8u_step` macro's `first` list has three alternatives that cannot fire
because their argument counts do not match the theorem they name:
`n8u_dc_gep8_reg` is given 9 arguments to a 10-argument theorem (it omits
`off`), `n8u_dc_phi2` 18 to 16, and `n8u_dc_call_hex4` 8 to 7.  Those three
shapes therefore cannot be stepped by the macro: a register-offset `gep`, a
block that opens with two `phi`s, and a `flat_hex4` call.  An arm that meets
one needs its own `denoteCode` step until the arities are checked against the
theorem signatures and fixed. -/

open LeanLLVM.Refinement.BlockSemantics

private def n8uStateAt (env : Env) (s : State) : State := { s with env := env }

private def n8uCells : List (String × Value) → Env → Env
  | [], env => env
  | c :: cs, env => c :: n8uCells cs env

private theorem n8uStateAt_pc (env : Env) (s : State) : (n8uStateAt env s).pc = s.pc := rfl

private def n8uRunCells : List (String × Value) → Env → Env
  | [], env => env
  | c :: cs, env => n8uRunCells cs (c :: env)

private theorem n8uStateAt_bindAll_runCells (env : Env) (s : State) :
    ∀ vs : List (String × Value), (n8uStateAt env s).bindAll vs = n8uStateAt (n8uRunCells vs env) s
  | [] => rfl
  | (n, v) :: rest => by
      rw [State.bindAll, show (n8uStateAt env s).bind n v = n8uStateAt ((n, v) :: env) s from rfl,
        n8uStateAt_bindAll_runCells ((n, v) :: env) s rest]
      rfl

private theorem n8u_evalOperand_reg_of (env : Env) (s : State) (n : String) (v : Value)
    (h : lookupName env n = some v) (hv : v ≠ .poison := by intro hh; cases hh) :
    evalOperand (n8uStateAt env s) (.reg n) = some v := by
  simp only [n8uStateAt, evalOperand, h]
  cases v with
  | poison => exact absurd rfl hv
  | int w x => rfl
  | ptr a => rfl
  | vec n w l => rfl
  | vecPoison n w l => rfl
  | float b => rfl

private theorem n8u_evalOperand_lit_of (s : State) (w : Nat) (c : BitVec w) :
    evalOperand s (.imm (.int w c)) = some (.int w c) := rfl

macro "n8u_lk" : tactic => `(tactic|
  (first
   | assumption
   | (simp (config := { failIfUnchanged := false }) only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
      first
       | rw [lookupName_cons_self]
       | assumption
       | rfl)))

/-! #### Instruction steps -/

private theorem n8u_step_add_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (n8uStateAt env s) (.binop d .add w (.reg a) (.reg b)) =
      some (n8uStateAt ((d, .int w (x + y)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x + y).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_reg_of env s b (.int w y) hb)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_add_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (n8uStateAt env s) (.binop d .add w (.reg a) (.imm (.int w c))) =
      some (n8uStateAt ((d, .int w (x + c)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x + c).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_lit_of _ w c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_sub_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (n8uStateAt env s) (.binop d .sub w (.reg a) (.reg b)) =
      some (n8uStateAt ((d, .int w (x - y)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x - y).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_reg_of env s b (.int w y) hb)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_and_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (n8uStateAt env s) (.binop d .and w (.reg a) (.reg b)) =
      some (n8uStateAt ((d, .int w (x &&& y)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x &&& y).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_reg_of env s b (.int w y) hb)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_and_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (n8uStateAt env s) (.binop d .and w (.reg a) (.imm (.int w c))) =
      some (n8uStateAt ((d, .int w (x &&& c)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x &&& c).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_lit_of _ w c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_or_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    {w : Nat} {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (n8uStateAt env s) (.binop d .or w (.reg a) (.reg b)) =
      some (n8uStateAt ((d, .int w (x ||| y)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x ||| y).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_reg_of env s b (.int w y) hb)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_shl_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    {w : Nat} {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (n8uStateAt env s) (.binop d .shl w (.reg a) (.imm (.int w c))) =
      some (n8uStateAt ((d, .int w (x <<< c.toNat)) :: env) s) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, n8uStateAt, State.bind]
    using evalInstr_binop (r := (x <<< c.toNat).toNat)
      (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_lit_of _ w c)
      (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat])

private theorem n8u_step_icmp_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (pred : IPred) (w : Nat) {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) :
    evalInstr calls (n8uStateAt env s) (.icmp d pred w (.reg a) (.imm (.int w c))) =
      some (n8uStateAt ((d, .int 1 (evalICmp pred x c)) :: env) s) := by
  simpa only [n8uStateAt, State.bind]
    using evalInstr_icmp (pred := pred) (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_lit_of _ w c)

private theorem n8u_step_icmp_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    (pred : IPred) (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y)) :
    evalInstr calls (n8uStateAt env s) (.icmp d pred w (.reg a) (.reg b)) =
      some (n8uStateAt ((d, .int 1 (evalICmp pred x y)) :: env) s) := by
  simpa only [n8uStateAt, State.bind]
    using evalInstr_icmp (pred := pred) (ha := n8u_evalOperand_reg_of env s a (.int w x) ha)
      (hb := n8u_evalOperand_reg_of env s b (.int w y) hb)

private theorem n8u_step_zext (calls : Calls) (env : Env) (s : State) (d v : String)
    (wIn wOut : Nat) {x : BitVec wIn}
    (hv : lookupName env v = some (.int wIn x)) :
    evalInstr calls (n8uStateAt env s) (.zext d wIn wOut (.reg v)) =
      some (n8uStateAt ((d, .int wOut (BitVec.ofNat wOut x.toNat)) :: env) s) := by
  rw [evalInstr_zext (hv := n8u_evalOperand_reg_of env s v (.int wIn x) hv)]
  simp [n8uStateAt, State.bind]

private theorem n8u_step_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} {c : BitVec 64}
    (hb : lookupName env base = some (.ptr a)) (hpos : c.toNat < 2 ^ 63) :
    evalInstr calls (n8uStateAt env s) (.gep d (.int 8) (.reg base) (.imm (.int 64 c))) =
      some (n8uStateAt ((d, .ptr (a + c.toNat)) :: env) s) := by
  have hs : (c.signExtend 64).toNat = c.toNat := by
    rw [BitVec.signExtend_eq]
  rw [evalInstr_gep_i8 (hb := n8u_evalOperand_reg_of env s base (.ptr a) hb)
    (ho := n8u_evalOperand_lit_of _ 64 c) (hpos := by rw [hs]; exact hpos), hs]
  simp only [n8uStateAt, State.bind]

private theorem n8u_step_gep8_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) :
    evalInstr calls (n8uStateAt env s) (.gep d (.int 8) (.reg base) (.reg off)) =
      some (n8uStateAt ((d, .ptr (a + (idx.signExtend 64).toNat)) :: env) s) := by
  rw [evalInstr_gep_i8 (hb := n8u_evalOperand_reg_of env s base (.ptr a) hb)
    (ho := n8u_evalOperand_reg_of env s off (.int 64 idx) ho) (hpos := hpos)]
  simp only [n8uStateAt, State.bind]

private theorem n8u_loadValue_i32 {m : Mem} {a : Nat} {bs : List UInt8}
    (hr : readBytes m a 4 = some bs) :
    loadValue m (.int 32) a = some (.int 32 (BitVec.ofNat 32 (bytesToNat bs))) := by
  simp only [loadValue, show (32 + 7) / 8 = 4 from rfl, show (32 = 0) = False from by decide,
    ite_false, hr]

private theorem n8u_step_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a)) (hr : readBytes s.mem a 1 = some [b]) :
    evalInstr calls (n8uStateAt env s) (.load d (.int 8) (.reg p)) =
      some (n8uStateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  have hv : loadValue (n8uStateAt env s).mem (.int 8) a
      = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    simp only [n8uStateAt, loadValue, show (8 + 7) / 8 = 1 from rfl,
      show (8 = 0) = False from by decide, ite_false, hr, bytesToNat]
    rfl
  rw [evalInstr_load (hp := n8u_evalOperand_reg_of env s p (.ptr a) hp) (hv := hv)]
  simp [n8uStateAt, State.bind]

private theorem n8u_step_load32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {bs : List UInt8}
    (hp : lookupName env p = some (.ptr a)) (hr : readBytes s.mem a 4 = some bs) :
    evalInstr calls (n8uStateAt env s) (.load d (.int 32) (.reg p)) =
      some (n8uStateAt ((d, .int 32 (BitVec.ofNat 32 (bytesToNat bs))) :: env) s) := by
  rw [evalInstr_load (hp := n8u_evalOperand_reg_of env s p (.ptr a) hp)
    (hv := by simpa only [n8uStateAt] using n8u_loadValue_i32 hr)]
  simp [n8uStateAt, State.bind]

private theorem n8u_step_store32 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 32} {a : Nat}
    (hv : lookupName env v = some (.int 32 x))
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (n8uStateAt env s) (.store (.int 32) (.reg v) (.reg p)) =
      some (n8uStateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  rw [evalInstr_store (vv := .int 32 x) (a := a)
    (s' := n8uStateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) })
    (hv := n8u_evalOperand_reg_of env s v (.int 32 x) hv)
    (hp := n8u_evalOperand_reg_of env s p (.ptr a) hp)]
  simp [storeValue, n8uStateAt]

private theorem n8u_step_store64 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 64} {a : Nat}
    (hv : lookupName env v = some (.int 64 x))
    (hp : lookupName env p = some (.ptr a)) :
    evalInstr calls (n8uStateAt env s) (.store (.int 64) (.reg v) (.reg p)) =
      some (n8uStateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
  rw [evalInstr_store (vv := .int 64 x) (a := a)
    (s' := n8uStateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) })
    (hv := n8u_evalOperand_reg_of env s v (.int 64 x) hv)
    (hp := n8u_evalOperand_reg_of env s p (.ptr a) hp)]
  simp [storeValue, n8uStateAt]

private theorem n8u_bit_one_eq_zero_or_one (b : BitVec 1) : b = 0 ∨ b = 1 := by
  have hb : b = BitVec.ofNat 1 b.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hb]
  have hlt : b.toNat = 0 ∨ b.toNat = 1 := by omega
  rcases hlt with h | h <;> rw [h] <;> decide

private theorem n8u_step_select_bit (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (c a b : Operand) {bb : BitVec 1} {va vb : Value}
    (hc : evalOperand (n8uStateAt env s) c = some (.int 1 bb))
    (ha : evalOperand (n8uStateAt env s) a = some va)
    (hb : evalOperand (n8uStateAt env s) b = some vb) :
    evalInstr calls (n8uStateAt env s) (.select d ty c a b) =
      some (n8uStateAt ((d, if bb = 1 then va else vb) :: env) s) := by
  rcases n8u_bit_one_eq_zero_or_one bb with h | h
  · subst h
    rw [if_neg (by decide)]
    rw [evalInstr_select_false (hc := hc) (ha := ha) (hb := hb)]
    rfl
  · subst h
    rw [if_pos rfl]
    rw [evalInstr_select_true (hc := hc) (ha := ha) (hb := hb)]
    rfl

/-! #### The call dispatch -/

private theorem n8u_flatValidateCalls_hex4 (args : List Value) (mem : Mem) (next : Nat) :
    flatValidateCalls "flat_hex4" args mem next = flatHex4Call "flat_hex4" args mem next := rfl

private theorem n8u_flatHex4Call_some {mem : Mem} {next q out : Nat} {ds : List UInt8}
    (h : readBytes mem q 4 = some ds) :
    flatHex4Call "flat_hex4" [.ptr q, .ptr out] mem next =
      some { ret := .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0)),
             mem := match hex4 ds 0 with
                    | some v => writeBytes mem out (wordBytes 4 v)
                    | none => mem,
             next := next } := by
  simp only [flatHex4Call, h]
  rfl

private theorem n8u_step_call_hex4 (env : Env) (s : State) (d : String)
    {q out : Nat} {ds : List UInt8}
    (hq : lookupName env "%add.ptr79" = some (.ptr q))
    (ho : lookupName env "%lo" = some (.ptr out))
    (hr : readBytes s.mem q 4 = some ds) :
    evalInstr flatValidateCalls (n8uStateAt env s)
      (.call d (.int 32) "flat_hex4"
        [(Ty.ptr, .reg "%add.ptr79"), (Ty.ptr, .reg "%lo")]) =
      some (n8uStateAt
        ((d, .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0))) :: env)
        { s with mem := match hex4 ds 0 with
                        | some v => writeBytes s.mem out (wordBytes 4 v)
                        | none => s.mem }) := by
  have hargs : evalOperands (n8uStateAt env s)
      [(Ty.ptr, .reg "%add.ptr79"), (Ty.ptr, .reg "%lo")] = some [.ptr q, .ptr out] := by
    simp only [evalOperands, n8u_evalOperand_reg_of env s "%add.ptr79" (.ptr q) hq,
      n8u_evalOperand_reg_of env s "%lo" (.ptr out) ho]
  have hc : flatValidateCalls "flat_hex4" [.ptr q, .ptr out] s.mem s.next =
      some { ret := .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0)),
             mem := match hex4 ds 0 with
                    | some v => writeBytes s.mem out (wordBytes 4 v)
                    | none => s.mem,
             next := s.next } := by
    rw [n8u_flatValidateCalls_hex4]
    exact n8u_flatHex4Call_some hr
  rw [evalInstr_call (ha := hargs) (hc := hc)]
  rfl

private theorem n8u_step_callVoid_lifetime (env : Env) (s : State) (callee : String)
    (args : List (Ty × Operand)) {vs : List Value}
    (hargs : evalOperands (n8uStateAt env s) args = some vs)
    (hcallee : callee = "llvm.lifetime.start.p0" ∨ callee = "llvm.lifetime.end.p0") :
    evalInstr flatValidateCalls (n8uStateAt env s) (.callVoid callee args) =
      some (n8uStateAt env s) := by
  have hc : flatValidateCalls callee vs s.mem s.next =
      some { ret := .int 1 0, mem := s.mem, next := s.next } := by
    rcases hcallee with rfl | rfl <;> rfl
  have hc' : flatValidateCalls callee vs (n8uStateAt env s).mem (n8uStateAt env s).next =
      some { ret := .int 1 0, mem := s.mem, next := s.next } := by
    simpa only [n8uStateAt] using hc
  simp only [evalInstr, hargs, hc']
  rfl

/-! #### Chain steps (one `denoteCode` instruction each) -/

private theorem n8u_dc_add_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .add w (.reg a) (.reg b) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x + y)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_add_reg calls env s d a b ha hb)]

private theorem n8u_dc_add_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .add w (.reg a) (.imm (.int w c)) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x + c)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_add_imm calls env s d a ha)]

private theorem n8u_dc_sub_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .sub w (.reg a) (.reg b) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x - y)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_sub_reg calls env s d a b ha hb)]

private theorem n8u_dc_and_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .and w (.reg a) (.reg b) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x &&& y)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_and_reg calls env s d a b ha hb)]

private theorem n8u_dc_and_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .and w (.reg a) (.imm (.int w c)) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x &&& c)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_and_imm calls env s d a ha)]

private theorem n8u_dc_or_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.reg b) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x ||| y)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_or_reg calls env s d a b ha hb)]

private theorem n8u_dc_shl_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .shl w (.reg a) (.imm (.int w c)) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int w (x <<< c.toNat)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_shl_imm calls env s d a ha)]

private theorem n8u_dc_icmp_imm (calls : Calls) (env : Env) (s : State) (d a : String)
    (pred : IPred) (w : Nat) {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.icmp d pred w (.reg a) (.imm (.int w c)) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int 1 (evalICmp pred x c)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_icmp_imm calls env s d a pred w ha)]

private theorem n8u_dc_icmp_reg (calls : Calls) (env : Env) (s : State) (d a b : String)
    (pred : IPred) (w : Nat) {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.icmp d pred w (.reg a) (.reg b) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int 1 (evalICmp pred x y)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_icmp_reg calls env s d a b pred w ha hb)]

private theorem n8u_dc_zext (calls : Calls) (env : Env) (s : State) (d v : String)
    (wIn wOut : Nat) {x : BitVec wIn}
    (hv : lookupName env v = some (.int wIn x)) (is : List Instr) :
    denoteCode calls (.zext d wIn wOut (.reg v) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .int wOut (BitVec.ofNat wOut x.toNat)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_zext calls env s d v wIn wOut hv)]

private theorem n8u_dc_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} {c : BitVec 64}
    (hb : lookupName env base = some (.ptr a)) (hpos : c.toNat < 2 ^ 63)
    (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 c)) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .ptr (a + c.toNat)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_gep8_imm calls env s d base hb hpos)]

private theorem n8u_dc_gep8_reg (calls : Calls) (env : Env) (s : State) (d base off : String)
    {a : Nat} {idx : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (ho : lookupName env off = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.reg off) :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, .ptr (a + (idx.signExtend 64).toNat)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_gep8_reg calls env s d base off hb ho hpos)]

private theorem n8u_dc_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a)) (hr : readBytes s.mem a 1 = some [b])
    (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (n8uStateAt env s) =
      denoteCode calls is
        (n8uStateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_load8 calls env s d p hp hr)]

private theorem n8u_dc_load32 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {bs : List UInt8}
    (hp : lookupName env p = some (.ptr a)) (hr : readBytes s.mem a 4 = some bs)
    (is : List Instr) :
    denoteCode calls (.load d (.int 32) (.reg p) :: is) (n8uStateAt env s) =
      denoteCode calls is
        (n8uStateAt ((d, .int 32 (BitVec.ofNat 32 (bytesToNat bs))) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_load32 calls env s d p hp hr)]

private theorem n8u_dc_store32 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 32} {a : Nat}
    (hv : lookupName env v = some (.int 32 x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 32) (.reg v) (.reg p) :: is) (n8uStateAt env s) =
      denoteCode calls is
        (n8uStateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_store32 calls env s v p hv hp)]

private theorem n8u_dc_store64 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 64} {a : Nat}
    (hv : lookupName env v = some (.int 64 x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 64) (.reg v) (.reg p) :: is) (n8uStateAt env s) =
      denoteCode calls is
        (n8uStateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 8) }) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_store64 calls env s v p hv hp)]

private theorem n8u_dc_select_bit (calls : Calls) (env : Env) (s : State) (d : String)
    (ty : Ty) (c a b : Operand) {bb : BitVec 1} {va vb : Value}
    (hc : evalOperand (n8uStateAt env s) c = some (.int 1 bb))
    (ha : evalOperand (n8uStateAt env s) a = some va)
    (hb : evalOperand (n8uStateAt env s) b = some vb) (is : List Instr) :
    denoteCode calls (.select d ty c a b :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, if bb = 1 then va else vb) :: env) s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_select_bit calls env s d ty c a b hc ha hb)]

private theorem n8u_dc_phi (calls : Calls) (env : Env) (s : State) (d : String) (ty : Ty)
    (inc : List (String × Operand)) {p : String} {op : Operand} {v : Value}
    (hpre : s.pre = some p) (hinc : phiIncoming p inc = some op)
    (hop : evalOperand (n8uStateAt env s) op = some v) (is : List Instr)
    (hst : startsWithPhi is = false) :
    denoteCode calls (.phi d ty inc :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d, v) :: env) s) := by
  have hsel : PhiSelects (n8uStateAt env s) p
      [{ dst := d, ty := ty, incoming := inc }] [(d, v)] :=
    PhiSelects.cons hinc hop PhiSelects.nil
  have h := denoteCode_phiRun (calls := calls) (s := n8uStateAt env s) hpre hsel hst
  simpa [PhiSpec.instr, State.bindAll, State.bind, n8uStateAt] using h

private theorem n8u_dc_phi2 (calls : Calls) (env : Env) (s : State)
    (d1 : String) (ty1 : Ty) (inc1 : List (String × Operand))
    (d2 : String) (ty2 : Ty) (inc2 : List (String × Operand))
    {p : String} {op1 op2 : Operand} {v1 v2 : Value}
    (hpre : s.pre = some p) (hinc1 : phiIncoming p inc1 = some op1)
    (hop1 : evalOperand (n8uStateAt env s) op1 = some v1)
    (hinc2 : phiIncoming p inc2 = some op2)
    (hop2 : evalOperand (n8uStateAt env s) op2 = some v2) (is : List Instr)
    (hst : startsWithPhi is = false) :
    denoteCode calls (.phi d1 ty1 inc1 :: .phi d2 ty2 inc2 :: is) (n8uStateAt env s) =
      denoteCode calls is (n8uStateAt ((d2, v2) :: (d1, v1) :: env) s) := by
  have hsel : PhiSelects (n8uStateAt env s) p
      [{ dst := d1, ty := ty1, incoming := inc1 },
       { dst := d2, ty := ty2, incoming := inc2 }] [(d1, v1), (d2, v2)] :=
    PhiSelects.cons hinc1 hop1 (PhiSelects.cons hinc2 hop2 PhiSelects.nil)
  have h := denoteCode_phiRun (calls := calls) (s := n8uStateAt env s) hpre hsel hst
  simpa [PhiSpec.instr, State.bindAll, State.bind, n8uStateAt] using h

private theorem n8u_dc_callVoid_lifetime (env : Env) (s : State) (callee : String)
    (args : List (Ty × Operand)) {vs : List Value}
    (hargs : evalOperands (n8uStateAt env s) args = some vs)
    (hcallee : callee = "llvm.lifetime.start.p0" ∨ callee = "llvm.lifetime.end.p0")
    (is : List Instr) :
    denoteCode flatValidateCalls (.callVoid callee args :: is) (n8uStateAt env s) =
      denoteCode flatValidateCalls is (n8uStateAt env s) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_callVoid_lifetime env s callee args hargs hcallee)]

private theorem n8u_dc_call_hex4 (env : Env) (s : State) (d : String)
    {q out : Nat} {ds : List UInt8}
    (hq : lookupName env "%add.ptr79" = some (.ptr q))
    (ho : lookupName env "%lo" = some (.ptr out))
    (hr : readBytes s.mem q 4 = some ds) (is : List Instr) :
    denoteCode flatValidateCalls
        (.call d (.int 32) "flat_hex4"
          [(Ty.ptr, .reg "%add.ptr79"), (Ty.ptr, .reg "%lo")] :: is) (n8uStateAt env s) =
      denoteCode flatValidateCalls is
        (n8uStateAt
          ((d, .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0))) :: env)
          { s with mem := match hex4 ds 0 with
                          | some v => writeBytes s.mem out (wordBytes 4 v)
                          | none => s.mem }) := by
  rw [LeanLLVM.denoteCode_cons_of _ _ _ _ _
    (n8u_step_call_hex4 env s d hq ho hr)]

macro "n8u_step" : tactic => `(tactic|
  (first
   | rw [n8u_dc_add_reg _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_add_imm _ _ _ _ _ _ ?_ _]
   | rw [n8u_dc_sub_reg _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_and_reg _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_and_imm _ _ _ _ _ _ ?_ _]
   | rw [n8u_dc_or_reg _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_shl_imm _ _ _ _ _ _ ?_ _]
   | rw [n8u_dc_icmp_imm _ _ _ _ _ _ _ ?_ _]
   | rw [n8u_dc_icmp_reg _ _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_zext _ _ _ _ _ _ _ ?_ _]
   | rw [n8u_dc_gep8_imm _ _ _ _ _ ?_ _ _]
   | rw [n8u_dc_gep8_reg _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [n8u_dc_load8 _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_load32 _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_store32 _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_store64 _ _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_select_bit _ _ _ _ _ _ _ _ ?_ ?_ ?_ _]
   | rw [n8u_dc_phi2 _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ ?_]
   | rw [n8u_dc_phi _ _ _ _ _ _ ?_ ?_ ?_ _ ?_]
   | rw [n8u_dc_callVoid_lifetime _ _ _ _ ?_ ?_ _]
   | rw [n8u_dc_call_hex4 _ _ _ _ ?_ ?_ ?_ _]))

macro "n8u_close" : tactic => `(tactic|
  (all_goals (try (simp (config := { failIfUnchanged := false })
      only [n8uCells, denoteCode, denoteRun, State.bindAll]))
   all_goals (try rfl)
   all_goals (try
     (first
      | assumption
      | exact n8u_evalOperand_reg_of _ _ _ _ (by assumption)
      | n8u_lk
      | (simp only [phiIncoming]; rfl)
      | rfl
      | (exact n8u_evalOperand_lit_of _ _ _)))
   all_goals (try rfl)))

macro "n8u_block" : tactic => `(tactic|
  (repeat n8u_step
   n8u_close))

/-! #### Digit arithmetic -/

set_option maxRecDepth 100000 in
private theorem n8u_hexDigit_tests (x : BitVec 8) :
    hexDigit (UInt8.ofBitVec x) =
      (if BitVec.ult (x + 0xd0#8) 0x0a#8 then some (x.toNat - 0x30)
       else if BitVec.ult (x + 0x9f#8) 0x06#8 then some (x.toNat - 0x57)
       else if BitVec.ult (x + 0xbf#8) 0x06#8 then some (x.toNat - 0x37)
       else none) := by
  decide +revert

private theorem n8u_ofBitVec_ofNat (d : UInt8) :
    UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := by
  apply UInt8.ext
  simp only [UInt8.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using d.toBitVec.isLt)

private theorem n8u_hexDigit_class (x : BitVec 8) (d : UInt8) (hxd : UInt8.ofBitVec x = d)
    {v : Nat} (h : hexDigit d = some v) :
    (BitVec.ult (x + 0xd0#8) 0x0a#8 = true ∧ v = x.toNat - 0x30) ∨
    (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
     BitVec.ult (x + 0x9f#8) 0x06#8 = true ∧ v = x.toNat - 0x57) ∨
    (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
     BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
     BitVec.ult (x + 0xbf#8) 0x06#8 = true ∧ v = x.toNat - 0x37) := by
  subst hxd
  rw [n8u_hexDigit_tests x] at h
  cases h1 : BitVec.ult (x + 0xd0#8) 0x0a#8
  · cases h2 : BitVec.ult (x + 0x9f#8) 0x06#8
    · cases h3 : BitVec.ult (x + 0xbf#8) 0x06#8
      · simp [h1, h2, h3] at h
      · right; right
        have h' : some (x.toNat - 0x37) = some v := by simpa [h1, h2, h3] using h
        exact ⟨rfl, rfl, rfl, (Option.some.inj h').symm⟩
    · right; left
      have h' : some (x.toNat - 0x57) = some v := by simpa [h1, h2] using h
      exact ⟨rfl, rfl, (Option.some.inj h').symm⟩
  · left
    have h' : some (x.toNat - 0x30) = some v := by simpa [h1] using h
    exact ⟨rfl, (Option.some.inj h').symm⟩

private theorem n8u_hexDigit_none (x : BitVec 8) (d : UInt8) (hxd : UInt8.ofBitVec x = d)
    (h : hexDigit d = none) :
    BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
    BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
    BitVec.ult (x + 0xbf#8) 0x06#8 = false := by
  subst hxd
  rw [n8u_hexDigit_tests x] at h
  cases h1 : BitVec.ult (x + 0xd0#8) 0x0a#8
  · cases h2 : BitVec.ult (x + 0x9f#8) 0x06#8
    · cases h3 : BitVec.ult (x + 0xbf#8) 0x06#8
      · exact ⟨rfl, rfl, rfl⟩
      · simp [h1, h2, h3] at h
    · simp [h1, h2] at h
  · simp [h1] at h

private theorem n8u_hexDigit_lt {d : UInt8} {v : Nat} (h : hexDigit d = some v) : v < 16 := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := n8u_ofBitVec_ofNat d
  have hxnat : (BitVec.ofNat 8 d.toNat).toNat = d.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := UInt8.toNat_lt d; omega)]
  have hd : d.toNat < 256 := UInt8.toNat_lt d
  rcases n8u_hexDigit_class (BitVec.ofNat 8 d.toNat) d hx h with
    ⟨hu, hv⟩ | ⟨h0, h1, hv⟩ | ⟨h0, h1, h2, hv⟩
  · rw [hxnat] at hv
    have hu' : (d.toNat + 0xd0) % 256 < 10 := by
      have h' := BitVec.ult_iff_toNat_lt.mp hu
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] using h'
    omega
  · rw [hxnat] at hv
    have h0' : ¬ ((d.toNat + 0xd0) % 256 < 10) := by
      have hh : decide ((BitVec.ofNat 8 d.toNat + 0xd0#8).toNat < (0x0a#8).toNat) = false := by
        simpa [BitVec.ult_eq_decide] using h0
      have h' := of_decide_eq_false hh
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] using h'
    have h1' : (d.toNat + 0x9f) % 256 < 6 := by
      have h' := BitVec.ult_iff_toNat_lt.mp h1
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] using h'
    omega
  · rw [hxnat] at hv
    have h0' : ¬ ((d.toNat + 0xd0) % 256 < 10) := by
      have hh : decide ((BitVec.ofNat 8 d.toNat + 0xd0#8).toNat < (0x0a#8).toNat) = false := by
        simpa [BitVec.ult_eq_decide] using h0
      have h' := of_decide_eq_false hh
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] using h'
    have h1' : ¬ ((d.toNat + 0x9f) % 256 < 6) := by
      have hh : decide ((BitVec.ofNat 8 d.toNat + 0x9f#8).toNat < (0x06#8).toNat) = false := by
        simpa [BitVec.ult_eq_decide] using h1
      have h' := of_decide_eq_false hh
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] using h'
    have h2' : (d.toNat + 0xbf) % 256 < 6 := by
      have h' := BitVec.ult_iff_toNat_lt.mp h2
      simpa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] using h'
    omega

private theorem n8u_bv32_add_neg (d v : Nat) (hv : v ≤ d) (hv0 : 0 < v) (hd : d < 2 ^ 32) :
    BitVec.ofNat 32 d + BitVec.ofNat 32 (2 ^ 32 - v) = BitVec.ofNat 32 (d - v) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hd' : d % 2 ^ 32 = d := Nat.mod_eq_of_lt hd
  have hv' : (2 ^ 32 - v) % 2 ^ 32 = 2 ^ 32 - v := Nat.mod_eq_of_lt (by omega)
  rw [hd', hv']
  have hsplit : d + (2 ^ 32 - v) = 2 ^ 32 + (d - v) := by omega
  rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem n8u_pack_hex4 (a0 a1 a2 a3 : BitVec 32)
    (h0 : a0.toNat < 16) (h1 : a1.toNat < 16)
    (h2 : a2.toNat < 16) (h3 : a3.toNat < 16) :
    (a3 ||| ((a2 ||| ((a0 <<< 8) ||| (a1 <<< 4))) <<< 4)).toNat =
      4096 * a0.toNat + 256 * a1.toNat + 16 * a2.toNat + a3.toNat := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hmul8 : ∀ a : Nat, a <<< 8 = a * 256 := by
    intro a; rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from by decide]
  have hmul4 : ∀ a : Nat, a <<< 4 = a * 16 := by
    intro a; rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from by decide]
  have hA0 : (a0.toNat <<< 8) % 2 ^ 32 = a0.toNat <<< 8 :=
    Nat.mod_eq_of_lt (by rw [hmul8]; omega)
  have hA1 : (a1.toNat <<< 4) % 2 ^ 32 = a1.toNat <<< 4 :=
    Nat.mod_eq_of_lt (by rw [hmul4]; omega)
  rw [hA0, hA1]
  have hB : a1.toNat <<< 4 < 2 ^ 8 := by rw [hmul4]; omega
  have hC : a2.toNat < 2 ^ 4 := by omega
  have hD : a3.toNat < 2 ^ 4 := by omega
  have hAB : a0.toNat <<< 8 ||| a1.toNat <<< 4 =
      a0.toNat <<< 8 + a1.toNat <<< 4 :=
    (Nat.shiftLeft_add_eq_or_of_lt hB a0.toNat).symm
  have hP : a0.toNat <<< 8 + a1.toNat <<< 4 =
      (a0.toNat <<< 4 + a1.toNat) <<< 4 := by
    rw [hmul8, hmul4, hmul4]; omega
  have hABC : a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4) =
      (a0.toNat <<< 8 + a1.toNat <<< 4) + a2.toNat := by
    rw [hP, Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt hC (a0.toNat <<< 4 + a1.toNat)).symm
  have hS : ((a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4) % 2 ^ 32 =
      (a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4 := by
    apply Nat.mod_eq_of_lt
    rw [hP]
    have hlor : a2.toNat ||| ((a0.toNat <<< 4 + a1.toNat) <<< 4) =
        ((a0.toNat <<< 4 + a1.toNat) <<< 4) + a2.toNat := by
      rw [Nat.or_comm]
      exact (Nat.shiftLeft_add_eq_or_of_lt hC (a0.toNat <<< 4 + a1.toNat)).symm
    rw [hlor, hmul4, hmul4]
    omega
  have hE : a3.toNat ||| ((a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4) =
      ((a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4) + a3.toNat := by
    rw [Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt hD
      (a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4))).symm
  rw [hAB, hS, hE, hABC]
  rw [hmul8, hmul4]
  omega

set_option maxRecDepth 100000 in
private theorem n8u_hex_digit_contrib (x : BitVec 8) (v : Nat)
    (h : hexDigit (UInt8.ofBitVec x) = some v) :
    (if BitVec.ult (x + 0xd0#8) 0x0a#8 then (0xffffffd0#32 : BitVec 32)
     else if BitVec.ult (x + 0x9f#8) 0x06#8 then (0xffffffa9#32 : BitVec 32)
     else (0xffffffc9#32 : BitVec 32)) + BitVec.ofNat 32 x.toNat
      = BitVec.ofNat 32 v := by
  decide +revert

private theorem n8u_hex4_four_some (d0 d1 d2 d3 : UInt8) (v0 v1 v2 v3 : Nat)
    (h0 : hexDigit d0 = some v0) (h1 : hexDigit d1 = some v1)
    (h2 : hexDigit d2 = some v2) (h3 : hexDigit d3 = some v3) :
    hex4 [d0, d1, d2, d3] 0 = some (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) := by
  simp [hex4, h0, h1, h2, h3]

private theorem n8u_hex4_four_none (d0 d1 d2 d3 : UInt8)
    (h : hexDigit d0 = none ∨ hexDigit d1 = none ∨
         hexDigit d2 = none ∨ hexDigit d3 = none) :
    hex4 [d0, d1, d2, d3] 0 = none := by
  rcases h with h | h | h | h <;> simp [hex4, h]

private theorem n8u_hex4_none_first {d0 d1 d2 d3 : UInt8} {v0 v1 v2 : Nat}
    (h : hex4 [d0, d1, d2, d3] 0 = none)
    (h0 : hexDigit d0 = some v0) (h1 : hexDigit d1 = some v1)
    (h2 : hexDigit d2 = some v2) :
    hexDigit d3 = none := by
  by_cases h3 : hexDigit d3 = none
  · exact h3
  · have hs : ∃ v, hexDigit d3 = some v := by
      cases hd : hexDigit d3 with
      | none => exact absurd hd h3
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v3, hv3⟩ := hs
    rw [n8u_hex4_four_some d0 d1 d2 d3 v0 v1 v2 v3 h0 h1 h2 hv3] at h
    cases h

private theorem n8u_hex4_none_second {d0 d1 d2 d3 : UInt8} {v0 : Nat}
    (h : hex4 [d0, d1, d2, d3] 0 = none) (h0 : hexDigit d0 = some v0) :
    hexDigit d1 = none ∨ (∃ v1, hexDigit d1 = some v1 ∧
      (hexDigit d2 = none ∨ (∃ v2, hexDigit d2 = some v2 ∧ hexDigit d3 = none))) := by
  by_cases h1 : hexDigit d1 = none
  · exact Or.inl h1
  · right
    obtain ⟨v1, hv1⟩ : ∃ v, hexDigit d1 = some v := by
      cases hd : hexDigit d1 with
      | none => exact absurd hd h1
      | some v => exact ⟨v, rfl⟩
    refine ⟨v1, hv1, ?_⟩
    by_cases h2 : hexDigit d2 = none
    · exact Or.inl h2
    · right
      obtain ⟨v2, hv2⟩ : ∃ v, hexDigit d2 = some v := by
        cases hd : hexDigit d2 with
        | none => exact absurd hd h2
        | some v => exact ⟨v, rfl⟩
      exact ⟨v2, hv2, n8u_hex4_none_first h h0 hv1 hv2⟩

private theorem n8u_bytesToNat_singleton (d : UInt8) : bytesToNat [d] = d.toNat := by
  simp [bytesToNat]

/-! #### Block and terminator steps -/

private theorem n8u_step_block (env : Env) (s : State) (name : String)
    (is : List Instr) (term : Term) (s' : State)
    (hpc : s.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some ⟨name, is, term⟩)
    (hbody : denoteCode flatValidateCalls is (n8uStateAt env s) = some s') :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) = execTerm s' term := by
  simp only [step, n8uStateAt_pc, hpc, hfind, hbody]

private theorem n8u_evalICmp_ult_val (x k : BitVec 8) :
    evalICmp .ult x k = (if BitVec.ult x k then (1 : BitVec 1) else 0) := by
  cases h : BitVec.ult x k <;> simp [evalICmp, h]

private theorem n8u_execTerm_condbr_ult8 (s : State) (c : String) (x k : BitVec 8)
    (t f : String)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .ult x k))) :
    execTerm s (.condbr (.reg c) t f) =
      (if BitVec.ult x k then .jump { s with pc := t, pre := some s.pc }
       else .jump { s with pc := f, pre := some s.pc }) := by
  simp only [execTerm, hlook, n8u_evalICmp_ult_val]
  cases h : BitVec.ult x k <;> simp

/-! #### `for.inc.i`: the phi, the digit-0 contribution, and the digit-1 load -/

private theorem n8u_forIncI_step (env : Env) (s : State) (P : String)
    (cx cv : BitVec 32) (d1 : UInt8) (q : Nat)
    (hpc : s.pc = "for.inc.i")
    (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
                            ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr q))
    (hread : readBytes s.mem (q + 3) 1 = some [d1]) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d1.toNat
       let e : Env := n8uCells
        [("%or.cond.1.i", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
         ("%9", .int 8 (x + 0xd0#8)),
         ("%conv.1.i", .int 32 (BitVec.ofNat 32 x.toNat)),
         ("%8", .int 8 x),
         ("%arrayidx.1.i", .ptr (q + 3)),
         ("%sub.i", .int 32 (cx + cv)),
         ("%.sink.i", .int 32 cx)] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc.1.i", pre := some "for.inc.i" }
       else .jump { st with pc := "if.else.1.i", pre := some "for.inc.i" }) := by
  dsimp only
  have hpos : (BitVec.signExtend 64 (3#64)).toNat < 2 ^ 63 := by decide
  have hcode : denoteCode flatValidateCalls flatValidateBodyForIncIInstrs (n8uStateAt env s) =
      some (n8uStateAt (n8uCells
        [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
         ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
         ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
         ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
         ("%arrayidx.1.i", .ptr (q + (3#64).toNat)),
         ("%sub.i", .int 32 (cx + cv)),
         ("%.sink.i", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink.i" (Ty.int 32)
          [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
           ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))],
        Instr.binop "%sub.i" (BinOp.add) 32 (.reg "%.sink.i") (.reg "%conv.i"),
        Instr.gep "%arrayidx.1.i" (Ty.int 8) (.reg "%arrayidx3") (.imm (Const.int 64 0x0000000000000003#64)),
        Instr.load "%8" (Ty.int 8) (.reg "%arrayidx.1.i"),
        Instr.zext "%conv.1.i" 8 32 (.reg "%8"),
        Instr.binop "%9" (BinOp.add) 8 (.reg "%8") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond.1.i" (IPred.ult) 8 (.reg "%9") (.imm (Const.int 8 0x0a#8)) ]
      (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "for.inc.i" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_for_inc_i hcode]
  have hlook : evalOperand (n8uStateAt (n8uCells
      [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
       ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
       ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
       ("%arrayidx.1.i", .ptr (q + (3#64).toNat)),
       ("%sub.i", .int 32 (cx + cv)),
       ("%.sink.i", .int 32 cx)] env) s) (.reg "%or.cond.1.i") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_ult8 _ "%or.cond.1.i" (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8
    "for.inc.1.i" "if.else.1.i" hlook]
  simp only [n8uStateAt]
  rw [hpc]
  rfl

/-! ### Footprints of the green declarations -/





/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_arm_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_arm_simple

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_arm_simple_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_arm_simple_exit

/-- info: '_private.LeanLLVM.JSON.Refinement.JsonTapeValidateBodyIR.0.LeanLLVM.Refinement.JsonTapeValidateBodyIR.n8u_forIncI_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms n8u_forIncI_step

example : ∃ n s', n ≤ flatValidateBodyArmBound + 1 ∧
    (∀ k', runFuel flatValidateCalls (n + k') flatValidateBodyBody
        (stagedState flatValidateBodyBody
          [.ptr 100, .int 64 (BitVec.ofNat 64 (([0x5C, 0x6E] : List UInt8).length)), .ptr 200,
           .ptr 300, .int 64 (BitVec.ofNat 64 ([7] : List Nat).length),
           .int 64 (BitVec.ofNat 64 7), .ptr 400, .ptr 500]
          (flatValidateBodyStagedMem (witnessBodyMem [0x5C, 0x6E] [7]) 1) 1)
      = runFuel flatValidateCalls k' flatValidateBodyBody s') ∧
    FlatValidateBodyCleanupHead (witnessBodyMem [0x5C, 0x6E] [7]) [0x5C, 0x6E] [7]
      100 200 300 400 500 7 1 0 1 s' := by
  have hhyps : FlatValidateBodyArmHyps (witnessBodyMem [0x5C, 0x6E] [7]) 1 [0x5C, 0x6E] [7]
      100 200 300 400 500 7 0 := by
    refine ⟨witness_hyps.1, witness_hyps.2.1, witness_hyps.2.2.2.1, witness_hyps.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.1, by decide,
      witness_hyps.2.2.2.2.2.2.2.1, witness_hyps.2.2.2.2.2.2.2.2.1, witness_hyps.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, witness_hyps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨s, hstep, hhead, hfuel⟩ :=
    flatValidateBody_entry (witnessBodyMem [0x5C, 0x6E] [7]) 1 [0x5C, 0x6E] [7]
      100 200 300 400 500 7 0
      witness_hyps.2.2.1 (by decide) (by decide)
      (by unfold RegionsApart; decide) (by decide)
  obtain ⟨n, s', hn, hrun, hcl⟩ :=
    flatValidateBody_arm_simple (hhead := hhead) (hhyps := hhyps)
      (hprefix := FlatValidateBodyPrefix.refl _ _ _ 0)
      (q := 7) (hq := by decide) (b := 0x5C) (hb := by decide) (hctl := by decide)
      (c1 := 0x6E) (hc1 := by decide) (e := 0x0A) (hsimple := by decide)
  refine ⟨n + 1, s', by omega, ?_, hcl⟩
  intro k'
  rw [show n + 1 + k' = (n + k') + 1 from by omega, hfuel (n + k')]
  exact hrun k'

/-! #### `for.inc.1.i`, `for.inc.2.i`, `if.end56`: the remaining digit-chain blocks -/

private theorem n8u_forInc1I_step (env : Env) (s : State) (P : String)
    (cx cv : BitVec 32) (d1 : UInt8) (q : Nat)
    (hpc : s.pc = "for.inc.1.i")
    (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.1.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr q))
    (hread : readBytes s.mem (q + 4) 1 = some [d1]) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d1.toNat
       let e : Env := n8uCells
        [("%or.cond.2.i", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
         ("%13", .int 8 (x + 0xd0#8)),
         ("%conv.2.i", .int 32 (BitVec.ofNat 32 x.toNat)),
         ("%12", .int 8 x),
         ("%arrayidx.2.i", .ptr (q + 4)),
         ("%sub.1.i", .int 32 (cx + cv)),
         ("%.sink60.i", .int 32 cx)] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc.2.i", pre := some "for.inc.1.i" }
       else .jump { st with pc := "if.else.2.i", pre := some "for.inc.1.i" }) := by
  dsimp only
  have hpos : (BitVec.signExtend 64 (4#64)).toNat < 2 ^ 63 := by decide
  have hcode : denoteCode flatValidateCalls flatValidateBodyForInc1IInstrs (n8uStateAt env s) =
      some (n8uStateAt (n8uCells
        [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
         ("%13", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
         ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
         ("%12", .int 8 (BitVec.ofNat 8 d1.toNat)),
         ("%arrayidx.2.i", .ptr (q + (4#64).toNat)),
         ("%sub.1.i", .int 32 (cx + cv)),
         ("%.sink60.i", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink60.i" (Ty.int 32)
          [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
           ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))],
        Instr.binop "%sub.1.i" (BinOp.add) 32 (.reg "%.sink60.i") (.reg "%conv.1.i"),
        Instr.gep "%arrayidx.2.i" (Ty.int 8) (.reg "%arrayidx3") (.imm (Const.int 64 0x0000000000000004#64)),
        Instr.load "%12" (Ty.int 8) (.reg "%arrayidx.2.i"),
        Instr.zext "%conv.2.i" 8 32 (.reg "%12"),
        Instr.binop "%13" (BinOp.add) 8 (.reg "%12") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond.2.i" (IPred.ult) 8 (.reg "%13") (.imm (Const.int 8 0x0a#8)) ]
      (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "for.inc.1.i" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_for_inc_1_i hcode]
  have hlook : evalOperand (n8uStateAt (n8uCells
      [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
       ("%13", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
       ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%12", .int 8 (BitVec.ofNat 8 d1.toNat)),
       ("%arrayidx.2.i", .ptr (q + (4#64).toNat)),
       ("%sub.1.i", .int 32 (cx + cv)),
       ("%.sink60.i", .int 32 cx)] env) s) (.reg "%or.cond.2.i") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_ult8 _ "%or.cond.2.i" (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8
    "for.inc.2.i" "if.else.2.i" hlook]
  simp only [n8uStateAt]
  rw [hpc]
  rfl

private theorem n8u_forInc2I_step (env : Env) (s : State) (P : String)
    (cx cv si si1 : BitVec 32) (d1 : UInt8) (q : Nat)
    (hpc : s.pc = "for.inc.2.i")
    (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.2.i" = some (.int 32 cv))
    (hsub : lookupName env "%sub.i" = some (.int 32 si))
    (hsub1 : lookupName env "%sub.1.i" = some (.int 32 si1))
    (harr : lookupName env "%arrayidx3" = some (.ptr q))
    (hread : readBytes s.mem (q + 5) 1 = some [d1]) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d1.toNat
       let e : Env := n8uCells
        [("%or.cond.3.i", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
         ("%19", .int 8 (x + 0xd0#8)),
         ("%conv.3.i", .int 32 (BitVec.ofNat 32 x.toNat)),
         ("%18", .int 8 x),
         ("%arrayidx.3.i", .ptr (q + 5)),
         ("%or.2.i", .int 32 (((si1 <<< 4) ||| (si <<< 8)) ||| (cx + cv))),
         ("%shl.2.i", .int 32 ((si1 <<< 4) ||| (si <<< 8))),
         ("%17", .int 32 (si1 <<< 4)),
         ("%16", .int 32 (si <<< 8)),
         ("%sub.2.i", .int 32 (cx + cv)),
         ("%.sink61.i", .int 32 cx)] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "if.end56", pre := some "for.inc.2.i" }
       else .jump { st with pc := "if.else.3.i", pre := some "for.inc.2.i" }) := by
  dsimp only
  have hpos : (BitVec.signExtend 64 (5#64)).toNat < 2 ^ 63 := by decide
  have hcode : denoteCode flatValidateCalls flatValidateBodyForInc2IInstrs (n8uStateAt env s) =
      some (n8uStateAt (n8uCells
        [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
         ("%19", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
         ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
         ("%18", .int 8 (BitVec.ofNat 8 d1.toNat)),
         ("%arrayidx.3.i", .ptr (q + (5#64).toNat)),
         ("%or.2.i", .int 32 (((si1 <<< (4#32).toNat) ||| (si <<< (8#32).toNat)) ||| (cx + cv))),
         ("%shl.2.i", .int 32 ((si1 <<< (4#32).toNat) ||| (si <<< (8#32).toNat))),
         ("%17", .int 32 (si1 <<< (4#32).toNat)),
         ("%16", .int 32 (si <<< (8#32).toNat)),
         ("%sub.2.i", .int 32 (cx + cv)),
         ("%.sink61.i", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink61.i" (Ty.int 32)
          [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
           ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))],
        Instr.binop "%sub.2.i" (BinOp.add) 32 (.reg "%.sink61.i") (.reg "%conv.2.i"),
        Instr.binop "%16" (BinOp.shl) 32 (.reg "%sub.i") (.imm (Const.int 32 0x00000008#32)),
        Instr.binop "%17" (BinOp.shl) 32 (.reg "%sub.1.i") (.imm (Const.int 32 0x00000004#32)),
        Instr.binop "%shl.2.i" (BinOp.or) 32 (.reg "%17") (.reg "%16"),
        Instr.binop "%or.2.i" (BinOp.or) 32 (.reg "%shl.2.i") (.reg "%sub.2.i"),
        Instr.gep "%arrayidx.3.i" (Ty.int 8) (.reg "%arrayidx3") (.imm (Const.int 64 0x0000000000000005#64)),
        Instr.load "%18" (Ty.int 8) (.reg "%arrayidx.3.i"),
        Instr.zext "%conv.3.i" 8 32 (.reg "%18"),
        Instr.binop "%19" (BinOp.add) 8 (.reg "%18") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond.3.i" (IPred.ult) 8 (.reg "%19") (.imm (Const.int 8 0x0a#8)) ]
      (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "for.inc.2.i" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_for_inc_2_i hcode]
  have hlook : evalOperand (n8uStateAt (n8uCells
      [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
       ("%19", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
       ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%18", .int 8 (BitVec.ofNat 8 d1.toNat)),
       ("%arrayidx.3.i", .ptr (q + (5#64).toNat)),
       ("%or.2.i", .int 32 (((si1 <<< (4#32).toNat) ||| (si <<< (8#32).toNat)) ||| (cx + cv))),
       ("%shl.2.i", .int 32 ((si1 <<< (4#32).toNat) ||| (si <<< (8#32).toNat))),
       ("%17", .int 32 (si1 <<< (4#32).toNat)),
       ("%16", .int 32 (si <<< (8#32).toNat)),
       ("%sub.2.i", .int 32 (cx + cv)),
       ("%.sink61.i", .int 32 cx)] env) s) (.reg "%or.cond.3.i") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_ult8 _ "%or.cond.3.i" (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8
    "if.end56" "if.else.3.i" hlook]
  simp only [n8uStateAt]
  rw [hpc]
  rfl

private theorem n8u_ifEnd56_step (env : Env) (s : State) (P : String)
    (cx cv o2 : BitVec 32)
    (hpc : s.pc = "if.end56")
    (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.3.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.3.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.2.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.3.i" = some (.int 32 cv))
    (hor2 : lookupName env "%or.2.i" = some (.int 32 o2)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%22", .int 32 (((cx + cv) ||| (o2 <<< 4)) &&& 0xfffffc00#32)),
         ("%or.3.i", .int 32 ((cx + cv) ||| (o2 <<< 4))),
         ("%shl.3.i", .int 32 (o2 <<< 4)),
         ("%sub.3.i", .int 32 (cx + cv)),
         ("%.sink62.i", .int 32 cx)] env
       let st : State := n8uStateAt e s
       .jump { st with pc := "NodeBlock33", pre := some "if.end56" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd56Instrs (n8uStateAt env s) =
      some (n8uStateAt (n8uCells
        [("%22", .int 32 (((cx + cv) ||| (o2 <<< (4#32).toNat)) &&& 0xfffffc00#32)),
         ("%or.3.i", .int 32 ((cx + cv) ||| (o2 <<< (4#32).toNat))),
         ("%shl.3.i", .int 32 (o2 <<< (4#32).toNat)),
         ("%sub.3.i", .int 32 (cx + cv)),
         ("%.sink62.i", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink62.i" (Ty.int 32)
          [("if.else17.3.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
           ("if.else.3.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("for.inc.2.i", (Operand.imm (Const.int 32 0xffffffd0#32)))],
        Instr.binop "%sub.3.i" (BinOp.add) 32 (.reg "%.sink62.i") (.reg "%conv.3.i"),
        Instr.binop "%shl.3.i" (BinOp.shl) 32 (.reg "%or.2.i") (.imm (Const.int 32 0x00000004#32)),
        Instr.binop "%or.3.i" (BinOp.or) 32 (.reg "%sub.3.i") (.reg "%shl.3.i"),
        Instr.binop "%22" (BinOp.and) 32 (.reg "%or.3.i") (.imm (Const.int 32 0xfffffc00#32)) ]
      (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "if.end56" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_end56 hcode]
  simp only [execTerm, n8uStateAt]
  rw [hpc]
  rfl

set_option maxHeartbeats 2000000

open LeanLLVM.Refinement.BlockEval
open LeanLLVM.Refinement.BlockSemantics


/-! #### Closing the digit chain: the state and route kit -/

private theorem n8u_ofNat8_toNat (d : UInt8) :
    (BitVec.ofNat 8 d.toNat).toNat = d.toNat := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := UInt8.toNat_lt d; omega)

private theorem n8u_hexDigit_ne_none (x : BitVec 8) (d : UInt8) (hxd : UInt8.ofBitVec x = d)
    {v : Nat} (h : hexDigit d = some v)
    (h0 : BitVec.ult (x + 0xd0#8) 0x0a#8 = false)
    (h1 : BitVec.ult (x + 0x9f#8) 0x06#8 = false)
    (h2 : BitVec.ult (x + 0xbf#8) 0x06#8 = false) : False := by
  subst hxd
  rw [n8u_hexDigit_tests x, h0, h1, h2] at h
  cases h

private theorem n8uStateAt_self (s : State) : n8uStateAt s.env s = s := by
  cases s
  rfl

/-- A state written at an environment, with the control fields overwritten: the
shape every block step's successor takes. -/
private def n8uJ (env : Env) (s : State) (pc pre : String) : State :=
  { n8uStateAt env s with pc := pc, pre := some pre }

private theorem n8uJ_def (env : Env) (s : State) (pc pre : String) :
    n8uJ env s pc pre = n8uStateAt env { s with pc := pc, pre := some pre } := by
  cases s
  rfl

private theorem n8u_prefix_trans {s1 s2 s3 : State} {n1 n2 : Nat}
    (h1 : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s1
      = runFuel flatValidateCalls j flatValidateBodyBody s2)
    (h2 : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s2
      = runFuel flatValidateCalls j flatValidateBodyBody s3) :
    ∀ j, runFuel flatValidateCalls (n1 + n2 + j) flatValidateBodyBody s1
      = runFuel flatValidateCalls j flatValidateBodyBody s3 := by
  intro j
  rw [show n1 + n2 + j = n1 + (n2 + j) from by omega, h1 (n2 + j), h2 j]

/-! #### The `if.end52` block and the two-instruction class tests, as `step`s -/

private theorem n8u_ifEnd52_step (env : Env) (s : State) (a : Nat) (d : UInt8)
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 2) 1 = some [d]) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d.toNat
       let e : Env := n8uCells [("%or.cond.i", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
                                ("%5", .int 8 (x + 0xd0#8)),
                                ("%conv.i", .int 32 (BitVec.ofNat 32 x.toNat)),
                                ("%4", .int 8 x),
                                ("%add.ptr53", .ptr (a + 2))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc.i", pre := some "if.end52" }
       else .jump { st with pc := "if.else.i", pre := some "if.end52" }) := by
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd52Instrs (n8uStateAt env s) =
      some (n8uStateAt (n8uCells [("%or.cond.i", .int 1 (evalICmp .ult
          (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
        ("%5", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
        ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
        ("%4", .int 8 (BitVec.ofNat 8 d.toNat)),
        ("%add.ptr53", .ptr (a + (2#64).toNat))] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.gep "%add.ptr53" (Ty.int 8) (.reg "%arrayidx3") (.imm (.int 64 0x0000000000000002#64)),
        Instr.load "%4" (Ty.int 8) (.reg "%add.ptr53"),
        Instr.zext "%conv.i" 8 32 (.reg "%4"),
        Instr.binop "%5" (BinOp.add) 8 (.reg "%4") (.imm (.int 8 0xd0#8)),
        Instr.icmp "%or.cond.i" (IPred.ult) 8 (.reg "%5") (.imm (.int 8 0x0a#8)) ]
      (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "if.end52" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_end52 hcode]
  have hlook : evalOperand (n8uStateAt (n8uCells [("%or.cond.i", .int 1 (evalICmp .ult
      (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
      ("%5", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
      ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
      ("%4", .int 8 (BitVec.ofNat 8 d.toNat)),
      ("%add.ptr53", .ptr (a + (2#64).toNat))] env) s) (.reg "%or.cond.i") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_ult8 _ "%or.cond.i" (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8
    "for.inc.i" "if.else.i" hlook]
  simp only [n8uStateAt]
  rw [hpc]
  rfl

private theorem n8u_test_ult8 (env : Env) (s : State) (name dreg addreg condreg : String)
    (x c k : BitVec 8) (t f : String) (is : List Instr) (term : Term)
    (hpc : s.pc = name)
    (hfind : flatValidateBodyBody.findBlock name = some ⟨name, is, term⟩)
    (his : is = [Instr.binop addreg (BinOp.add) 8 (.reg dreg) (.imm (.int 8 c)),
                 Instr.icmp condreg (IPred.ult) 8 (.reg addreg) (.imm (.int 8 k))])
    (hterm : term = Term.condbr (.reg condreg) t f)
    (hd : lookupName env dreg = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells [(condreg, .int 1 (evalICmp .ult (x + c) k)),
                                (addreg, .int 8 (x + c))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + c) k then .jump { st with pc := t, pre := some name }
       else .jump { st with pc := f, pre := some name }) := by
  dsimp only
  subst is
  subst term
  have hcode : denoteCode flatValidateCalls
      [Instr.binop addreg (BinOp.add) 8 (.reg dreg) (.imm (.int 8 c)),
       Instr.icmp condreg (IPred.ult) 8 (.reg addreg) (.imm (.int 8 k))]
      (n8uStateAt env s) =
      some (n8uStateAt (n8uCells [(condreg, .int 1 (evalICmp .ult (x + c) k)),
        (addreg, .int 8 (x + c))] env) s) := by
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s name _ _ _ hpc hfind hcode]
  have hlook : evalOperand (n8uStateAt (n8uCells
      [(condreg, .int 1 (evalICmp .ult (x + c) k)),
       (addreg, .int 8 (x + c))] env) s) (.reg condreg)
      = some (.int 1 (evalICmp .ult (x + c) k)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_ult8 _ condreg (x + c) k t f hlook]
  simp only [n8uStateAt]
  rw [hpc]

private theorem n8u_ifElseI_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else.i")
    (hd : lookupName env "%4" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond37.i", .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
         ("%6", .int 8 (x + 0x9f#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0x9f#8) 0x06#8 then
         .jump { st with pc := "for.inc.i", pre := some "if.else.i" }
       else .jump { st with pc := "if.else17.i", pre := some "if.else.i" }) :=
  n8u_test_ult8 env s "if.else.i" "%4" "%6" "%or.cond37.i" x 0x9f#8 0x06#8
    "for.inc.i" "if.else17.i" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else_i (by rfl) (by rfl) hd

private theorem n8u_ifElse17I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else17.i")
    (hd : lookupName env "%4" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond38.i", .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
         ("%7", .int 8 (x + 0xbf#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xbf#8) 0x06#8 then
         .jump { st with pc := "for.inc.i", pre := some "if.else17.i" }
       else .jump { st with pc := "cleanup134.sink.split", pre := some "if.else17.i" }) :=
  n8u_test_ult8 env s "if.else17.i" "%4" "%7" "%or.cond38.i" x 0xbf#8 0x06#8
    "for.inc.i" "cleanup134.sink.split" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_i (by rfl) (by rfl) hd

private theorem n8u_ifElse1I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else.1.i")
    (hd : lookupName env "%8" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond37.1.i", .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
         ("%10", .int 8 (x + 0x9f#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0x9f#8) 0x06#8 then
         .jump { st with pc := "for.inc.1.i", pre := some "if.else.1.i" }
       else .jump { st with pc := "if.else17.1.i", pre := some "if.else.1.i" }) :=
  n8u_test_ult8 env s "if.else.1.i" "%8" "%10" "%or.cond37.1.i" x 0x9f#8 0x06#8
    "for.inc.1.i" "if.else17.1.i" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else_1_i (by rfl) (by rfl) hd

private theorem n8u_ifElse17_1I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else17.1.i")
    (hd : lookupName env "%8" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond38.1.i", .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
         ("%11", .int 8 (x + 0xbf#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xbf#8) 0x06#8 then
         .jump { st with pc := "for.inc.1.i", pre := some "if.else17.1.i" }
       else .jump { st with pc := "cleanup134.sink.split", pre := some "if.else17.1.i" }) :=
  n8u_test_ult8 env s "if.else17.1.i" "%8" "%11" "%or.cond38.1.i" x 0xbf#8 0x06#8
    "for.inc.1.i" "cleanup134.sink.split" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_1_i (by rfl) (by rfl) hd

private theorem n8u_ifElse2I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else.2.i")
    (hd : lookupName env "%12" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond37.2.i", .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
         ("%14", .int 8 (x + 0x9f#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0x9f#8) 0x06#8 then
         .jump { st with pc := "for.inc.2.i", pre := some "if.else.2.i" }
       else .jump { st with pc := "if.else17.2.i", pre := some "if.else.2.i" }) :=
  n8u_test_ult8 env s "if.else.2.i" "%12" "%14" "%or.cond37.2.i" x 0x9f#8 0x06#8
    "for.inc.2.i" "if.else17.2.i" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else_2_i (by rfl) (by rfl) hd

private theorem n8u_ifElse17_2I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else17.2.i")
    (hd : lookupName env "%12" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond38.2.i", .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
         ("%15", .int 8 (x + 0xbf#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xbf#8) 0x06#8 then
         .jump { st with pc := "for.inc.2.i", pre := some "if.else17.2.i" }
       else .jump { st with pc := "cleanup134.sink.split", pre := some "if.else17.2.i" }) :=
  n8u_test_ult8 env s "if.else17.2.i" "%12" "%15" "%or.cond38.2.i" x 0xbf#8 0x06#8
    "for.inc.2.i" "cleanup134.sink.split" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_2_i (by rfl) (by rfl) hd

private theorem n8u_ifElse3I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else.3.i")
    (hd : lookupName env "%18" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond37.3.i", .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
         ("%20", .int 8 (x + 0x9f#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0x9f#8) 0x06#8 then
         .jump { st with pc := "if.end56", pre := some "if.else.3.i" }
       else .jump { st with pc := "if.else17.3.i", pre := some "if.else.3.i" }) :=
  n8u_test_ult8 env s "if.else.3.i" "%18" "%20" "%or.cond37.3.i" x 0x9f#8 0x06#8
    "if.end56" "if.else17.3.i" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else_3_i (by rfl) (by rfl) hd

private theorem n8u_ifElse17_3I_step (env : Env) (s : State) (x : BitVec 8)
    (hpc : s.pc = "if.else17.3.i")
    (hd : lookupName env "%18" = some (.int 8 x)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond38.3.i", .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
         ("%21", .int 8 (x + 0xbf#8))] env
       let st : State := n8uStateAt e s
       if BitVec.ult (x + 0xbf#8) 0x06#8 then
         .jump { st with pc := "if.end56", pre := some "if.else17.3.i" }
       else .jump { st with pc := "cleanup134.sink.split", pre := some "if.else17.3.i" }) :=
  n8u_test_ult8 env s "if.else17.3.i" "%18" "%21" "%or.cond38.3.i" x 0xbf#8 0x06#8
    "if.end56" "cleanup134.sink.split" _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_3_i (by rfl) (by rfl) hd

/-! #### The three-way class route, written once -/

/-- From a `for.inc`-shaped block whose `%or.cond` test reads the digit `x`, the
three emitted class tests route to the next block (`next`) through the block
itself or through `if.else`/`if.else17`, and the false-false branch reaches the
sink.  The statement returns the route actually taken, with the environment the
next step will read and the test facts that justify the class constant. -/
private theorem n8u_digit_route
    (env : Env) (s : State) (x : BitVec 8) (cells : List (String × Value))
    (nameD next nameE1 nameE2 sink : String)
    (d1r a1r c1r d2r a2r c2r : String)
    (is1 : List Instr) (term1 : Term) (is2 : List Instr) (term2 : Term)
    (hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells cells env) s next nameD)
       else .jump (n8uJ (n8uCells cells env) s nameE1 nameD)))
    (hfind1 : flatValidateBodyBody.findBlock nameE1 = some ⟨nameE1, is1, term1⟩)
    (his1 : is1 = [Instr.binop a1r (BinOp.add) 8 (.reg d1r) (.imm (.int 8 0x9f#8)),
                   Instr.icmp c1r (IPred.ult) 8 (.reg a1r) (.imm (.int 8 0x06#8))])
    (hterm1 : term1 = Term.condbr (.reg c1r) next nameE2)
    (hfind2 : flatValidateBodyBody.findBlock nameE2 = some ⟨nameE2, is2, term2⟩)
    (his2 : is2 = [Instr.binop a2r (BinOp.add) 8 (.reg d2r) (.imm (.int 8 0xbf#8)),
                   Instr.icmp c2r (IPred.ult) 8 (.reg a2r) (.imm (.int 8 0x06#8))])
    (hterm2 : term2 = Term.condbr (.reg c2r) next sink)
    (hd1 : lookupName (n8uCells cells env) d1r = some (.int 8 x))
    (hd2 : lookupName (n8uCells
        [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
         (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) d2r = some (.int 8 x))
    (hclass : BitVec.ult (x + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (x + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (x + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (x + 0xbf#8) 0x06#8 = false)) :
    (∃ (e : Env) (s' : State),
      (∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s' = n8uJ e s next nameD ∧ e = n8uCells cells env ∧
      BitVec.ult (x + 0xd0#8) 0x0a#8 = true) ∨
    (∃ (e : Env) (s' : State),
      (∀ j, runFuel flatValidateCalls (2 + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s' = n8uJ e s next nameE1 ∧
      e = n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                    (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env) ∧
      BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
      BitVec.ult (x + 0x9f#8) 0x06#8 = true) ∨
    (∃ (e : Env) (s' : State),
      (∀ j, runFuel flatValidateCalls (3 + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s' = n8uJ e s next nameE2 ∧
      e = n8uCells [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
                    (a2r, .int 8 (x + 0xbf#8))]
            (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                       (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) ∧
      BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
      BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
      BitVec.ult (x + 0xbf#8) 0x06#8 = true) ∨
    (∃ (e : Env) (s' : State),
      (∀ j, runFuel flatValidateCalls (3 + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s' = n8uJ e s sink nameE2 ∧
      e = n8uCells [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
                    (a2r, .int 8 (x + 0xbf#8))]
            (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                       (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) ∧
      BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
      BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
      BitVec.ult (x + 0xbf#8) 0x06#8 = false) := by
  rcases hclass with hA | ⟨hB0, hB1⟩ | ⟨hC0, hC1, hC2⟩ | ⟨hD0, hD1, hD2⟩
  · have hstepA : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
        .jump (n8uJ (n8uCells cells env) s next nameD) := by
      rw [hstep, if_pos hA]
    refine Or.inl ⟨n8uCells cells env, n8uJ (n8uCells cells env) s next nameD,
      ?_, rfl, rfl, hA⟩
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepA j]
  · have hstepA : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
        .jump (n8uJ (n8uCells cells env) s nameE1 nameD) := by
      rw [hstep]
      rw [if_neg (by rw [hB0]; decide)]
    have hstepB1 : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt (n8uCells cells env)
          { s with pc := nameE1, pre := some nameD }) =
        (if BitVec.ult (x + 0x9f#8) 0x06#8 then
           .jump (n8uJ (n8uCells
             [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s next nameE1)
         else .jump (n8uJ (n8uCells
             [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1)) := by
      have h := n8u_test_ult8 (n8uCells cells env)
        { s with pc := nameE1, pre := some nameD } nameE1 d1r a1r c1r x 0x9f#8 0x06#8
        next nameE2 is1 term1 (by rfl) hfind1 his1 hterm1 hd1
      simpa only [n8uJ, n8uStateAt] using h
    refine Or.inr (Or.inl ⟨n8uCells
      [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
       (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env),
      n8uJ (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                      (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s next nameE1,
      ?_, rfl, rfl, hB0, hB1⟩)
    intro j
    rw [show 2 + j = (1 + j) + 1 from by omega,
      n8_runFuel_jump_succ hstepA (1 + j), n8uJ_def]
    rw [show 1 + j = j + 1 from by omega,
      n8_runFuel_jump_succ (by rw [hstepB1, if_pos hB1]) j]
  · have hstepA : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
        .jump (n8uJ (n8uCells cells env) s nameE1 nameD) := by
      rw [hstep]
      rw [if_neg (by rw [hC0]; decide)]
    have hstepB1 : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt (n8uCells cells env)
          { s with pc := nameE1, pre := some nameD }) =
        (if BitVec.ult (x + 0x9f#8) 0x06#8 then
           .jump (n8uJ (n8uCells
             [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s next nameE1)
         else .jump (n8uJ (n8uCells
             [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1)) := by
      have h := n8u_test_ult8 (n8uCells cells env)
        { s with pc := nameE1, pre := some nameD } nameE1 d1r a1r c1r x 0x9f#8 0x06#8
        next nameE2 is1 term1 (by rfl) hfind1 his1 hterm1 hd1
      simpa only [n8uJ, n8uStateAt] using h
    have hstepB1' : step flatValidateCalls flatValidateBodyBody
        (n8uJ (n8uCells
          [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
           (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1) =
        (if BitVec.ult (x + 0xbf#8) 0x06#8 then
           .jump (n8uJ (n8uCells
             [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
              (a2r, .int 8 (x + 0xbf#8))]
              (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                         (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
             s next nameE2)
         else .jump (n8uJ (n8uCells
             [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
              (a2r, .int 8 (x + 0xbf#8))]
              (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                         (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
             s sink nameE2)) := by
      rw [n8uJ_def]
      have h := n8u_test_ult8 (n8uCells
          [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
           (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env))
        { s with pc := nameE2, pre := some nameE1 } nameE2 d2r a2r c2r x 0xbf#8 0x06#8
        next sink is2 term2 (by rfl) hfind2 his2 hterm2 hd2
      simpa only [n8uJ, n8uStateAt] using h
    have hstepB1A : step flatValidateCalls flatValidateBodyBody
        (n8uJ (n8uCells
          [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
           (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1) =
        .jump (n8uJ (n8uCells
          [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
           (a2r, .int 8 (x + 0xbf#8))]
           (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                      (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
          s next nameE2) := by
      rw [hstepB1', if_pos hC2]
    refine Or.inr (Or.inr (Or.inl ⟨n8uCells
      [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
       (a2r, .int 8 (x + 0xbf#8))]
        (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                   (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)),
      n8uJ (n8uCells
        [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
         (a2r, .int 8 (x + 0xbf#8))]
          (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                     (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
        s next nameE2,
      ?_, rfl, rfl, hC0, hC1, hC2⟩))
    intro j
    rw [show 3 + j = (1 + (1 + j)) + 1 from by omega,
      n8_runFuel_jump_succ hstepA (1 + (1 + j)), n8uJ_def]
    rw [show 1 + (1 + j) = (1 + j) + 1 from by omega,
      n8_runFuel_jump_succ
        (by rw [hstepB1]; rw [if_neg (by rw [hC1]; decide)]) (1 + j)]
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepB1A j]
  · have hstepA : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
        .jump (n8uJ (n8uCells cells env) s nameE1 nameD) := by
      rw [hstep]
      rw [if_neg (by rw [hD0]; decide)]
    have hstepB1 : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt (n8uCells cells env)
          { s with pc := nameE1, pre := some nameD }) =
        (if BitVec.ult (x + 0x9f#8) 0x06#8 then
           .jump (n8uJ (n8uCells
             [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s next nameE1)
         else .jump (n8uJ (n8uCells
             [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1)) := by
      have h := n8u_test_ult8 (n8uCells cells env)
        { s with pc := nameE1, pre := some nameD } nameE1 d1r a1r c1r x 0x9f#8 0x06#8
        next nameE2 is1 term1 (by rfl) hfind1 his1 hterm1 hd1
      simpa only [n8uJ, n8uStateAt] using h
    have hstepB1' : step flatValidateCalls flatValidateBodyBody
        (n8uJ (n8uCells
          [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
           (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1) =
        (if BitVec.ult (x + 0xbf#8) 0x06#8 then
           .jump (n8uJ (n8uCells
             [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
              (a2r, .int 8 (x + 0xbf#8))]
              (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                         (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
             s next nameE2)
         else .jump (n8uJ (n8uCells
             [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
              (a2r, .int 8 (x + 0xbf#8))]
              (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                         (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
             s sink nameE2)) := by
      rw [n8uJ_def]
      have h := n8u_test_ult8 (n8uCells
          [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
           (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env))
        { s with pc := nameE2, pre := some nameE1 } nameE2 d2r a2r c2r x 0xbf#8 0x06#8
        next sink is2 term2 (by rfl) hfind2 his2 hterm2 hd2
      simpa only [n8uJ, n8uStateAt] using h
    have hstepB1D : step flatValidateCalls flatValidateBodyBody
        (n8uJ (n8uCells
          [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
           (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) s nameE2 nameE1) =
        .jump (n8uJ (n8uCells
          [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
           (a2r, .int 8 (x + 0xbf#8))]
           (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                      (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
          s sink nameE2) := by
      rw [hstepB1']
      rw [if_neg (by rw [hD2]; decide)]
    refine Or.inr (Or.inr (Or.inr ⟨n8uCells
      [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
       (a2r, .int 8 (x + 0xbf#8))]
        (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                   (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)),
      n8uJ (n8uCells
        [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
         (a2r, .int 8 (x + 0xbf#8))]
          (n8uCells [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
                     (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)))
        s sink nameE2,
      ?_, rfl, rfl, hD0, hD1, hD2⟩))
    intro j
    rw [show 3 + j = (1 + (1 + j)) + 1 from by omega,
      n8_runFuel_jump_succ hstepA (1 + (1 + j)), n8uJ_def]
    rw [show 1 + (1 + j) = (1 + j) + 1 from by omega,
      n8_runFuel_jump_succ
        (by rw [hstepB1]; rw [if_neg (by rw [hD1]; decide)]) (1 + j)]
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepB1D j]

/-! #### The success route at each classifying block -/

private theorem n8u_ifEnd52_push
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 : UInt8) (v0 : Nat)
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 2) 1 = some [d0])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hhex : hexDigit d0 = some v0) :
    ∃ (n : Nat) (P : String) (cx : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "for.inc.i" ∧ s'.pre = some P ∧
      phiIncoming P [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
                      ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                      ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))]
        = some (.imm (.int 32 cx)) ∧
      cx + BitVec.ofNat 32 d0.toNat = BitVec.ofNat 32 v0 ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat)) ∧
      lookupName s'.env "%arrayidx3" = some (.ptr a) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d0.toNat) = d0 := n8u_ofBitVec_ofNat d0
  have hxnat : (BitVec.ofNat 8 d0.toNat).toNat = d0.toNat := n8u_ofNat8_toNat d0
  have hcontr := n8u_hex_digit_contrib (BitVec.ofNat 8 d0.toNat) v0 (by rw [hx]; exact hhex)
  rw [hxnat] at hcontr
  have hclass : BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d0.toNat) d0 hx hhex with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (a + 2))] env) s "for.inc.i" "if.end52")
       else .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (a + 2))] env) s "if.else.i" "if.end52")) := by
    rw [n8u_ifEnd52_step env s a d0 hpc harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d0.toNat)
      [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
       ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
       ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
       ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
       ("%add.ptr53", .ptr (a + 2))]
      "if.end52" "for.inc.i" "if.else.i" "if.else17.i" "cleanup134.sink.split"
      "%4" "%6" "%or.cond37.i" "%4" "%7" "%or.cond38.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, "if.end52", 0xffffffd0#32, n8uJ e s "for.inc.i" "if.end52",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hA] at hcontr
      exact hcontr
    · show lookupName e "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
          = BitVec.ofNat 32 d0.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · subst s'
    refine ⟨2, "if.else.i", 0xffffffa9#32, n8uJ e s "for.inc.i" "if.else.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr
      exact hcontr
    · show lookupName e "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
          = BitVec.ofNat 32 d0.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · subst s'
    refine ⟨3, "if.else17.i", 0xffffffc9#32, n8uJ e s "for.inc.i" "if.else17.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr
      exact hcontr
    · show lookupName e "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
          = BitVec.ofNat 32 d0.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d0.toNat) d0 hx hhex hD0 hD1 hD2)

private theorem n8u_forIncI_push
    (env : Env) (s : State) (P : String) (cx cv : BitVec 32)
    (a k q pos0 : Nat) (d : UInt8) (v0 v : Nat)
    (hsubval : cx + cv = BitVec.ofNat 32 v0)
    (hpc : s.pc = "for.inc.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
                            ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 3) 1 = some [d])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hhex : hexDigit d = some v) :
    ∃ (n : Nat) (P' : String) (cx' : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "for.inc.1.i" ∧ s'.pre = some P' ∧
      phiIncoming P' [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                       ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                       ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
        = some (.imm (.int 32 cx')) ∧
      cx' + BitVec.ofNat 32 d.toNat = BitVec.ofNat 32 v ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
      lookupName s'.env "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat)) ∧
      lookupName s'.env "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat)) ∧
      lookupName s'.env "%arrayidx3" = some (.ptr a) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := n8u_ofBitVec_ofNat d
  have hxnat : (BitVec.ofNat 8 d.toNat).toNat = d.toNat := n8u_ofNat8_toNat d
  have hcontr := n8u_hex_digit_contrib (BitVec.ofNat 8 d.toNat) v (by rw [hx]; exact hhex)
  rw [hxnat] at hcontr
  have hclass : BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d.toNat) d hx hhex with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.1.i", .ptr (a + 3)),
            ("%sub.i", .int 32 (cx + cv)),
            ("%.sink.i", .int 32 cx)] env) s "for.inc.1.i" "for.inc.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.1.i", .ptr (a + 3)),
            ("%sub.i", .int 32 (cx + cv)),
            ("%.sink.i", .int 32 cx)] env) s "if.else.1.i" "for.inc.i")) := by
    rw [n8u_forIncI_step env s P cx cv d a hpc hpre hinc hconv harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d.toNat)
      [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
       ("%9", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
       ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
       ("%8", .int 8 (BitVec.ofNat 8 d.toNat)),
       ("%arrayidx.1.i", .ptr (a + 3)),
       ("%sub.i", .int 32 (cx + cv)),
       ("%.sink.i", .int 32 cx)]
      "for.inc.i" "for.inc.1.i" "if.else.1.i" "if.else17.1.i" "cleanup134.sink.split"
      "%8" "%10" "%or.cond37.1.i" "%8" "%11" "%or.cond38.1.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_1_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_1_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, "for.inc.i", 0xffffffd0#32, n8uJ e s "for.inc.1.i" "for.inc.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hA] at hcontr
      exact hcontr
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · subst s'
    refine ⟨2, "if.else.1.i", 0xffffffa9#32, n8uJ e s "for.inc.1.i" "if.else.1.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr
      exact hcontr
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · subst s'
    refine ⟨3, "if.else17.1.i", 0xffffffc9#32, n8uJ e s "for.inc.1.i" "if.else17.1.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr
      exact hcontr
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d.toNat) d hx hhex hD0 hD1 hD2)

private theorem n8u_or3_of_contrib
    (v0 v1 v2 v3 : Nat) (cx2 cv2 cx3 cv3 : BitVec 32)
    (hc2 : cx2 + cv2 = BitVec.ofNat 32 v2)
    (hc3 : cx3 + cv3 = BitVec.ofNat 32 v3)
    (hv0 : v0 < 16) (hv1 : v1 < 16) (hv2 : v2 < 16) (hv3 : v3 < 16) :
    ((cx3 + cv3) ||| ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
      (cx2 + cv2)) <<< 4)) =
      BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) := by
  rw [hc3, hc2]
  have hA : ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) =
      ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)) := BitVec.or_comm _ _
  have hB : ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
      BitVec.ofNat 32 v2)) =
      (BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))) := by
    rw [hA, BitVec.or_comm _ (BitVec.ofNat 32 v2)]
  rw [hB]
  have hpack := n8u_pack_hex4 (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1)
    (BitVec.ofNat 32 v2) (BitVec.ofNat 32 v3)
    (by rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv0)
    (by rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv1)
    (by rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv2)
    (by rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv3)
  apply BitVec.eq_of_toNat_eq
  rw [hpack]
  have e0 : (BitVec.ofNat 32 v0).toNat = v0 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e1 : (BitVec.ofNat 32 v1).toNat = v1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 32 v2).toNat = v2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (BitVec.ofNat 32 v3).toNat = v3 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hR : (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)).toNat
      = v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e0, e1, e2, e3, hR]
  omega

private theorem n8u_forInc1I_push
    (env : Env) (s : State) (P : String) (cx cv : BitVec 32)
    (a k q pos0 : Nat) (d : UInt8) (v0 v1 v : Nat)
    (hsubval : cx + cv = BitVec.ofNat 32 v1)
    (hpc : s.pc = "for.inc.1.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.1.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 4) 1 = some [d])
    (hsubi : lookupName env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)))
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hhex : hexDigit d = some v) :
    ∃ (n : Nat) (P' : String) (cx' : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "for.inc.2.i" ∧ s'.pre = some P' ∧
      phiIncoming P' [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                       ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                       ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
        = some (.imm (.int 32 cx')) ∧
      cx' + BitVec.ofNat 32 d.toNat = BitVec.ofNat 32 v ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1)) ∧
      lookupName s'.env "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat)) ∧
      lookupName s'.env "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat)) ∧
      lookupName s'.env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
      lookupName s'.env "%arrayidx3" = some (.ptr a) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := n8u_ofBitVec_ofNat d
  have hxnat : (BitVec.ofNat 8 d.toNat).toNat = d.toNat := n8u_ofNat8_toNat d
  have hcontr := n8u_hex_digit_contrib (BitVec.ofNat 8 d.toNat) v (by rw [hx]; exact hhex)
  rw [hxnat] at hcontr
  have hclass : BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d.toNat) d hx hhex with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.2.i", .ptr (a + 4)),
            ("%sub.1.i", .int 32 (cx + cv)),
            ("%.sink60.i", .int 32 cx)] env) s "for.inc.2.i" "for.inc.1.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.2.i", .ptr (a + 4)),
            ("%sub.1.i", .int 32 (cx + cv)),
            ("%.sink60.i", .int 32 cx)] env) s "if.else.2.i" "for.inc.1.i")) := by
    rw [n8u_forInc1I_step env s P cx cv d a hpc hpre hinc hconv harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d.toNat)
      [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
       ("%13", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
       ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
       ("%12", .int 8 (BitVec.ofNat 8 d.toNat)),
       ("%arrayidx.2.i", .ptr (a + 4)),
       ("%sub.1.i", .int 32 (cx + cv)),
       ("%.sink60.i", .int 32 cx)]
      "for.inc.1.i" "for.inc.2.i" "if.else.2.i" "if.else17.2.i" "cleanup134.sink.split"
      "%12" "%14" "%or.cond37.2.i" "%12" "%15" "%or.cond38.2.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_2_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_2_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, "for.inc.1.i", 0xffffffd0#32, n8uJ e s "for.inc.2.i" "for.inc.1.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hA] at hcontr
      exact hcontr
    · show lookupName e "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · subst s'
    refine ⟨2, "if.else.2.i", 0xffffffa9#32, n8uJ e s "for.inc.2.i" "if.else.2.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr
      exact hcontr
    · show lookupName e "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · subst s'
    refine ⟨3, "if.else17.2.i", 0xffffffc9#32, n8uJ e s "for.inc.2.i" "if.else17.2.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr
      exact hcontr
    · show lookupName e "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d.toNat) d hx hhex hD0 hD1 hD2)

private theorem n8u_forInc2I_push
    (env : Env) (s : State) (P : String) (cx : BitVec 32)
    (a k q pos0 : Nat) (d2 d3 : UInt8) (v0 v1 v2 v3 : Nat)
    (hsubval : cx + BitVec.ofNat 32 d2.toNat = BitVec.ofNat 32 v2)
    (hv0 : v0 < 16) (hv1 : v1 < 16) (hv2 : v2 < 16)
    (hpc : s.pc = "for.inc.2.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hcv2 : lookupName env "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d2.toNat)))
    (hsubi : lookupName env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)))
    (hsub1 : lookupName env "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1)))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hhex3 : hexDigit d3 = some v3) :
    ∃ (n : Nat) (s' : State),
      n ≤ 10 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "NodeBlock33" ∧ s'.pre = some "if.end56" ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%or.3.i" =
        some (.int 32 (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3))) ∧
      lookupName s'.env "%22" = some (.int 32
        (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32)) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
  have hx3 : UInt8.ofBitVec (BitVec.ofNat 8 d3.toNat) = d3 := n8u_ofBitVec_ofNat d3
  have hxnat3 : (BitVec.ofNat 8 d3.toNat).toNat = d3.toNat := n8u_ofNat8_toNat d3
  have hcontr3 := n8u_hex_digit_contrib (BitVec.ofNat 8 d3.toNat) v3 (by rw [hx3]; exact hhex3)
  rw [hxnat3] at hcontr3
  have hclass : BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d3.toNat) d3 hx3 hhex3 with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (a + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx + BitVec.ofNat 32 d2.toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
            ("%.sink61.i", .int 32 cx)] env) s "if.end56" "for.inc.2.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (a + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx + BitVec.ofNat 32 d2.toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
            ("%.sink61.i", .int 32 cx)] env) s "if.else.3.i" "for.inc.2.i")) := by
    rw [n8u_forInc2I_step env s P cx (BitVec.ofNat 32 d2.toNat)
      (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3 a hpc hpre hinc hcv2 hsubi hsub1 harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d3.toNat)
      [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
       ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
       ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
       ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
       ("%arrayidx.3.i", .ptr (a + 5)),
       ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
         (cx + BitVec.ofNat 32 d2.toNat))),
       ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
       ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
       ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
       ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
       ("%.sink61.i", .int 32 cx)]
      "for.inc.2.i" "if.end56" "if.else.3.i" "if.else17.3.i" "cleanup134.sink.split"
      "%18" "%20" "%or.cond37.3.i" "%18" "%21" "%or.cond38.3.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_3_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_3_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    have hc3 : (0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat
        = BitVec.ofNat 32 v3 := by
      rw [if_pos hA] at hcontr3
      exact hcontr3
    have hval3 := n8u_or3_of_contrib v0 v1 v2 v3 cx (BitVec.ofNat 32 d2.toNat)
      0xffffffd0#32 (BitVec.ofNat 32 d3.toNat) hsubval hc3 hv0 hv1 hv2
      (n8u_hexDigit_lt hhex3)
    let c3 : List (String × Value) :=
      [("%22", .int 32 ((((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)),
       ("%or.3.i", .int 32 (((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4))),
       ("%shl.3.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)),
       ("%sub.3.i", .int 32 ((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat)),
       ("%.sink62.i", .int 32 (0xffffffd0#32 : BitVec 32))]
    have h22 : ((((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
          (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)
        = (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32) := by
      rw [hval3]
    have hconv3 : lookupName e "%conv.3.i" = some (.int 32 (BitVec.ofNat 32 d3.toNat)) := by
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat
          = BitVec.ofNat 32 d3.toNat from by rw [hxnat3]]
      n8u_lk
    have hor2 : lookupName e "%or.2.i" = some (.int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))) := by
      rw [he]; n8u_lk
    have hstepE : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt e { s with pc := "if.end56", pre := some "for.inc.2.i" }) =
        .jump (n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56") := by
      rw [n8u_ifEnd56_step e { s with pc := "if.end56", pre := some "for.inc.2.i" }
        "for.inc.2.i" 0xffffffd0#32 (BitVec.ofNat 32 d3.toNat)
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))
        rfl rfl (by decide) hconv3 hor2]
      dsimp only
      rfl
    refine ⟨1 + 1, n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56",
      by omega, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (1 : Nat) + 1 + j = 1 + (1 + j) from by omega, hrun (1 + j)]
      rw [n8uJ_def]
      rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepE j]
    · show lookupName (n8uCells c3 e) "%or.3.i" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)))
      dsimp only [c3]
      rw [← hval3]; n8u_lk
    · show lookupName (n8uCells c3 e) "%22" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32))
      dsimp only [c3]
      rw [← h22]; n8u_lk
    · show lookupName (n8uCells c3 e) "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      dsimp only [c3]
      rw [he]; n8u_lk
  · subst s'
    have hc3 : (0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat
        = BitVec.ofNat 32 v3 := by
      rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr3
      exact hcontr3
    have hval3 := n8u_or3_of_contrib v0 v1 v2 v3 cx (BitVec.ofNat 32 d2.toNat)
      0xffffffa9#32 (BitVec.ofNat 32 d3.toNat) hsubval hc3 hv0 hv1 hv2
      (n8u_hexDigit_lt hhex3)
    let c3 : List (String × Value) :=
      [("%22", .int 32 ((((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)),
       ("%or.3.i", .int 32 (((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4))),
       ("%shl.3.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)),
       ("%sub.3.i", .int 32 ((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat)),
       ("%.sink62.i", .int 32 (0xffffffa9#32 : BitVec 32))]
    have h22 : ((((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
          (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)
        = (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32) := by
      rw [hval3]
    have hconv3 : lookupName e "%conv.3.i" = some (.int 32 (BitVec.ofNat 32 d3.toNat)) := by
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat
          = BitVec.ofNat 32 d3.toNat from by rw [hxnat3]]
      n8u_lk
    have hor2 : lookupName e "%or.2.i" = some (.int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))) := by
      rw [he]; n8u_lk
    have hstepE : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt e { s with pc := "if.end56", pre := some "if.else.3.i" }) =
        .jump (n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56") := by
      rw [n8u_ifEnd56_step e { s with pc := "if.end56", pre := some "if.else.3.i" }
        "if.else.3.i" 0xffffffa9#32 (BitVec.ofNat 32 d3.toNat)
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))
        rfl rfl (by decide) hconv3 hor2]
      dsimp only
      rfl
    refine ⟨2 + 1, n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56",
      by omega, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (2 : Nat) + 1 + j = 2 + (1 + j) from by omega, hrun (1 + j)]
      rw [n8uJ_def]
      rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepE j]
    · show lookupName (n8uCells c3 e) "%or.3.i" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)))
      dsimp only [c3]
      rw [← hval3]; n8u_lk
    · show lookupName (n8uCells c3 e) "%22" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32))
      dsimp only [c3]
      rw [← h22]; n8u_lk
    · show lookupName (n8uCells c3 e) "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      dsimp only [c3]
      rw [he]; n8u_lk
  · subst s'
    have hc3 : (0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat
        = BitVec.ofNat 32 v3 := by
      rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr3
      exact hcontr3
    have hval3 := n8u_or3_of_contrib v0 v1 v2 v3 cx (BitVec.ofNat 32 d2.toNat)
      0xffffffc9#32 (BitVec.ofNat 32 d3.toNat) hsubval hc3 hv0 hv1 hv2
      (n8u_hexDigit_lt hhex3)
    let c3 : List (String × Value) :=
      [("%22", .int 32 ((((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)),
       ("%or.3.i", .int 32 (((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4))),
       ("%shl.3.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)),
       ("%sub.3.i", .int 32 ((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat)),
       ("%.sink62.i", .int 32 (0xffffffc9#32 : BitVec 32))]
    have h22 : ((((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
          (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)
        = (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32) := by
      rw [hval3]
    have hconv3 : lookupName e "%conv.3.i" = some (.int 32 (BitVec.ofNat 32 d3.toNat)) := by
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat
          = BitVec.ofNat 32 d3.toNat from by rw [hxnat3]]
      n8u_lk
    have hor2 : lookupName e "%or.2.i" = some (.int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))) := by
      rw [he]; n8u_lk
    have hstepE : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt e { s with pc := "if.end56", pre := some "if.else17.3.i" }) =
        .jump (n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56") := by
      rw [n8u_ifEnd56_step e { s with pc := "if.end56", pre := some "if.else17.3.i" }
        "if.else17.3.i" 0xffffffc9#32 (BitVec.ofNat 32 d3.toNat)
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))
        rfl rfl (by decide) hconv3 hor2]
      dsimp only
      rfl
    refine ⟨3 + 1, n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56",
      by omega, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (3 : Nat) + 1 + j = 3 + (1 + j) from by omega, hrun (1 + j)]
      rw [n8uJ_def]
      rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepE j]
    · show lookupName (n8uCells c3 e) "%or.3.i" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)))
      dsimp only [c3]
      rw [← hval3]; n8u_lk
    · show lookupName (n8uCells c3 e) "%22" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32))
      dsimp only [c3]
      rw [← h22]; n8u_lk
    · show lookupName (n8uCells c3 e) "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      dsimp only [c3]
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d3.toNat) d3 hx3 hhex3 hD0 hD1 hD2)

private theorem n8u_false_of_true_false {a : Bool} (h : a = true) (h' : a = false) : False := by
  rw [h] at h'
  exact Bool.noConfusion h'

/-- The four refusals that reach `cleanup134.sink.split` from the `\u` chain, as
the fixture's `%.sink` phi carries them: each selects reason `6`. -/
private def n8uSinkReasonPhi : List (String × Operand) :=
  [("if.else17.i", .imm (.int 32 6)), ("if.else17.1.i", .imm (.int 32 6)),
   ("if.else17.2.i", .imm (.int 32 6)), ("if.else17.3.i", .imm (.int 32 6))]

private theorem n8u_sink_reason {P : String}
    (hP : P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
      P = "if.else17.3.i") :
    phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) := by
  rcases hP with rfl | rfl | rfl | rfl <;> decide

private theorem n8u_sink_of_fail0
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 : UInt8)
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 2) 1 = some [d0])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hnone : hexDigit d0 = none) :
    ∃ (n : Nat) (P : String) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some P ∧
      (P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
        P = "if.else17.3.i") ∧
      phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = lookupName env "%conv" ∧
      lookupName s'.env "%reason" = lookupName env "%reason" ∧
      lookupName s'.env "%off" = lookupName env "%off" ∧
      lookupName s'.env "%xj" = lookupName env "%xj"
      := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d0.toNat) = d0 := n8u_ofBitVec_ofNat d0
  obtain ⟨hf0, hf1, hf2⟩ := n8u_hexDigit_none (BitVec.ofNat 8 d0.toNat) d0 hx hnone
  have hclass : BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8 = false) :=
    Or.inr (Or.inr (Or.inr ⟨hf0, hf1, hf2⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (a + 2))] env) s "for.inc.i" "if.end52")
       else .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (a + 2))] env) s "if.else.i" "if.end52")) := by
    rw [n8u_ifEnd52_step env s a d0 hpc harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d0.toNat)
      [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
       ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
       ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
       ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
       ("%add.ptr53", .ptr (a + 2))]
      "if.end52" "for.inc.i" "if.else.i" "if.else17.i" "cleanup134.sink.split"
      "%4" "%6" "%or.cond37.i" "%4" "%7" "%or.cond38.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · exact False.elim (n8u_false_of_true_false hA hf0)
  · exact False.elim (n8u_false_of_true_false hB1 hf1)
  · exact False.elim (n8u_false_of_true_false hC2 hf2)
  · subst s'
    refine ⟨3, "if.else17.i", n8uJ e s "cleanup134.sink.split" "if.else17.i",
      by omega, hrun, rfl, rfl, Or.inl rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact n8u_sink_reason (Or.inl rfl)
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = lookupName env "%conv"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%reason" = lookupName env "%reason"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%off" = lookupName env "%off"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%xj" = lookupName env "%xj"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
private theorem n8u_sink_of_fail1
    (env : Env) (s : State) (P : String) (cx cv : BitVec 32)
    (a k q pos0 : Nat) (d1 : UInt8)
    (hpc : s.pc = "for.inc.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
                            ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 3) 1 = some [d1])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hnone : hexDigit d1 = none) :
    ∃ (n : Nat) (P : String) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some P ∧
      (P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
        P = "if.else17.3.i") ∧
      phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = lookupName env "%conv" ∧
      lookupName s'.env "%reason" = lookupName env "%reason" ∧
      lookupName s'.env "%off" = lookupName env "%off" ∧
      lookupName s'.env "%xj" = lookupName env "%xj"
      := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d1.toNat) = d1 := n8u_ofBitVec_ofNat d1
  obtain ⟨hf0, hf1, hf2⟩ := n8u_hexDigit_none (BitVec.ofNat 8 d1.toNat) d1 hx hnone
  have hclass : BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d1.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d1.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d1.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xbf#8) 0x06#8 = false) :=
    Or.inr (Or.inr (Or.inr ⟨hf0, hf1, hf2⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
            ("%arrayidx.1.i", .ptr (a + 3)),
            ("%sub.i", .int 32 (cx + cv)),
            ("%.sink.i", .int 32 cx)] env) s "for.inc.1.i" "for.inc.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
            ("%arrayidx.1.i", .ptr (a + 3)),
            ("%sub.i", .int 32 (cx + cv)),
            ("%.sink.i", .int 32 cx)] env) s "if.else.1.i" "for.inc.i")) := by
    rw [n8u_forIncI_step env s P cx cv d1 a hpc hpre hinc hconv harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d1.toNat)
      [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
       ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
       ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
       ("%arrayidx.1.i", .ptr (a + 3)),
       ("%sub.i", .int 32 (cx + cv)),
       ("%.sink.i", .int 32 cx)]
      "for.inc.i" "for.inc.1.i" "if.else.1.i" "if.else17.1.i" "cleanup134.sink.split"
      "%8" "%10" "%or.cond37.1.i" "%8" "%11" "%or.cond38.1.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_1_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_1_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · exact False.elim (n8u_false_of_true_false hA hf0)
  · exact False.elim (n8u_false_of_true_false hB1 hf1)
  · exact False.elim (n8u_false_of_true_false hC2 hf2)
  · subst s'
    refine ⟨3, "if.else17.1.i", n8uJ e s "cleanup134.sink.split" "if.else17.1.i",
      by omega, hrun, rfl, rfl, Or.inr (Or.inl rfl), ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact n8u_sink_reason (Or.inr (Or.inl rfl))
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = lookupName env "%conv"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%reason" = lookupName env "%reason"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%off" = lookupName env "%off"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%xj" = lookupName env "%xj"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
private theorem n8u_sink_of_fail2
    (env : Env) (s : State) (P : String) (cx cv : BitVec 32)
    (a k q pos0 : Nat) (d2 : UInt8)
    (hpc : s.pc = "for.inc.1.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.1.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 4) 1 = some [d2])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hnone : hexDigit d2 = none) :
    ∃ (n : Nat) (P : String) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some P ∧
      (P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
        P = "if.else17.3.i") ∧
      phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = lookupName env "%conv" ∧
      lookupName s'.env "%reason" = lookupName env "%reason" ∧
      lookupName s'.env "%off" = lookupName env "%off" ∧
      lookupName s'.env "%xj" = lookupName env "%xj"
      := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d2.toNat) = d2 := n8u_ofBitVec_ofNat d2
  obtain ⟨hf0, hf1, hf2⟩ := n8u_hexDigit_none (BitVec.ofNat 8 d2.toNat) d2 hx hnone
  have hclass : BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d2.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d2.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d2.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xbf#8) 0x06#8 = false) :=
    Or.inr (Or.inr (Or.inr ⟨hf0, hf1, hf2⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d2.toNat)),
            ("%arrayidx.2.i", .ptr (a + 4)),
            ("%sub.1.i", .int 32 (cx + cv)),
            ("%.sink60.i", .int 32 cx)] env) s "for.inc.2.i" "for.inc.1.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d2.toNat)),
            ("%arrayidx.2.i", .ptr (a + 4)),
            ("%sub.1.i", .int 32 (cx + cv)),
            ("%.sink60.i", .int 32 cx)] env) s "if.else.2.i" "for.inc.1.i")) := by
    rw [n8u_forInc1I_step env s P cx cv d2 a hpc hpre hinc hconv harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d2.toNat)
      [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
       ("%13", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
       ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
       ("%12", .int 8 (BitVec.ofNat 8 d2.toNat)),
       ("%arrayidx.2.i", .ptr (a + 4)),
       ("%sub.1.i", .int 32 (cx + cv)),
       ("%.sink60.i", .int 32 cx)]
      "for.inc.1.i" "for.inc.2.i" "if.else.2.i" "if.else17.2.i" "cleanup134.sink.split"
      "%12" "%14" "%or.cond37.2.i" "%12" "%15" "%or.cond38.2.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_2_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_2_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · exact False.elim (n8u_false_of_true_false hA hf0)
  · exact False.elim (n8u_false_of_true_false hB1 hf1)
  · exact False.elim (n8u_false_of_true_false hC2 hf2)
  · subst s'
    refine ⟨3, "if.else17.2.i", n8uJ e s "cleanup134.sink.split" "if.else17.2.i",
      by omega, hrun, rfl, rfl, Or.inr (Or.inr (Or.inl rfl)), ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact n8u_sink_reason (Or.inr (Or.inr (Or.inl rfl)))
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = lookupName env "%conv"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%reason" = lookupName env "%reason"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%off" = lookupName env "%off"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%xj" = lookupName env "%xj"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
private theorem n8u_sink_of_fail3
    (env : Env) (s : State) (P : String) (cx : BitVec 32)
    (a k q pos0 : Nat) (d2 d3 : UInt8) (v0 v1 : Nat)
    (hpc : s.pc = "for.inc.2.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hcv2 : lookupName env "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d2.toNat)))
    (hsubi : lookupName env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)))
    (hsub1 : lookupName env "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1)))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hnone : hexDigit d3 = none) :
    ∃ (n : Nat) (P : String) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some P ∧
      (P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
        P = "if.else17.3.i") ∧
      phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = lookupName env "%conv" ∧
      lookupName s'.env "%reason" = lookupName env "%reason" ∧
      lookupName s'.env "%off" = lookupName env "%off" ∧
      lookupName s'.env "%xj" = lookupName env "%xj"
      := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d3.toNat) = d3 := n8u_ofBitVec_ofNat d3
  obtain ⟨hf0, hf1, hf2⟩ := n8u_hexDigit_none (BitVec.ofNat 8 d3.toNat) d3 hx hnone
  have hclass : BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8 = false) :=
    Or.inr (Or.inr (Or.inr ⟨hf0, hf1, hf2⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (a + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx + BitVec.ofNat 32 d2.toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
            ("%.sink61.i", .int 32 cx)] env) s "if.end56" "for.inc.2.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (a + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx + BitVec.ofNat 32 d2.toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
            ("%.sink61.i", .int 32 cx)] env) s "if.else.3.i" "for.inc.2.i")) := by
    rw [n8u_forInc2I_step env s P cx (BitVec.ofNat 32 d2.toNat)
      (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3 a hpc hpre hinc hcv2 hsubi hsub1 harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d3.toNat)
      [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
       ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
       ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
       ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
       ("%arrayidx.3.i", .ptr (a + 5)),
       ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
         (cx + BitVec.ofNat 32 d2.toNat))),
       ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
       ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
       ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
       ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
       ("%.sink61.i", .int 32 cx)]
      "for.inc.2.i" "if.end56" "if.else.3.i" "if.else17.3.i" "cleanup134.sink.split"
      "%18" "%20" "%or.cond37.3.i" "%18" "%21" "%or.cond38.3.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_3_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_3_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · exact False.elim (n8u_false_of_true_false hA hf0)
  · exact False.elim (n8u_false_of_true_false hB1 hf1)
  · exact False.elim (n8u_false_of_true_false hC2 hf2)
  · subst s'
    refine ⟨3, "if.else17.3.i", n8uJ e s "cleanup134.sink.split" "if.else17.3.i",
      by omega, hrun, rfl, rfl, Or.inr (Or.inr (Or.inr rfl)), ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact n8u_sink_reason (Or.inr (Or.inr (Or.inr rfl)))
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = lookupName env "%conv"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%reason" = lookupName env "%reason"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%off" = lookupName env "%off"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
    · show lookupName e "%xj" = lookupName env "%xj"
      rw [he]
      simp only [n8uCells]
      repeat rw [lookupName_cons_ne _ _ (by decide)]
private theorem n8u_hex4_chain_some
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 d1 d2 d3 : UInt8)
    (v0 v1 v2 v3 : Nat)
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hr0 : readBytes s.mem (a + 2) 1 = some [d0])
    (hr1 : readBytes s.mem (a + 3) 1 = some [d1])
    (hr2 : readBytes s.mem (a + 4) 1 = some [d2])
    (hr3 : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (h0 : hexDigit d0 = some v0) (h1 : hexDigit d1 = some v1)
    (h2 : hexDigit d2 = some v2) (h3 : hexDigit d3 = some v3) :
    ∃ (n : Nat) (s' : State), n ≤ flatValidateBodyArmBound ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "NodeBlock33" ∧ s'.pre = some "if.end56" ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%or.3.i" =
        some (.int 32 (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3))) ∧
      lookupName s'.env "%22" = some (.int 32
        (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32)) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      hex4 [d0, d1, d2, d3] 0 =
        some (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) := by
  obtain ⟨n0, P0, cx0, s0, hn0, hrun0, hpc0, hpre0, hinc0', hc0, hmem0, hnext0,
    hcvi0, harr0, hi0, hcv0, hsb0⟩ :=
    n8u_ifEnd52_push env s a k q pos0 d0 v0 hpc harr hr0 hinc0 hconv0 hsub0 h0
  have hread1' : readBytes s0.mem (a + 3) 1 = some [d1] := by rw [hmem0]; exact hr1
  obtain ⟨n1, P1, cx1, s1, hn1, hrun1, hpc1, hpre1, hinc1', hc1, hmem1, hnext1,
    hsubi1, hcv1, h8_1, harr1, hi1, hcv1', hsb1⟩ :=
    n8u_forIncI_push s0.env s0 P0 cx0 (BitVec.ofNat 32 d0.toNat) a k q pos0 d1 v0 v1
      hc0 hpc0 hpre0 hinc0' hcvi0 harr0 hread1' hi0 hcv0 hsb0 h1
  have hread2' : readBytes s1.mem (a + 4) 1 = some [d2] := by
    rw [hmem1, hmem0]; exact hr2
  obtain ⟨n2, P2, cx2, s2, hn2, hrun2, hpc2, hpre2, hinc2', hc2, hmem2, hnext2,
    hsub1_2, hcv2, h12_2, hsubi2, harr2, hi2, hcv2', hsb2⟩ :=
    n8u_forInc1I_push s1.env s1 P1 cx1 (BitVec.ofNat 32 d1.toNat) a k q pos0 d2 v0 v1 v2
      hc1 hpc1 hpre1 hinc1' hcv1 harr1 hread2' hsubi1 hi1 hcv1' hsb1 h2
  have hread3' : readBytes s2.mem (a + 5) 1 = some [d3] := by
    rw [hmem2, hmem1, hmem0]; exact hr3
  obtain ⟨n3, s3, hn3, hrun3, hpc3, hpre3, hmem3, hnext3, hor3, h22, hi3, hcv3, hsb3⟩ :=
    n8u_forInc2I_push s2.env s2 P2 cx2 a k q pos0 d2 d3 v0 v1 v2 v3 hc2
      (n8u_hexDigit_lt h0) (n8u_hexDigit_lt h1) (n8u_hexDigit_lt h2)
      hpc2 hpre2 hinc2' hcv2 hsubi2 hsub1_2 harr2 hread3' hi2 hcv2' hsb2 h3
  have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
      = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
    intro j
    rw [← n8uStateAt_self s0]
    exact hrun1 j
  have hrun2' : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
      = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
    intro j
    rw [← n8uStateAt_self s1]
    exact hrun2 j
  have hrun3' : ∀ j, runFuel flatValidateCalls (n3 + j) flatValidateBodyBody s2
      = runFuel flatValidateCalls j flatValidateBodyBody s3 := by
    intro j
    rw [← n8uStateAt_self s2]
    exact hrun3 j
  have hr01 : ∀ j, runFuel flatValidateCalls (n0 + n1 + j) flatValidateBodyBody
        (n8uStateAt env s) = runFuel flatValidateCalls j flatValidateBodyBody s1 :=
    n8u_prefix_trans hrun0 hrun1'
  have hr012 : ∀ j, runFuel flatValidateCalls (n0 + n1 + n2 + j) flatValidateBodyBody
        (n8uStateAt env s) = runFuel flatValidateCalls j flatValidateBodyBody s2 :=
    n8u_prefix_trans hr01 hrun2'
  have hr0123 : ∀ j, runFuel flatValidateCalls (n0 + n1 + n2 + n3 + j) flatValidateBodyBody
        (n8uStateAt env s) = runFuel flatValidateCalls j flatValidateBodyBody s3 :=
    n8u_prefix_trans hr012 hrun3'
  have hmem3s : s3.mem = s.mem := by rw [hmem3, hmem2, hmem1, hmem0]
  have hnext3s : s3.next = s.next := by rw [hnext3, hnext2, hnext1, hnext0]
  refine ⟨n0 + n1 + n2 + n3, s3, by unfold flatValidateBodyArmBound; omega, hr0123,
    hpc3, hpre3, hmem3s, hnext3s, hor3, h22, hi3, hcv3, hsb3, ?_⟩
  exact n8u_hex4_four_some d0 d1 d2 d3 v0 v1 v2 v3 h0 h1 h2 h3

private theorem n8u_hex4_chain_none
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 d1 d2 d3 : UInt8)
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hr0 : readBytes s.mem (a + 2) 1 = some [d0])
    (hr1 : readBytes s.mem (a + 3) 1 = some [d1])
    (hr2 : readBytes s.mem (a + 4) 1 = some [d2])
    (hr3 : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hnone : hex4 [d0, d1, d2, d3] 0 = none) :
    ∃ (n : Nat) (P : String) (s' : State), n ≤ flatValidateBodyArmBound ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some P ∧
      (P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
        P = "if.else17.3.i") ∧
      phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
  cases hd0 : hexDigit d0 with
  | none =>
    obtain ⟨n, P, s', hn, hrun, hpc', hpre', hdisj, hreason, hmem, hnext, hinc', _, _, _, _⟩ :=
      n8u_sink_of_fail0 env s a k q pos0 d0 hpc harr hr0 hinc0 hconv0 hsub0 hd0
    exact ⟨n, P, s', by unfold flatValidateBodyArmBound; omega, hrun, hpc', hpre',
      hdisj, hreason, hmem, hnext, hinc'⟩
  | some v0 =>
    obtain ⟨n0, P0, cx0, s0, hn0, hrun0, hpc0, hpre0, hinc0', hc0, hmem0, hnext0,
      hcvi0, harr0, hi0, hcv0, hsb0⟩ :=
      n8u_ifEnd52_push env s a k q pos0 d0 v0 hpc harr hr0 hinc0 hconv0 hsub0 hd0
    have hread1' : readBytes s0.mem (a + 3) 1 = some [d1] := by rw [hmem0]; exact hr1
    cases hd1 : hexDigit d1 with
    | none =>
      obtain ⟨n1, P1, s1, hn1, hrun1, hpc1, hpre1, hdisj, hreason, hmem1, hnext1,
        hinc1, _, _, _, _⟩ :=
        n8u_sink_of_fail1 s0.env s0 P0 cx0 (BitVec.ofNat 32 d0.toNat) a k q pos0 d1
          hpc0 hpre0 hinc0' hcvi0 harr0 hread1' hi0 hcv0 hsb0 hd1
      have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
          = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
        intro j
        rw [← n8uStateAt_self s0]
        exact hrun1 j
      have hr := n8u_prefix_trans hrun0 hrun1'
      have hmem1s : s1.mem = s.mem := by rw [hmem1, hmem0]
      have hnext1s : s1.next = s.next := by rw [hnext1, hnext0]
      exact ⟨n0 + n1, P1, s1, by unfold flatValidateBodyArmBound; omega, hr, hpc1,
        hpre1, hdisj, hreason, hmem1s, hnext1s, hinc1⟩
    | some v1 =>
      obtain ⟨n1, P1, cx1, s1, hn1, hrun1, hpc1, hpre1, hinc1', hc1, hmem1, hnext1,
        hsubi1, hcv1, h8_1, harr1, hi1, hcv1', hsb1⟩ :=
        n8u_forIncI_push s0.env s0 P0 cx0 (BitVec.ofNat 32 d0.toNat) a k q pos0 d1
          v0 v1 hc0 hpc0 hpre0 hinc0' hcvi0 harr0 hread1' hi0 hcv0 hsb0 hd1
      have hread2' : readBytes s1.mem (a + 4) 1 = some [d2] := by
        rw [hmem1, hmem0]; exact hr2
      cases hd2 : hexDigit d2 with
      | none =>
        obtain ⟨n2, P2, s2, hn2, hrun2, hpc2, hpre2, hdisj, hreason, hmem2, hnext2,
          hinc2, _, _, _, _⟩ :=
          n8u_sink_of_fail2 s1.env s1 P1 cx1 (BitVec.ofNat 32 d1.toNat) a k q pos0 d2
            hpc1 hpre1 hinc1' hcv1 harr1 hread2' hi1 hcv1' hsb1 hd2
        have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
            = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
          intro j
          rw [← n8uStateAt_self s0]
          exact hrun1 j
        have hrun2' : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
            = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
          intro j
          rw [← n8uStateAt_self s1]
          exact hrun2 j
        have hr := n8u_prefix_trans (n8u_prefix_trans hrun0 hrun1') hrun2'
        have hmem2s : s2.mem = s.mem := by rw [hmem2, hmem1, hmem0]
        have hnext2s : s2.next = s.next := by rw [hnext2, hnext1, hnext0]
        exact ⟨n0 + n1 + n2, P2, s2, by unfold flatValidateBodyArmBound; omega, hr,
          hpc2, hpre2, hdisj, hreason, hmem2s, hnext2s, hinc2⟩
      | some v2 =>
        obtain ⟨n2, P2, cx2, s2, hn2, hrun2, hpc2, hpre2, hinc2', hc2, hmem2, hnext2,
          hsub1_2, hcv2, h12_2, hsubi2, harr2, hi2, hcv2', hsb2⟩ :=
          n8u_forInc1I_push s1.env s1 P1 cx1 (BitVec.ofNat 32 d1.toNat) a k q pos0 d2
            v0 v1 v2 hc1 hpc1 hpre1 hinc1' hcv1 harr1 hread2' hsubi1 hi1 hcv1' hsb1 hd2
        have hread3' : readBytes s2.mem (a + 5) 1 = some [d3] := by
          rw [hmem2, hmem1, hmem0]; exact hr3
        have hd3none : hexDigit d3 = none := n8u_hex4_none_first hnone hd0 hd1 hd2
        obtain ⟨n3, P3, s3, hn3, hrun3, hpc3, hpre3, hdisj, hreason, hmem3, hnext3,
          hinc3, _, _, _, _⟩ :=
          n8u_sink_of_fail3 s2.env s2 P2 cx2 a k q pos0 d2 d3 v0 v1
            hpc2 hpre2 hinc2' hcv2 hsubi2 hsub1_2 harr2 hread3' hi2 hcv2' hsb2 hd3none
        have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
            = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
          intro j
          rw [← n8uStateAt_self s0]
          exact hrun1 j
        have hrun2' : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
            = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
          intro j
          rw [← n8uStateAt_self s1]
          exact hrun2 j
        have hrun3' : ∀ j, runFuel flatValidateCalls (n3 + j) flatValidateBodyBody s2
            = runFuel flatValidateCalls j flatValidateBodyBody s3 := by
          intro j
          rw [← n8uStateAt_self s2]
          exact hrun3 j
        have hr := n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans hrun0 hrun1')
          hrun2') hrun3'
        have hmem3s : s3.mem = s.mem := by rw [hmem3, hmem2, hmem1, hmem0]
        have hnext3s : s3.next = s.next := by rw [hnext3, hnext2, hnext1, hnext0]
        exact ⟨n0 + n1 + n2 + n3, P3, s3, by unfold flatValidateBodyArmBound; omega, hr,
          hpc3, hpre3, hdisj, hreason, hmem3s, hnext3s, hinc3⟩

/-! ### The surrogate-class dispatch and the pair arm: block steps

The compare chain `NodeBlock33` → `LeafBlock29`/`LeafBlock31` selects the
surrogate class; `if.then61`..`if.end106` are the pair arm's blocks.  Each step
below evaluates one block's straight-line run at an opaque environment and names
the successor the terminator takes. -/

private theorem n8u_evalICmp_eq {w : Nat} (x k : BitVec w) :
    evalICmp .eq x k = (if x = k then (1 : BitVec 1) else 0) := by
  by_cases h : x = k
  · subst h; simp [evalICmp]
  · rw [if_neg h]; simp [evalICmp, h]

private theorem n8u_evalICmp_slt {w : Nat} (x k : BitVec w) :
    evalICmp .slt x k = (if BitVec.slt x k then (1 : BitVec 1) else 0) := by
  cases h : BitVec.slt x k <;> simp [evalICmp, h]

private theorem n8u_evalICmp_ugt {w : Nat} (x k : BitVec w) :
    evalICmp .ugt x k = (if BitVec.ult k x then (1 : BitVec 1) else 0) := by
  cases h : BitVec.ult k x <;> simp [evalICmp, h]

private theorem n8u_execTerm_condbr_bit (s : State) (c t f : String) (bit : BitVec 1)
    (hlook : evalOperand s (.reg c) = some (.int 1 bit)) :
    execTerm s (.condbr (.reg c) t f) =
      (if bit = 1 then .jump { s with pc := t, pre := some s.pc }
       else .jump { s with pc := f, pre := some s.pc }) := by
  simp only [execTerm, hlook]
  rcases n8u_bit_one_eq_zero_or_one bit with h | h <;> subst h <;> simp

private theorem n8u_execTerm_condbr_eq (s : State) (c t f : String) {w : Nat}
    (x k : BitVec w)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .eq x k))) :
    execTerm s (.condbr (.reg c) t f) =
      (if x = k then .jump { s with pc := t, pre := some s.pc }
       else .jump { s with pc := f, pre := some s.pc }) := by
  rw [n8u_evalICmp_eq] at hlook
  rw [n8u_execTerm_condbr_bit s c t f (if x = k then (1 : BitVec 1) else 0) hlook]
  by_cases h : x = k <;> simp [h]

private theorem n8u_execTerm_condbr_slt (s : State) (c t f : String) {w : Nat}
    (x k : BitVec w)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .slt x k))) :
    execTerm s (.condbr (.reg c) t f) =
      (if BitVec.slt x k then .jump { s with pc := t, pre := some s.pc }
       else .jump { s with pc := f, pre := some s.pc }) := by
  rw [n8u_evalICmp_slt] at hlook
  rw [n8u_execTerm_condbr_bit s c t f (if BitVec.slt x k then (1 : BitVec 1) else 0) hlook]
  cases h : BitVec.slt x k <;> simp

private theorem n8u_execTerm_condbr_ugt (s : State) (c t f : String) {w : Nat}
    (x k : BitVec w)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .ugt x k))) :
    execTerm s (.condbr (.reg c) t f) =
      (if BitVec.ult k x then .jump { s with pc := t, pre := some s.pc }
       else .jump { s with pc := f, pre := some s.pc }) := by
  rw [n8u_evalICmp_ugt] at hlook
  rw [n8u_execTerm_condbr_bit s c t f (if BitVec.ult k x then (1 : BitVec 1) else 0) hlook]
  cases h : BitVec.ult k x <;> simp

private theorem n8u_execTerm_condbr_bit_at (s : State) (c t f name : String)
    (bit : BitVec 1)
    (hlook : evalOperand s (.reg c) = some (.int 1 bit)) (hpc : s.pc = name) :
    execTerm s (.condbr (.reg c) t f) =
      (if bit = 1 then .jump { s with pc := t, pre := some name }
       else .jump { s with pc := f, pre := some name }) := by
  rw [n8u_execTerm_condbr_bit s c t f bit hlook, hpc]

private theorem n8u_execTerm_condbr_eq_at (s : State) (c t f name : String) {w : Nat}
    (x k : BitVec w)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .eq x k)))
    (hpc : s.pc = name) :
    execTerm s (.condbr (.reg c) t f) =
      (if x = k then .jump { s with pc := t, pre := some name }
       else .jump { s with pc := f, pre := some name }) := by
  rw [n8u_execTerm_condbr_eq s c t f x k hlook, hpc]

private theorem n8u_execTerm_condbr_slt_at (s : State) (c t f name : String) {w : Nat}
    (x k : BitVec w)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .slt x k)))
    (hpc : s.pc = name) :
    execTerm s (.condbr (.reg c) t f) =
      (if BitVec.slt x k then .jump { s with pc := t, pre := some name }
       else .jump { s with pc := f, pre := some name }) := by
  rw [n8u_execTerm_condbr_slt s c t f x k hlook, hpc]

private theorem n8u_execTerm_condbr_ugt_at (s : State) (c t f name : String) {w : Nat}
    (x k : BitVec w)
    (hlook : evalOperand s (.reg c) = some (.int 1 (evalICmp .ugt x k)))
    (hpc : s.pc = name) :
    execTerm s (.condbr (.reg c) t f) =
      (if BitVec.ult k x then .jump { s with pc := t, pre := some name }
       else .jump { s with pc := f, pre := some name }) := by
  rw [n8u_execTerm_condbr_ugt s c t f x k hlook, hpc]

private theorem n8u_execTerm_condbr_select_at (s : State) (c t f name : String)
    (x : BitVec 32) (y : BitVec 1)
    (hlook : evalOperand s (.reg c) =
      some (if evalICmp .eq x 0x00000000#32 = 1 then .int 1 (0x1#1)
            else .int 1 y)) (hpc : s.pc = name) :
    execTerm s (.condbr (.reg c) t f) =
      (if evalICmp .eq x 0x00000000#32 = 1 then
         .jump { s with pc := t, pre := some name }
       else if y = 1 then .jump { s with pc := t, pre := some name }
       else .jump { s with pc := f, pre := some name }) := by
  by_cases hb : evalICmp .eq x 0x00000000#32 = 1
  · have hl : evalOperand s (.reg c) = some (.int 1 (0x1#1)) := by
      rw [if_pos hb] at hlook; exact hlook
    rw [n8u_execTerm_condbr_bit_at s c t f name (0x1#1) hl hpc, if_pos hb]
    exact if_pos rfl
  · have hl : evalOperand s (.reg c) = some (.int 1 y) := by
      rw [if_neg hb] at hlook; exact hlook
    rw [n8u_execTerm_condbr_bit_at s c t f name y hl hpc, if_neg hb]

private theorem n8u_evalOperands_lifetime (env : Env) (s : State) (lo : Nat)
    (hlo : lookupName env "%lo" = some (.ptr lo)) :
    evalOperands (n8uStateAt env s)
        [(Ty.int 64, .imm (.int 64 0x0000000000000004#64)), (Ty.ptr, .reg "%lo")] =
      some [.int 64 0x0000000000000004#64, .ptr lo] := by
  simp [evalOperands, n8u_evalOperand_lit_of,
    n8u_evalOperand_reg_of env s "%lo" (.ptr lo) hlo]

private theorem n8u_nodeBlock33_step (env : Env) (s : State) (cx : BitVec 32)
    (hpc : s.pc = "NodeBlock33")
    (h22 : lookupName env "%22" = some (.int 32 cx)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells [("%Pivot34", .int 1 (evalICmp .slt cx 0x0000dc00#32))] env
       let st : State := n8uStateAt e s
       if BitVec.slt cx 0x0000dc00#32 then
         .jump { st with pc := "LeafBlock29", pre := some "NodeBlock33" }
       else .jump { st with pc := "LeafBlock31", pre := some "NodeBlock33" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyNodeBlock33Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells [("%Pivot34", .int 1 (evalICmp .slt cx 0x0000dc00#32))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.icmp "%Pivot34" (IPred.slt) 32 (Operand.reg "%22")
        (Operand.imm (Const.int 32 0x0000dc00#32))] (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "NodeBlock33" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock33 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells [("%Pivot34", .int 1 (evalICmp .slt cx 0x0000dc00#32))] env) s)
      (.reg "%Pivot34") = some (.int 1 (evalICmp .slt cx 0x0000dc00#32)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_slt_at _ "%Pivot34" "LeafBlock29" "LeafBlock31" "NodeBlock33"
    cx 0x0000dc00#32 hlook hpc]

private theorem n8u_leafBlock29_step (env : Env) (s : State) (cx : BitVec 32)
    (hpc : s.pc = "LeafBlock29")
    (h22 : lookupName env "%22" = some (.int 32 cx)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env :=
         n8uCells [("%SwitchLeaf30", .int 1 (evalICmp .eq cx 0x0000d800#32))] env
       let st : State := n8uStateAt e s
       if cx = 0x0000d800#32 then
         .jump { st with pc := "if.then61", pre := some "LeafBlock29" }
       else .jump { st with pc := "if.end106", pre := some "LeafBlock29" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyLeafBlock29Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells [("%SwitchLeaf30", .int 1 (evalICmp .eq cx 0x0000d800#32))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.icmp "%SwitchLeaf30" (IPred.eq) 32 (Operand.reg "%22")
        (Operand.imm (Const.int 32 0x0000d800#32))] (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "LeafBlock29" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock29 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells [("%SwitchLeaf30", .int 1 (evalICmp .eq cx 0x0000d800#32))] env) s)
      (.reg "%SwitchLeaf30") = some (.int 1 (evalICmp .eq cx 0x0000d800#32)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_eq_at _ "%SwitchLeaf30" "if.then61" "if.end106" "LeafBlock29"
    cx 0x0000d800#32 hlook hpc]

private theorem n8u_leafBlock31_step (env : Env) (s : State) (cx : BitVec 32)
    (hpc : s.pc = "LeafBlock31")
    (h22 : lookupName env "%22" = some (.int 32 cx)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env :=
         n8uCells [("%SwitchLeaf32", .int 1 (evalICmp .eq cx 0x0000dc00#32))] env
       let st : State := n8uStateAt e s
       if cx = 0x0000dc00#32 then
         .jump { st with pc := "cleanup134.sink.split", pre := some "LeafBlock31" }
       else .jump { st with pc := "if.end106", pre := some "LeafBlock31" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyLeafBlock31Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells [("%SwitchLeaf32", .int 1 (evalICmp .eq cx 0x0000dc00#32))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.icmp "%SwitchLeaf32" (IPred.eq) 32 (Operand.reg "%22")
        (Operand.imm (Const.int 32 0x0000dc00#32))] (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "LeafBlock31" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock31 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells [("%SwitchLeaf32", .int 1 (evalICmp .eq cx 0x0000dc00#32))] env) s)
      (.reg "%SwitchLeaf32") = some (.int 1 (evalICmp .eq cx 0x0000dc00#32)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_eq_at _ "%SwitchLeaf32" "cleanup134.sink.split" "if.end106"
    "LeafBlock31" cx 0x0000dc00#32 hlook hpc]

private theorem n8u_ifThen61_step (env : Env) (s : State)
    (sx lx : BitVec 64)
    (hpc : s.pc = "if.then61")
    (hsub : lookupName env "%sub" = some (.int 64 sx))
    (hlen : lookupName env "%len" = some (.int 64 lx)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%cmp63.not", .int 1 (evalICmp .ugt (sx + 0x000000000000000c#64) lx)),
         ("%add62", .int 64 (sx + 0x000000000000000c#64))] env
       let st : State := n8uStateAt e s
       if BitVec.ult lx (sx + 0x000000000000000c#64) then
         .jump { st with pc := "cleanup134.sink.split", pre := some "if.then61" }
       else .jump { st with pc := "land.lhs.true65", pre := some "if.then61" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfThen61Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells
          [("%cmp63.not", .int 1 (evalICmp .ugt (sx + 0x000000000000000c#64) lx)),
           ("%add62", .int 64 (sx + 0x000000000000000c#64))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.binop "%add62" (BinOp.add) 64 (Operand.reg "%sub")
        (Operand.imm (Const.int 64 0x000000000000000c#64)),
       Instr.icmp "%cmp63.not" (IPred.ugt) 64 (Operand.reg "%add62")
        (Operand.reg "%len")] (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "if.then61" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_then61 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells
        [("%cmp63.not", .int 1 (evalICmp .ugt (sx + 0x000000000000000c#64) lx)),
         ("%add62", .int 64 (sx + 0x000000000000000c#64))] env) s)
      (.reg "%cmp63.not") =
      some (.int 1 (evalICmp .ugt (sx + 0x000000000000000c#64) lx)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_ugt_at _ "%cmp63.not" "cleanup134.sink.split"
    "land.lhs.true65" "if.then61" (sx + 0x000000000000000c#64) lx hlook hpc]

private theorem n8u_landLhsTrue65_step (env : Env) (s : State)
    (p : Nat) (idx : BitVec 64) (b : UInt8)
    (hpc : s.pc = "land.lhs.true65")
    (hp : lookupName env "%p" = some (.ptr p))
    (hoff : lookupName env "%add48" = some (.int 64 idx))
    (hpos : (idx.signExtend 64).toNat < 2 ^ 63)
    (hread : readBytes s.mem (p + (idx.signExtend 64).toNat) 1 = some [b]) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%cmp69", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x5c#8)),
         ("%23", .int 8 (BitVec.ofNat 8 b.toNat)),
         ("%arrayidx67", .ptr (p + (idx.signExtend 64).toNat))] env
       let st : State := n8uStateAt e s
       if BitVec.ofNat 8 b.toNat = 0x5c#8 then
         .jump { st with pc := "land.lhs.true71", pre := some "land.lhs.true65" }
       else .jump { st with pc := "cleanup134.sink.split", pre := some "land.lhs.true65" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyLandLhsTrue65Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells
          [("%cmp69", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x5c#8)),
           ("%23", .int 8 (BitVec.ofNat 8 b.toNat)),
           ("%arrayidx67", .ptr (p + (idx.signExtend 64).toNat))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.gep "%arrayidx67" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%add48"),
       Instr.load "%23" (Ty.int 8) (Operand.reg "%arrayidx67"),
       Instr.icmp "%cmp69" (IPred.eq) 8 (Operand.reg "%23")
        (Operand.imm (Const.int 8 0x5c#8))] (n8uStateAt env s) = _
    rw [n8u_dc_gep8_reg flatValidateCalls env s "%arrayidx67" "%p" "%add48"
      hp hoff hpos
      [Instr.load "%23" (Ty.int 8) (Operand.reg "%arrayidx67"),
       Instr.icmp "%cmp69" (IPred.eq) 8 (Operand.reg "%23")
        (Operand.imm (Const.int 8 0x5c#8))]]
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "land.lhs.true65" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_land_lhs_true65 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells
        [("%cmp69", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x5c#8)),
         ("%23", .int 8 (BitVec.ofNat 8 b.toNat)),
         ("%arrayidx67", .ptr (p + (idx.signExtend 64).toNat))] env) s)
      (.reg "%cmp69") =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x5c#8)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_eq_at _ "%cmp69" "land.lhs.true71" "cleanup134.sink.split"
    "land.lhs.true65" (BitVec.ofNat 8 b.toNat) 0x5c#8 hlook hpc]

private theorem n8u_landLhsTrue71_step (env : Env) (s : State)
    (q : Nat) (b : UInt8)
    (hpc : s.pc = "land.lhs.true71")
    (ha3 : lookupName env "%arrayidx3" = some (.ptr q))
    (hread : readBytes s.mem (q + (7#64).toNat) 1 = some [b]) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%cmp75", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x75#8)),
         ("%24", .int 8 (BitVec.ofNat 8 b.toNat)),
         ("%arrayidx73", .ptr (q + (7#64).toNat))] env
       let st : State := n8uStateAt e s
       if BitVec.ofNat 8 b.toNat = 0x75#8 then
         .jump { st with pc := "if.then77", pre := some "land.lhs.true71" }
       else .jump { st with pc := "cleanup134.sink.split", pre := some "land.lhs.true71" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyLandLhsTrue71Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells
          [("%cmp75", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x75#8)),
           ("%24", .int 8 (BitVec.ofNat 8 b.toNat)),
           ("%arrayidx73", .ptr (q + (7#64).toNat))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.gep "%arrayidx73" (Ty.int 8) (Operand.reg "%arrayidx3")
        (Operand.imm (Const.int 64 0x0000000000000007#64)),
       Instr.load "%24" (Ty.int 8) (Operand.reg "%arrayidx73"),
       Instr.icmp "%cmp75" (IPred.eq) 8 (Operand.reg "%24")
        (Operand.imm (Const.int 8 0x75#8))] (n8uStateAt env s) = _
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "land.lhs.true71" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_land_lhs_true71 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells
        [("%cmp75", .int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x75#8)),
         ("%24", .int 8 (BitVec.ofNat 8 b.toNat)),
         ("%arrayidx73", .ptr (q + (7#64).toNat))] env) s)
      (.reg "%cmp75") =
      some (.int 1 (evalICmp .eq (BitVec.ofNat 8 b.toNat) 0x75#8)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_eq_at _ "%cmp75" "if.then77" "cleanup134.sink.split"
    "land.lhs.true71" (BitVec.ofNat 8 b.toNat) 0x75#8 hlook hpc]

private theorem n8u_ifThen77_step (env : Env) (s : State)
    (q lo : Nat) (ds bs25 : List UInt8)
    (hpc : s.pc = "if.then77")
    (ha3 : lookupName env "%arrayidx3" = some (.ptr q))
    (hlo : lookupName env "%lo" = some (.ptr lo))
    (hread4 : readBytes s.mem (q + (8#64).toNat) 4 = some ds)
    (hread25 : readBytes
      (match hex4 ds 0 with
       | some v => writeBytes s.mem lo (wordBytes 4 v)
       | none => s.mem) lo 4 = some bs25) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let call32 : BitVec 32 :=
         BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0)
       let v25 : BitVec 32 := BitVec.ofNat 32 (bytesToNat bs25)
       let v26 : BitVec 32 := v25 &&& 0xfffffc00#32
       let e : Env := n8uCells
        [("%or.cond146.not",
           if evalICmp .eq call32 0x00000000#32 = 1 then .int 1 (0x1#1)
           else .int 1 (evalICmp .ne v26 0x0000dc00#32)),
         ("%27", .int 1 (evalICmp .ne v26 0x0000dc00#32)),
         ("%26", .int 32 v26),
         ("%25", .int 32 v25),
         ("%tobool81", .int 1 (evalICmp .eq call32 0x00000000#32)),
         ("%call80", .int 32 call32),
         ("%add.ptr79", .ptr (q + (8#64).toNat))] env
       let st : State := n8uStateAt e
         { s with mem := match hex4 ds 0 with
                          | some v => writeBytes s.mem lo (wordBytes 4 v)
                          | none => s.mem }
       if evalICmp .eq call32 0x00000000#32 = 1 then
         .jump { st with pc := "if.end95.thread232", pre := some "if.then77" }
       else if evalICmp .ne v26 0x0000dc00#32 = 1 then
         .jump { st with pc := "if.end95.thread232", pre := some "if.then77" }
       else .jump { st with pc := "if.end95", pre := some "if.then77" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfThen77Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells
          [("%or.cond146.not",
             if evalICmp .eq (BitVec.ofNat 32
                 (if (hex4 ds 0).isSome then 1 else 0)) 0x00000000#32 = 1 then
                 .int 1 (0x1#1)
               else .int 1 (evalICmp .ne
                 (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32)
                 0x0000dc00#32)),
           ("%27", .int 1 (evalICmp .ne
             (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32) 0x0000dc00#32)),
           ("%26", .int 32 (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32)),
           ("%25", .int 32 (BitVec.ofNat 32 (bytesToNat bs25))),
           ("%tobool81", .int 1 (evalICmp .eq (BitVec.ofNat 32
             (if (hex4 ds 0).isSome then 1 else 0)) 0x00000000#32)),
           ("%call80", .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0))),
           ("%add.ptr79", .ptr (q + (8#64).toNat))] env)
        { s with mem := match hex4 ds 0 with
                         | some v => writeBytes s.mem lo (wordBytes 4 v)
                         | none => s.mem }) := by
    show denoteCode flatValidateCalls
      [Instr.callVoid "llvm.lifetime.start.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))],
       Instr.gep "%add.ptr79" (Ty.int 8) (Operand.reg "%arrayidx3")
        (Operand.imm (Const.int 64 0x0000000000000008#64)),
       Instr.call "%call80" (Ty.int 32) "flat_hex4"
        [(Ty.ptr, (Operand.reg "%add.ptr79")), (Ty.ptr, (Operand.reg "%lo"))],
       Instr.icmp "%tobool81" (IPred.eq) 32 (Operand.reg "%call80")
        (Operand.imm (Const.int 32 0x00000000#32)),
       Instr.load "%25" (Ty.int 32) (Operand.reg "%lo"),
       Instr.binop "%26" (BinOp.and) 32 (Operand.reg "%25")
        (Operand.imm (Const.int 32 0xfffffc00#32)),
       Instr.icmp "%27" (IPred.ne) 32 (Operand.reg "%26")
        (Operand.imm (Const.int 32 0x0000dc00#32)),
       Instr.select "%or.cond146.not" (Ty.int 1) (Operand.reg "%tobool81")
        (Operand.imm (Const.int 1 0x1#1)) (Operand.reg "%27")]
      (n8uStateAt env s) = _
    rw [n8u_dc_callVoid_lifetime env s "llvm.lifetime.start.p0"
      [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
       (Ty.ptr, (Operand.reg "%lo"))]
      (n8u_evalOperands_lifetime env s lo hlo) (Or.inl rfl)
      [Instr.gep "%add.ptr79" (Ty.int 8) (Operand.reg "%arrayidx3")
        (Operand.imm (Const.int 64 0x0000000000000008#64)),
       Instr.call "%call80" (Ty.int 32) "flat_hex4"
        [(Ty.ptr, (Operand.reg "%add.ptr79")), (Ty.ptr, (Operand.reg "%lo"))],
       Instr.icmp "%tobool81" (IPred.eq) 32 (Operand.reg "%call80")
        (Operand.imm (Const.int 32 0x00000000#32)),
       Instr.load "%25" (Ty.int 32) (Operand.reg "%lo"),
       Instr.binop "%26" (BinOp.and) 32 (Operand.reg "%25")
        (Operand.imm (Const.int 32 0xfffffc00#32)),
       Instr.icmp "%27" (IPred.ne) 32 (Operand.reg "%26")
        (Operand.imm (Const.int 32 0x0000dc00#32)),
       Instr.select "%or.cond146.not" (Ty.int 1) (Operand.reg "%tobool81")
        (Operand.imm (Const.int 1 0x1#1)) (Operand.reg "%27")]]
    rw [n8u_dc_gep8_imm flatValidateCalls env s "%add.ptr79" "%arrayidx3"
      ha3 (by decide : (0x0000000000000008#64).toNat < 2 ^ 63)
      [Instr.call "%call80" (Ty.int 32) "flat_hex4"
        [(Ty.ptr, (Operand.reg "%add.ptr79")), (Ty.ptr, (Operand.reg "%lo"))],
       Instr.icmp "%tobool81" (IPred.eq) 32 (Operand.reg "%call80")
        (Operand.imm (Const.int 32 0x00000000#32)),
       Instr.load "%25" (Ty.int 32) (Operand.reg "%lo"),
       Instr.binop "%26" (BinOp.and) 32 (Operand.reg "%25")
        (Operand.imm (Const.int 32 0xfffffc00#32)),
       Instr.icmp "%27" (IPred.ne) 32 (Operand.reg "%26")
        (Operand.imm (Const.int 32 0x0000dc00#32)),
       Instr.select "%or.cond146.not" (Ty.int 1) (Operand.reg "%tobool81")
        (Operand.imm (Const.int 1 0x1#1)) (Operand.reg "%27")]]
    rw [n8u_dc_call_hex4
      (("%add.ptr79", .ptr (q + (8#64).toNat)) :: env) s "%call80"
      (by rw [lookupName_cons_self]) (by n8u_lk) hread4
      [Instr.icmp "%tobool81" (IPred.eq) 32 (Operand.reg "%call80")
        (Operand.imm (Const.int 32 0x00000000#32)),
       Instr.load "%25" (Ty.int 32) (Operand.reg "%lo"),
       Instr.binop "%26" (BinOp.and) 32 (Operand.reg "%25")
        (Operand.imm (Const.int 32 0xfffffc00#32)),
       Instr.icmp "%27" (IPred.ne) 32 (Operand.reg "%26")
        (Operand.imm (Const.int 32 0x0000dc00#32)),
       Instr.select "%or.cond146.not" (Ty.int 1) (Operand.reg "%tobool81")
        (Operand.imm (Const.int 1 0x1#1)) (Operand.reg "%27")]]
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "if.then77" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_then77 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells
        [("%or.cond146.not",
           if evalICmp .eq (BitVec.ofNat 32
               (if (hex4 ds 0).isSome then 1 else 0)) 0x00000000#32 = 1 then
               .int 1 (0x1#1)
             else .int 1 (evalICmp .ne
               (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32)
               0x0000dc00#32)),
         ("%27", .int 1 (evalICmp .ne
           (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32) 0x0000dc00#32)),
         ("%26", .int 32 (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32)),
         ("%25", .int 32 (BitVec.ofNat 32 (bytesToNat bs25))),
         ("%tobool81", .int 1 (evalICmp .eq (BitVec.ofNat 32
           (if (hex4 ds 0).isSome then 1 else 0)) 0x00000000#32)),
         ("%call80", .int 32 (BitVec.ofNat 32 (if (hex4 ds 0).isSome then 1 else 0))),
         ("%add.ptr79", .ptr (q + (8#64).toNat))] env)
      { s with mem := match hex4 ds 0 with
                       | some v => writeBytes s.mem lo (wordBytes 4 v)
                       | none => s.mem })
      (.reg "%or.cond146.not") =
      some (if evalICmp .eq (BitVec.ofNat 32
          (if (hex4 ds 0).isSome then 1 else 0)) 0x00000000#32 = 1 then
          .int 1 (0x1#1)
        else .int 1 (evalICmp .ne
          (BitVec.ofNat 32 (bytesToNat bs25) &&& 0xfffffc00#32) 0x0000dc00#32)) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
      (by
        by_cases h : evalICmp .eq (BitVec.ofNat 32
            (if (hex4 ds 0).isSome then 1 else 0)) 0x00000000#32 = 1
        · intro hh
          rw [if_pos h] at hh
          cases hh
        · intro hh
          rw [if_neg h] at hh
          cases hh)
  rw [n8u_execTerm_condbr_select_at _ "%or.cond146.not" "if.end95.thread232" "if.end95"
    "if.then77" _ _ hlook hpc]

private theorem n8u_ifEnd95Thread232_step (env : Env) (s : State) (lo : Nat)
    (hpc : s.pc = "if.end95.thread232")
    (hlo : lookupName env "%lo" = some (.ptr lo)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      .jump { n8uStateAt env s with
                pc := "cleanup134.sink.split", pre := some "if.end95.thread232" } := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd95Thread232Instrs
      (n8uStateAt env s) = some (n8uStateAt env s) := by
    show denoteCode flatValidateCalls
      [Instr.callVoid "llvm.lifetime.end.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))]] (n8uStateAt env s) = _
    rw [n8u_dc_callVoid_lifetime env s "llvm.lifetime.end.p0"
      [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
       (Ty.ptr, (Operand.reg "%lo"))]
      (n8u_evalOperands_lifetime env s lo hlo) (Or.inr rfl) []]
    rfl
  rw [n8u_step_block env s "if.end95.thread232" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_end95_thread232 hcode]
  simp only [execTerm]
  rw [n8uStateAt_pc, hpc]

private theorem n8u_ifEnd95_step (env : Env) (s : State)
    (orr : BitVec 32) (v25 : BitVec 32) (kk : BitVec 64) (lo : Nat)
    (hpc : s.pc = "if.end95")
    (hor3 : lookupName env "%or.3.i" = some (.int 32 orr))
    (h25 : lookupName env "%25" = some (.int 32 v25))
    (hk : lookupName env "%k.0267" = some (.int 64 kk))
    (hlo : lookupName env "%lo" = some (.ptr lo)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%add93", .int 64 (kk + 0x0000000000000002#64)),
         ("%add92", .int 32
           ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32 + v25)),
         ("%sub91", .int 32 ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32)),
         ("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat))] env
       let st : State := n8uStateAt e s
       .jump { st with pc := "if.end106", pre := some "if.end95" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd95Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells
          [("%add93", .int 64 (kk + 0x0000000000000002#64)),
           ("%add92", .int 32
             ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32 + v25)),
           ("%sub91", .int 32 ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32)),
           ("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat))] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.binop "%sub89" (BinOp.shl) 32 (Operand.reg "%or.3.i")
        (Operand.imm (Const.int 32 0x0000000a#32)),
       Instr.binop "%sub91" (BinOp.add) 32 (Operand.reg "%sub89")
        (Operand.imm (Const.int 32 0xfca02400#32)),
       Instr.binop "%add92" (BinOp.add) 32 (Operand.reg "%sub91")
        (Operand.reg "%25"),
       Instr.binop "%add93" (BinOp.add) 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000002#64)),
       Instr.callVoid "llvm.lifetime.end.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))]] (n8uStateAt env s) = _
    rw [n8u_dc_shl_imm flatValidateCalls env s "%sub89" "%or.3.i" 32 hor3
      [Instr.binop "%sub91" (BinOp.add) 32 (Operand.reg "%sub89")
        (Operand.imm (Const.int 32 0xfca02400#32)),
       Instr.binop "%add92" (BinOp.add) 32 (Operand.reg "%sub91")
        (Operand.reg "%25"),
       Instr.binop "%add93" (BinOp.add) 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000002#64)),
       Instr.callVoid "llvm.lifetime.end.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))]]]
    rw [n8u_dc_add_imm flatValidateCalls
      (("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat)) :: env) s
      "%sub91" "%sub89" 32 (by rw [lookupName_cons_self])
      [Instr.binop "%add92" (BinOp.add) 32 (Operand.reg "%sub91")
        (Operand.reg "%25"),
       Instr.binop "%add93" (BinOp.add) 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000002#64)),
       Instr.callVoid "llvm.lifetime.end.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))]]]
    rw [n8u_dc_add_reg flatValidateCalls
      (("%sub91", .int 32 ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32)) ::
       ("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat)) :: env) s
      "%add92" "%sub91" "%25" 32
      (by rw [lookupName_cons_self]) (by n8u_lk)
      [Instr.binop "%add93" (BinOp.add) 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000002#64)),
       Instr.callVoid "llvm.lifetime.end.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))]]]
    rw [n8u_dc_add_imm flatValidateCalls
      (("%add92", .int 32
         ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32 + v25)) ::
       ("%sub91", .int 32 ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32)) ::
       ("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat)) :: env) s
      "%add93" "%k.0267" 64 (by n8u_lk)
      [Instr.callVoid "llvm.lifetime.end.p0"
        [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
         (Ty.ptr, (Operand.reg "%lo"))]]]
    rw [n8u_dc_callVoid_lifetime
      (("%add93", .int 64 (kk + 0x0000000000000002#64)) ::
       ("%add92", .int 32
         ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32 + v25)) ::
       ("%sub91", .int 32 ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32)) ::
       ("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat)) :: env) s
      "llvm.lifetime.end.p0"
      [((Ty.int 64), (Operand.imm (Const.int 64 0x0000000000000004#64))),
       (Ty.ptr, (Operand.reg "%lo"))]
      (n8u_evalOperands_lifetime
        (("%add93", .int 64 (kk + 0x0000000000000002#64)) ::
         ("%add92", .int 32
           ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32 + v25)) ::
         ("%sub91", .int 32 ((orr <<< (0x0000000a#32).toNat) + 0xfca02400#32)) ::
         ("%sub89", .int 32 (orr <<< (0x0000000a#32).toNat)) :: env)
        s lo (by n8u_lk)) (Or.inr rfl) []]
    rfl
  rw [n8u_step_block env s "if.end95" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_end95 hcode]
  simp only [execTerm]
  rw [n8uStateAt_pc, hpc]

private theorem n8u_ifEnd106_step (env : Env) (s : State) (P : String)
    (cpx : BitVec 32) (kx : BitVec 64) (opp opk : Operand)
    (hpc : s.pc = "if.end106")
    (hpre : s.pre = some P)
    (hincp : phiIncoming P
      [("if.end95", (Operand.reg "%add92")),
       ("LeafBlock29", (Operand.reg "%or.3.i")),
       ("LeafBlock31", (Operand.reg "%or.3.i"))] = some opp)
    (hopp : evalOperand (n8uStateAt env s) opp = some (.int 32 cpx))
    (hinc : phiIncoming P
      [("if.end95", (Operand.reg "%add93")),
       ("LeafBlock29", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc"))] = some opk)
    (hopk : evalOperand (n8uStateAt env s) opk = some (.int 64 kx)) :
    step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (let e : Env := n8uCells
        [("%or.cond", .int 1
           ((evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32) |||
            (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32))),
         ("%switch", .int 1
           (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32)),
         ("%and", .int 32 (cpx &&& 0x0000fffe#32)),
         ("%or.cond148", .int 1 (evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32)),
         ("%28", .int 32 (cpx + 0xffff0230#32)),
         ("%k.3", .int 64 kx),
         ("%cp.3", .int 32 cpx)] env
       let st : State := n8uStateAt e s
       if ((evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32) |||
           (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32)) = 1 then
         .jump { st with pc := "cleanup134.sink.split", pre := some "if.end106" }
       else .jump { st with pc := "cleanup131", pre := some "if.end106" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEnd106Instrs
      (n8uStateAt env s) =
      some (n8uStateAt
        (n8uCells
          [("%or.cond", .int 1
             ((evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32) |||
              (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32))),
           ("%switch", .int 1
             (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32)),
           ("%and", .int 32 (cpx &&& 0x0000fffe#32)),
           ("%or.cond148", .int 1 (evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32)),
           ("%28", .int 32 (cpx + 0xffff0230#32)),
           ("%k.3", .int 64 kx),
           ("%cp.3", .int 32 cpx)] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.phi "%cp.3" (Ty.int 32)
        [("if.end95", (Operand.reg "%add92")),
         ("LeafBlock29", (Operand.reg "%or.3.i")),
         ("LeafBlock31", (Operand.reg "%or.3.i"))],
       Instr.phi "%k.3" (Ty.int 64)
        [("if.end95", (Operand.reg "%add93")),
         ("LeafBlock29", (Operand.reg "%inc")),
         ("LeafBlock31", (Operand.reg "%inc"))],
       Instr.binop "%28" (BinOp.add) 32 (Operand.reg "%cp.3")
        (Operand.imm (Const.int 32 0xffff0230#32)),
       Instr.icmp "%or.cond148" (IPred.ult) 32 (Operand.reg "%28")
        (Operand.imm (Const.int 32 0x00000020#32)),
       Instr.binop "%and" (BinOp.and) 32 (Operand.reg "%cp.3")
        (Operand.imm (Const.int 32 0x0000fffe#32)),
       Instr.icmp "%switch" (IPred.eq) 32 (Operand.reg "%and")
        (Operand.imm (Const.int 32 0x0000fffe#32)),
       Instr.binop "%or.cond" (BinOp.or) 1 (Operand.reg "%or.cond148")
        (Operand.reg "%switch")] (n8uStateAt env s) = _
    rw [n8u_dc_phi2 flatValidateCalls env s "%cp.3" (Ty.int 32)
      [("if.end95", (Operand.reg "%add92")),
       ("LeafBlock29", (Operand.reg "%or.3.i")),
       ("LeafBlock31", (Operand.reg "%or.3.i"))]
      "%k.3" (Ty.int 64)
      [("if.end95", (Operand.reg "%add93")),
       ("LeafBlock29", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc"))]
      hpre hincp hopp hinc hopk
      [Instr.binop "%28" (BinOp.add) 32 (Operand.reg "%cp.3")
        (Operand.imm (Const.int 32 0xffff0230#32)),
       Instr.icmp "%or.cond148" (IPred.ult) 32 (Operand.reg "%28")
        (Operand.imm (Const.int 32 0x00000020#32)),
       Instr.binop "%and" (BinOp.and) 32 (Operand.reg "%cp.3")
        (Operand.imm (Const.int 32 0x0000fffe#32)),
       Instr.icmp "%switch" (IPred.eq) 32 (Operand.reg "%and")
        (Operand.imm (Const.int 32 0x0000fffe#32)),
       Instr.binop "%or.cond" (BinOp.or) 1 (Operand.reg "%or.cond148")
        (Operand.reg "%switch")] (by decide)]
    n8u_block
    all_goals first | assumption | decide
  rw [n8u_step_block env s "if.end106" _ _ _ hpc
    JsonTapeValidateIR.flatValidateBody_findBlock_if_end106 hcode]
  have hlook : evalOperand (n8uStateAt
      (n8uCells
        [("%or.cond", .int 1
           ((evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32) |||
            (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32))),
         ("%switch", .int 1
           (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32)),
         ("%and", .int 32 (cpx &&& 0x0000fffe#32)),
         ("%or.cond148", .int 1 (evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32)),
         ("%28", .int 32 (cpx + 0xffff0230#32)),
         ("%k.3", .int 64 kx),
         ("%cp.3", .int 32 cpx)] env) s)
      (.reg "%or.cond") =
      some (.int 1
        ((evalICmp .ult (cpx + 0xffff0230#32) 0x00000020#32) |||
         (evalICmp .eq (cpx &&& 0x0000fffe#32) 0x0000fffe#32))) :=
    n8u_evalOperand_reg_of _ _ _ _ (by n8u_lk)
  rw [n8u_execTerm_condbr_bit_at _ "%or.cond" "cleanup134.sink.split" "cleanup131"
    "if.end106" _ hlook hpc]

/-! ### Writing a region twice, and a four-byte read at an offset -/

private theorem n8_writeByte_writeByte_same (m : Mem) (a : Nat) (b₁ b : UInt8) :
    writeByte (writeByte m a b₁) a b = writeByte m a b := by
  induction m with
  | nil => simp [writeByte]
  | cons cell rest ih =>
      obtain ⟨a', b'⟩ := cell
      by_cases h : a' = a
      · subst h; simp [writeByte]
      · simp only [writeByte, ite_eq_right h]
        rw [ih]

private theorem n8_writeByte_swap_of_readByte (m : Mem) (a : Nat) (b : UInt8) :
    ∀ (a' : Nat) (b' : UInt8), a ≠ a' → readByte m a ≠ none →
      writeByte (writeByte m a b) a' b' = writeByte (writeByte m a' b') a b := by
  induction m with
  | nil => intro a' b' _ hp; exact absurd rfl hp
  | cons cell rest ih =>
      obtain ⟨x, c⟩ := cell
      intro a' b' hne hp
      by_cases h1 : x = a
      · have hxa' : x ≠ a' := by rw [h1]; exact hne
        simp only [writeByte, ite_eq_left h1, ite_eq_right hxa']
      · by_cases h2 : x = a'
        · simp only [writeByte, ite_eq_right h1, ite_eq_left h2]
        · have hp' : readByte rest a ≠ none := by
            intro hc
            apply hp
            simp only [readByte, ite_eq_right h1, hc]
          simp only [writeByte, ite_eq_right h1, ite_eq_right h2]
          rw [ih a' b' hne hp']

private theorem n8_writeByte_writeBytes_above (m : Mem) (a : Nat) (b : UInt8) :
    ∀ (a' : Nat) (bs : List UInt8), a < a' → readByte m a ≠ none →
      writeByte (writeBytes m a' bs) a b = writeBytes (writeByte m a b) a' bs
  | _, [], _, _ => rfl
  | a', b' :: bs, hlt, hp => by
      show writeByte (writeBytes (writeByte m a' b') (a' + 1) bs) a b
        = writeBytes (writeByte (writeByte m a b) a' b') (a' + 1) bs
      have hpres : readByte (writeByte m a' b') a ≠ none := by
        rw [readByte_writeByte_other m b' (by omega)]; exact hp
      rw [n8_writeByte_writeBytes_above (writeByte m a' b') a b (a' + 1) bs (by omega)
        hpres]
      rw [n8_writeByte_swap_of_readByte m a b a' b' (by omega) hp]

private theorem n8_writeByte_writeBytes_head (m : Mem) (a : Nat) :
    ∀ (b₁ : UInt8) (bs : List UInt8) (b : UInt8),
      writeByte (writeBytes m a (b₁ :: bs)) a b
        = writeBytes (writeByte m a b) (a + 1) bs
  | b₁, bs, b => by
      show writeByte (writeBytes (writeByte m a b₁) (a + 1) bs) a b = _
      rw [n8_writeByte_writeBytes_above (writeByte m a b₁) a b (a + 1) bs (by omega)
        (by rw [readByte_writeByte_same]; exact Option.some_ne_none b₁)]
      rw [n8_writeByte_writeByte_same]

private theorem n8_writeBytes_writeBytes_le (m : Mem) (a : Nat) :
    ∀ (bs₁ bs₂ : List UInt8), bs₁.length ≤ bs₂.length →
      writeBytes (writeBytes m a bs₁) a bs₂ = writeBytes m a bs₂
  | [], _, _ => rfl
  | _ :: _, [], h => by
      simp only [List.length_cons, List.length_nil] at h; omega
  | b₁ :: bs₁, b :: bs, h => by
      show writeBytes (writeByte (writeBytes m a (b₁ :: bs₁)) a b) (a + 1) bs
        = writeBytes (writeByte m a b) (a + 1) bs
      rw [n8_writeByte_writeBytes_head m a b₁ bs₁ b]
      exact n8_writeBytes_writeBytes_le (writeByte m a b) (a + 1) bs₁ bs
        (by simp only [List.length_cons] at h; omega)

private theorem n8_writeBytes_writeBytes_same_length (m : Mem) (a : Nat)
    (bs cs : List UInt8) (h : bs.length = cs.length) :
    writeBytes (writeBytes m a bs) a cs = writeBytes m a cs :=
  n8_writeBytes_writeBytes_le m a bs cs (by omega)

private theorem n8_readBytes_four_at {mem : Mem} {p i : Nat} {bs ds : List UInt8}
    (h : readBytes mem p bs.length = some bs)
    (hi : i + 4 ≤ bs.length)
    (hds : (bs.drop i).take 4 = ds) :
    readBytes mem (p + i) 4 = some ds := by
  have hi' : i ≤ bs.length := by omega
  have h1 : readBytes mem p (i + (bs.length - i)) = some bs := by
    rw [Nat.add_sub_of_le hi']; exact h
  obtain ⟨-, h2⟩ := readBytes_split mem p i (bs.length - i) h1
  have h4 : 4 ≤ bs.length - i := by omega
  have h3 : readBytes mem (p + i) (4 + ((bs.length - i) - 4)) = some (bs.drop i) := by
    rw [Nat.add_sub_of_le h4]; exact h2
  obtain ⟨h5, -⟩ := readBytes_split mem (p + i) 4 ((bs.length - i) - 4) h3
  rw [h5, hds]

/-! ### The `flat_hex4` callee's run

The pinned callee is a straight-line tree of 14 blocks.  This section computes its
`denoteCode` block by block (`hex_block`), turns each block into a `step`
(`hex_step_of`), and composes the run.  Only the 32-bit `flat_hex4` contract's
own arithmetic is added: the digit tests as `hexDigit`, the two's-complement
contribution, and the shift/or packing. -/

/-! #### Run-fuel peeling -/

private theorem hex_runFuel_jump_succ {calls : Calls} {f : Function} {s e : State}
    (hstep : step calls f s = .jump e) (k : Nat) :
    runFuel calls (k + 1) f s = runFuel calls k f e := by
  simp [runFuel, hstep]

private theorem hex_runFuel_ret_one {calls : Calls} {f : Function} {s : State} {v : Value} {s' : State}
    (hstep : step calls f s = .ret (some v) s') :
    runFuel calls 1 f s = some (.ret (some v) s'.mem) := by
  simp [runFuel, hstep]

/-! #### One block's step -/

private theorem hex_step_of (s : State) (name : String) (b : Block) (s' : State)
    (hpc : s.pc = name)
    (hfind : flatHex4Body.findBlock name = some b)
    (hbody : denoteCode flatValidateCalls b.instrs s = some s') :
    step flatValidateCalls flatHex4Body s = execTerm s' b.term := by
  simp [step, hpc, hfind, hbody]

private theorem hex_execTerm_condbr (s : State) (c : Operand) (t f : String) (bit : BitVec 1)
    (hlook : evalOperand s c = some (.int 1 bit)) :
    execTerm s (.condbr c t f) =
      (if bit = 1 then .jump { s with pc := t, pre := some s.pc }
       else if bit = 0 then .jump { s with pc := f, pre := some s.pc } else .ub) := by
  simp only [execTerm, hlook]

private theorem hex_execTerm_condbr_ult (s : State) (a : String) (x k : BitVec 8) (t f : String)
    (hlook : evalOperand s (.reg a) = some (.int 1 (evalICmp .ult x k))) :
    execTerm s (.condbr (.reg a) t f) =
      (if BitVec.ult x k then .jump { s with pc := t, pre := some s.pc }
       else .jump { s with pc := f, pre := some s.pc }) := by
  rw [hex_execTerm_condbr s (.reg a) t f (evalICmp .ult x k) hlook]
  cases h : BitVec.ult x k <;> simp [evalICmp, h]

private theorem hex_execTerm_br (s : State) (t : String) :
    execTerm s (.br t) = .jump { s with pc := t, pre := some s.pc } := rfl

private theorem hex_execTerm_ret32 (s : State) (op : Operand) (v : Value)
    (hlook : evalOperand s op = some v) :
    execTerm s (.ret (Ty.int 32) (some op)) = .ret (some v) s := by
  simp [execTerm, hlook]

/-! #### The digit tests -/

private theorem hexDigit_tests (x : BitVec 8) :
    hexDigit (UInt8.ofBitVec x) =
      (if BitVec.ult (x + 0xd0#8) 0x0a#8 then some (x.toNat - 0x30)
       else if BitVec.ult (x + 0x9f#8) 0x06#8 then some (x.toNat - 0x57)
       else if BitVec.ult (x + 0xbf#8) 0x06#8 then some (x.toNat - 0x37)
       else none) := by
  decide +revert

private theorem ofBitVec_ofNat (d : UInt8) :
    UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := by
  apply UInt8.ext
  simp only [UInt8.toNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using d.toBitVec.isLt)

/-! #### The contribution and the packing -/

private theorem hex_ofNat32_toNat (v : Nat) (h : v < 2 ^ 32) :
    (BitVec.ofNat 32 v).toNat = v := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem hex_bif_true {α : Type} (b : Bool) (x y : α) (h : b = true) :
    (if b then x else y) = x := by rw [h]; rfl

private theorem hex_bif_false {α : Type} (b : Bool) (x y : α) (h : b = false) :
    (if b then x else y) = y := by rw [h]; rfl

private theorem hex_contrib_b1 (x : BitVec 8) (h : BitVec.ult (x + 0xd0#8) 0x0a#8 = true) :
    (0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 x.toNat =
      BitVec.ofNat 32 (x.toNat - 0x30) := by
  decide +revert

private theorem hex_contrib_b2 (x : BitVec 8) (h : BitVec.ult (x + 0x9f#8) 0x06#8 = true) :
    (0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 x.toNat =
      BitVec.ofNat 32 (x.toNat - 0x57) := by
  decide +revert

private theorem hex_contrib_b3 (x : BitVec 8) (h : BitVec.ult (x + 0xbf#8) 0x06#8 = true) :
    (0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 x.toNat =
      BitVec.ofNat 32 (x.toNat - 0x37) := by
  decide +revert

private theorem pack_hex4 (a0 a1 a2 a3 : BitVec 32)
    (h0 : a0.toNat < 16) (h1 : a1.toNat < 16)
    (h2 : a2.toNat < 16) (h3 : a3.toNat < 16) :
    (a3 ||| ((a2 ||| ((a0 <<< 8) ||| (a1 <<< 4))) <<< 4)).toNat =
      4096 * a0.toNat + 256 * a1.toNat + 16 * a2.toNat + a3.toNat := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hmul8 : ∀ a : Nat, a <<< 8 = a * 256 := by
    intro a; rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from by decide]
  have hmul4 : ∀ a : Nat, a <<< 4 = a * 16 := by
    intro a; rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from by decide]
  have hA0 : (a0.toNat <<< 8) % 2 ^ 32 = a0.toNat <<< 8 :=
    Nat.mod_eq_of_lt (by rw [hmul8]; omega)
  have hA1 : (a1.toNat <<< 4) % 2 ^ 32 = a1.toNat <<< 4 :=
    Nat.mod_eq_of_lt (by rw [hmul4]; omega)
  rw [hA0, hA1]
  have hB : a1.toNat <<< 4 < 2 ^ 8 := by rw [hmul4]; omega
  have hC : a2.toNat < 2 ^ 4 := by omega
  have hD : a3.toNat < 2 ^ 4 := by omega
  have hAB : a0.toNat <<< 8 ||| a1.toNat <<< 4 =
      a0.toNat <<< 8 + a1.toNat <<< 4 :=
    (Nat.shiftLeft_add_eq_or_of_lt hB a0.toNat).symm
  have hP : a0.toNat <<< 8 + a1.toNat <<< 4 =
      (a0.toNat <<< 4 + a1.toNat) <<< 4 := by
    rw [hmul8, hmul4, hmul4]; omega
  have hABC : a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4) =
      (a0.toNat <<< 8 + a1.toNat <<< 4) + a2.toNat := by
    rw [hP, Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt hC (a0.toNat <<< 4 + a1.toNat)).symm
  have hS : ((a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4) % 2 ^ 32 =
      (a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4 := by
    apply Nat.mod_eq_of_lt
    rw [hP]
    have hlor : a2.toNat ||| ((a0.toNat <<< 4 + a1.toNat) <<< 4) =
        ((a0.toNat <<< 4 + a1.toNat) <<< 4) + a2.toNat := by
      rw [Nat.or_comm]
      exact (Nat.shiftLeft_add_eq_or_of_lt hC (a0.toNat <<< 4 + a1.toNat)).symm
    rw [hlor, hmul4, hmul4]
    omega
  have hE : a3.toNat ||| ((a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4) =
      ((a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4)) <<< 4) + a3.toNat := by
    rw [Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt hD
      (a2.toNat ||| (a0.toNat <<< 8 + a1.toNat <<< 4))).symm
  rw [hAB, hS, hE, hABC]
  rw [hmul8, hmul4]
  omega


/-! #### Local chain steps for the callee's i8/i32 shapes -/

private theorem hex_dc_add_imm_w (calls : Calls) (env : Env) (s : State) (d a : String) (w : Nat)
    {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .add w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x + c)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (r := (x + c).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]
  simp only [stateAt]

private theorem hex_dc_add_reg_w (calls : Calls) (env : Env) (s : State) (d a b : String) (w : Nat)
    {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .add w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x + y)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (r := (x + y).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_reg_of env s b (.int w y) hb)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]
  simp only [stateAt]

private theorem hex_dc_or_reg_w (calls : Calls) (env : Env) (s : State) (d a b : String) (w : Nat)
    {x y : BitVec w}
    (ha : lookupName env a = some (.int w x)) (hb : lookupName env b = some (.int w y))
    (is : List Instr) :
    denoteCode calls (.binop d .or w (.reg a) (.reg b) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x ||| y)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, stateAt, State.bind]
        using evalInstr_binop (r := (x ||| y).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_reg_of env s b (.int w y) hb)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]
  simp only [stateAt]

private theorem hex_dc_shl_imm_w (calls : Calls) (env : Env) (s : State) (d a : String) (w : Nat)
    {x c : BitVec w}
    (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.binop d .shl w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int w (x <<< c.toNat)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.shiftLeft_eq,
        stateAt, State.bind]
        using evalInstr_binop (r := (BitVec.shiftLeft x c.toNat).toNat)
          (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c)
          (hr := by simp [evalBinopNat, evalBinop, BitVec.ofNat_toNat]))]
  simp only [stateAt]

private theorem hex_dc_icmp_ult_imm_w (calls : Calls) (env : Env) (s : State) (d a : String)
    (w : Nat) {x c : BitVec w} (ha : lookupName env a = some (.int w x)) (is : List Instr) :
    denoteCode calls (.icmp d .ult w (.reg a) (.imm (.int w c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 1 (evalICmp .ult x c)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      simpa only [stateAt, State.bind]
        using evalInstr_icmp (ha := BlockEval.evalOperand_reg_of env s a (.int w x) ha)
          (hb := BlockEval.evalOperand_lit_of _ w c))]
  simp only [stateAt]

private theorem hex_loadValue_i8 (m : Mem) (a : Nat) (b : UInt8)
    (hr : readBytes m a 1 = some [b]) :
    loadValue m (.int 8) a = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  simp only [loadValue, show (8 + 7) / 8 = 1 from rfl, show (8 = 0) = False from by decide,
    ite_false, hr, bytesToNat]
  rfl

private theorem hex_dc_load8 (calls : Calls) (env : Env) (s : State) (d p : String)
    {a : Nat} {b : UInt8}
    (hp : lookupName env p = some (.ptr a))
    (hv : readBytes s.mem a 1 = some [b]) (is : List Instr) :
    denoteCode calls (.load d (.int 8) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .int 8 (BitVec.ofNat 8 b.toNat)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      rw [evalInstr_load (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp)
        (hv := by simpa only [stateAt] using hex_loadValue_i8 s.mem a b hv)])]
  simp only [stateAt, State.bind]

private theorem hex_dc_gep8_imm (calls : Calls) (env : Env) (s : State) (d base : String)
    {a : Nat} {c : BitVec 64}
    (hb : lookupName env base = some (.ptr a))
    (hpos : (c.signExtend 64).toNat < 2 ^ 63) (is : List Instr) :
    denoteCode calls (.gep d (.int 8) (.reg base) (.imm (.int 64 c)) :: is) (stateAt env s) =
      denoteCode calls is (stateAt ((d, .ptr (a + (c.signExtend 64).toNat)) :: env) s) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      rw [evalInstr_gep_i8 (hb := BlockEval.evalOperand_reg_of env s base (.ptr a) hb)
        (ho := BlockEval.evalOperand_lit_of _ 64 c) (hpos := hpos)])]
  simp only [stateAt, State.bind]

private theorem hex_dc_store32 (calls : Calls) (env : Env) (s : State) (v p : String)
    {x : BitVec 32} {a : Nat}
    (hv : lookupName env v = some (.int 32 x))
    (hp : lookupName env p = some (.ptr a)) (is : List Instr) :
    denoteCode calls (.store (.int 32) (.reg v) (.reg p) :: is) (stateAt env s) =
      denoteCode calls is
        (stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) }) := by
  rw [BlockEval.denoteCode_cons_of _ _ _ _ _
    (by
      rw [evalInstr_store (vv := .int 32 x) (a := a)
        (s' := stateAt env { s with mem := writeBytes s.mem a (natToBytes x.toNat 4) })
        (hv := BlockEval.evalOperand_reg_of env s v (.int 32 x) hv)
        (hp := BlockEval.evalOperand_reg_of env s p (.ptr a) hp)]
      rfl)]

macro "hex_step" : tactic => `(tactic|
  (first
   | rw [hex_dc_add_reg_w _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [hex_dc_add_imm_w _ _ _ _ _ _ ?_ _]
   | rw [hex_dc_or_reg_w _ _ _ _ _ _ _ ?_ ?_ _]
   | rw [hex_dc_shl_imm_w _ _ _ _ _ _ ?_ _]
   | rw [hex_dc_icmp_ult_imm_w _ _ _ _ _ _ ?_ _]
   | rw [BlockEval.denoteCode_zext _ _ _ _ _ _ _ ?_ _]
   | rw [hex_dc_load8 _ _ _ _ _ ?_ ?_ _]
   | rw [hex_dc_gep8_imm _ _ _ _ _ ?_ ?_ _]
   | rw [hex_dc_store32 _ _ _ _ _ ?_ ?_ _]
   | block_phi_run))

macro "hex_close" : tactic => `(tactic|
  (all_goals (try (simp (config := { failIfUnchanged := false })
      only [BlockEval.cells, denoteCode, State.bindAll]))
   all_goals (try rfl)
   all_goals (try
     (first
      | assumption
      | exact BlockEval.evalOperand_reg_of _ _ _ _ (by assumption)
      | block_lk
      | (simp only [phiIncoming]; rfl)
      | rfl
      | (exact BlockEval.evalOperand_lit_of _ _ _)))
   all_goals (try rfl)))

macro "hex_block" : tactic => `(tactic|
  (repeat hex_step
   hex_close))

/-! #### The block steps -/

private theorem hex_entry (env : Env) (s : State) (q : Nat) (d0 : UInt8)
    (hpc : s.pc = "entry")
    (hq : lookupName env "%q" = some (.ptr q))
    (hread : readBytes s.mem q 1 = some [d0]) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d0.toNat
       let e : Env := cells [("%or.cond", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
                             ("%1", .int 8 (x + 0xd0#8)),
                             ("%conv", .int 32 (BitVec.ofNat 32 x.toNat)),
                             ("%0", .int 8 x)] env
       let st : State := stateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc", pre := some "entry" }
       else .jump { st with pc := "if.else", pre := some "entry" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatHex4EntryInstrs (stateAt env s) =
      some (stateAt (cells [("%or.cond", .int 1 (evalICmp .ult
          (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
        ("%1", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
        ("%conv", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
        ("%0", .int 8 (BitVec.ofNat 8 d0.toNat))] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.load "%0" (Ty.int 8) (.reg "%q"),
        Instr.zext "%conv" 8 32 (.reg "%0"),
        Instr.binop "%1" (BinOp.add) 8 (.reg "%0") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond" (IPred.ult) 8 (.reg "%1") (.imm (Const.int 8 0x0a#8)) ]
      (stateAt env s) = _
    hex_block
  rw [hex_step_of (stateAt env s) "entry"
    ⟨"entry", flatHex4EntryInstrs, Term.condbr (.reg "%or.cond") "for.inc" "if.else"⟩
    _ hpc flatHex4_findBlock_entry hcode]
  have hlook : evalOperand (stateAt (cells [("%or.cond", .int 1 (evalICmp .ult
      (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
      ("%1", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
      ("%conv", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
      ("%0", .int 8 (BitVec.ofNat 8 d0.toNat))] env) s) (.reg "%or.cond") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)) :=
    BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk)
  rw [hex_execTerm_condbr_ult _ "%or.cond" (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8
    "for.inc" "if.else" hlook]
  dsimp only [BlockEval.stateAt]
  rw [hpc]

private theorem hex_test_block (env : Env) (s : State) (name dreg addreg condreg : String)
    (x c k : BitVec 8) (t f : String)
    (hpc : s.pc = name)
    (hd : lookupName env dreg = some (.int 8 x))
    (hfind : flatHex4Body.findBlock name =
      some ⟨name, [Instr.binop addreg (BinOp.add) 8 (.reg dreg) (.imm (Const.int 8 c)),
                   Instr.icmp condreg (IPred.ult) 8 (.reg addreg) (.imm (Const.int 8 k))],
            Term.condbr (.reg condreg) t f⟩) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      (let e : Env := cells [(condreg, .int 1 (evalICmp .ult (x + c) k)),
                             (addreg, .int 8 (x + c))] env
       let st : State := stateAt e s
       if BitVec.ult (x + c) k then
         .jump { st with pc := t, pre := some name }
       else .jump { st with pc := f, pre := some name }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls
      [Instr.binop addreg (BinOp.add) 8 (.reg dreg) (.imm (Const.int 8 c)),
       Instr.icmp condreg (IPred.ult) 8 (.reg addreg) (.imm (Const.int 8 k))]
      (stateAt env s) = some (stateAt (cells [(condreg, .int 1 (evalICmp .ult (x + c) k)),
        (addreg, .int 8 (x + c))] env) s) := by
    hex_block
  rw [hex_step_of (stateAt env s) name
    ⟨name, [Instr.binop addreg (BinOp.add) 8 (.reg dreg) (.imm (Const.int 8 c)),
            Instr.icmp condreg (IPred.ult) 8 (.reg addreg) (.imm (Const.int 8 k))],
     Term.condbr (.reg condreg) t f⟩ _ hpc hfind hcode]
  have hlook : evalOperand (stateAt (cells [(condreg, .int 1 (evalICmp .ult (x + c) k)),
      (addreg, .int 8 (x + c))] env) s) (.reg condreg) =
      some (.int 1 (evalICmp .ult (x + c) k)) :=
    BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk)
  rw [hex_execTerm_condbr_ult _ condreg (x + c) k t f hlook]
  dsimp only [BlockEval.stateAt]
  rw [hpc]

private theorem hex_cleanup35 (env : Env) (s : State) (P : String) (w : BitVec 32)
    (hpc : s.pc = "cleanup35") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("for.inc.3", (Operand.imm (Const.int 32 0x00000001#32))),
                            ("if.else17.3", (Operand.imm (Const.int 32 0x00000000#32))),
                            ("if.else17.2", (Operand.imm (Const.int 32 0x00000000#32))),
                            ("if.else17.1", (Operand.imm (Const.int 32 0x00000000#32))),
                            ("if.else17", (Operand.imm (Const.int 32 0x00000000#32)))]
      = some (.imm (.int 32 w))) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      .ret (some (.int 32 w)) (stateAt (cells [("%retval.3", .int 32 w)] env) s) := by
  have hcode : denoteCode flatValidateCalls flatHex4Cleanup35Instrs (stateAt env s) =
      some (stateAt (cells [("%retval.3", .int 32 w)] env) s) := by
    show denoteCode flatValidateCalls
      [Instr.phi "%retval.3" (Ty.int 32)
        [("for.inc.3", (Operand.imm (Const.int 32 0x00000001#32))),
         ("if.else17.3", (Operand.imm (Const.int 32 0x00000000#32))),
         ("if.else17.2", (Operand.imm (Const.int 32 0x00000000#32))),
         ("if.else17.1", (Operand.imm (Const.int 32 0x00000000#32))),
         ("if.else17", (Operand.imm (Const.int 32 0x00000000#32)))]]
      (stateAt env s) = _
    hex_block
  rw [hex_step_of (stateAt env s) "cleanup35"
    ⟨"cleanup35", flatHex4Cleanup35Instrs,
     Term.ret (Ty.int 32) (some (.reg "%retval.3"))⟩ _ hpc flatHex4_findBlock_cleanup35 hcode]
  have hlook : evalOperand (stateAt (cells [("%retval.3", .int 32 w)] env) s)
      (.reg "%retval.3") = some (.int 32 w) :=
    BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk)
  rw [hex_execTerm_ret32 _ _ _ hlook]



/-! #### The four loop-increment blocks -/

private theorem hex_forinc (env : Env) (s : State) (q : Nat) (P : String) (cx cv : BitVec 32)
    (d1 : UInt8)
    (hpc : s.pc = "for.inc") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("entry", (Operand.imm (Const.int 32 0xffffffd0#32))),
                            ("if.else", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("if.else17", (Operand.imm (Const.int 32 0xffffffc9#32)))]
      = some (.imm (.int 32 cx)))
    (hq : lookupName env "%q" = some (.ptr q))
    (hconv : lookupName env "%conv" = some (.int 32 cv))
    (hread : readBytes s.mem (q + 1) 1 = some [d1]) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d1.toNat
       let e : Env := cells [("%or.cond.1", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
                             ("%5", .int 8 (x + 0xd0#8)),
                             ("%conv.1", .int 32 (BitVec.ofNat 32 x.toNat)),
                             ("%4", .int 8 x),
                             ("%arrayidx.1", .ptr (q + 1)),
                             ("%sub", .int 32 (cx + cv)),
                             ("%.sink", .int 32 cx)] env
       let st : State := stateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc.1", pre := some "for.inc" }
       else .jump { st with pc := "if.else.1", pre := some "for.inc" }) := by
  dsimp only
  have hpos1 : (BitVec.signExtend 64 (1#64)).toNat < 2 ^ 63 := by decide
  have hcode : denoteCode flatValidateCalls flatHex4ForIncInstrs (stateAt env s) =
      some (stateAt (cells [("%or.cond.1", .int 1 (evalICmp .ult
          (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
        ("%5", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
        ("%conv.1", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
        ("%4", .int 8 (BitVec.ofNat 8 d1.toNat)),
        ("%arrayidx.1", .ptr (q + 1)),
        ("%sub", .int 32 (cx + cv)),
        ("%.sink", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink" (Ty.int 32)
          [("entry", (Operand.imm (Const.int 32 0xffffffd0#32))),
           ("if.else", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("if.else17", (Operand.imm (Const.int 32 0xffffffc9#32)))],
        Instr.binop "%sub" (BinOp.add) 32 (.reg "%.sink") (.reg "%conv"),
        Instr.gep "%arrayidx.1" (Ty.int 8) (.reg "%q") (.imm (Const.int 64 0x0000000000000001#64)),
        Instr.load "%4" (Ty.int 8) (.reg "%arrayidx.1"),
        Instr.zext "%conv.1" 8 32 (.reg "%4"),
        Instr.binop "%5" (BinOp.add) 8 (.reg "%4") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond.1" (IPred.ult) 8 (.reg "%5") (.imm (Const.int 8 0x0a#8)) ]
      (stateAt env s) = _
    hex_block
    all_goals first | assumption | decide
  rw [hex_step_of (stateAt env s) "for.inc"
    ⟨"for.inc", flatHex4ForIncInstrs,
     Term.condbr (.reg "%or.cond.1") "for.inc.1" "if.else.1"⟩ _ hpc flatHex4_findBlock_for_inc hcode]
  have hlook : evalOperand (stateAt (cells [("%or.cond.1", .int 1 (evalICmp .ult
      (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
      ("%5", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
      ("%conv.1", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
      ("%4", .int 8 (BitVec.ofNat 8 d1.toNat)),
      ("%arrayidx.1", .ptr (q + 1)),
      ("%sub", .int 32 (cx + cv)),
      ("%.sink", .int 32 cx)] env) s) (.reg "%or.cond.1") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)) :=
    BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk)
  rw [hex_execTerm_condbr_ult _ "%or.cond.1" (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8
    "for.inc.1" "if.else.1" hlook]
  dsimp only [BlockEval.stateAt]
  rw [hpc]

private theorem hex_forinc1 (env : Env) (s : State) (q : Nat) (P : String) (cx cv : BitVec 32)
    (d2 : UInt8)
    (hpc : s.pc = "for.inc.1") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.1", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.1", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hq : lookupName env "%q" = some (.ptr q))
    (hconv : lookupName env "%conv.1" = some (.int 32 cv))
    (hread : readBytes s.mem (q + 2) 1 = some [d2]) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d2.toNat
       let e : Env := cells [("%or.cond.2", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
                             ("%9", .int 8 (x + 0xd0#8)),
                             ("%conv.2", .int 32 (BitVec.ofNat 32 x.toNat)),
                             ("%8", .int 8 x),
                             ("%arrayidx.2", .ptr (q + 2)),
                             ("%sub.1", .int 32 (cx + cv)),
                             ("%.sink60", .int 32 cx)] env
       let st : State := stateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc.2", pre := some "for.inc.1" }
       else .jump { st with pc := "if.else.2", pre := some "for.inc.1" }) := by
  dsimp only
  have hpos2 : (BitVec.signExtend 64 (2#64)).toNat < 2 ^ 63 := by decide
  have hcode : denoteCode flatValidateCalls flatHex4ForInc1Instrs (stateAt env s) =
      some (stateAt (cells [("%or.cond.2", .int 1 (evalICmp .ult
          (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
        ("%9", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
        ("%conv.2", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
        ("%8", .int 8 (BitVec.ofNat 8 d2.toNat)),
        ("%arrayidx.2", .ptr (q + 2)),
        ("%sub.1", .int 32 (cx + cv)),
        ("%.sink60", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink60" (Ty.int 32)
          [("if.else17.1", (Operand.imm (Const.int 32 0xffffffc9#32))),
           ("if.else.1", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("for.inc", (Operand.imm (Const.int 32 0xffffffd0#32)))],
        Instr.binop "%sub.1" (BinOp.add) 32 (.reg "%.sink60") (.reg "%conv.1"),
        Instr.gep "%arrayidx.2" (Ty.int 8) (.reg "%q") (.imm (Const.int 64 0x0000000000000002#64)),
        Instr.load "%8" (Ty.int 8) (.reg "%arrayidx.2"),
        Instr.zext "%conv.2" 8 32 (.reg "%8"),
        Instr.binop "%9" (BinOp.add) 8 (.reg "%8") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond.2" (IPred.ult) 8 (.reg "%9") (.imm (Const.int 8 0x0a#8)) ]
      (stateAt env s) = _
    hex_block
    all_goals first | assumption | decide
  rw [hex_step_of (stateAt env s) "for.inc.1"
    ⟨"for.inc.1", flatHex4ForInc1Instrs,
     Term.condbr (.reg "%or.cond.2") "for.inc.2" "if.else.2"⟩ _ hpc flatHex4_findBlock_for_inc_1 hcode]
  have hlook : evalOperand (stateAt (cells [("%or.cond.2", .int 1 (evalICmp .ult
      (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
      ("%9", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
      ("%conv.2", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
      ("%8", .int 8 (BitVec.ofNat 8 d2.toNat)),
      ("%arrayidx.2", .ptr (q + 2)),
      ("%sub.1", .int 32 (cx + cv)),
      ("%.sink60", .int 32 cx)] env) s) (.reg "%or.cond.2") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)) :=
    BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk)
  rw [hex_execTerm_condbr_ult _ "%or.cond.2" (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8
    "for.inc.2" "if.else.2" hlook]
  dsimp only [BlockEval.stateAt]
  rw [hpc]

private theorem hex_forinc2 (env : Env) (s : State) (q : Nat) (P : String) (cx cv : BitVec 32)
    (su su1 : BitVec 32) (d3 : UInt8)
    (hpc : s.pc = "for.inc.2") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.2", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.2", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.1", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hq : lookupName env "%q" = some (.ptr q))
    (hconv : lookupName env "%conv.2" = some (.int 32 cv))
    (hsub : lookupName env "%sub" = some (.int 32 su))
    (hsub1 : lookupName env "%sub.1" = some (.int 32 su1))
    (hread : readBytes s.mem (q + 3) 1 = some [d3]) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      (let x : BitVec 8 := BitVec.ofNat 8 d3.toNat
       let e : Env := cells [("%or.cond.3", .int 1 (evalICmp .ult (x + 0xd0#8) 0x0a#8)),
                             ("%15", .int 8 (x + 0xd0#8)),
                             ("%conv.3", .int 32 (BitVec.ofNat 32 x.toNat)),
                             ("%14", .int 8 x),
                             ("%arrayidx.3", .ptr (q + 3)),
                             ("%or.2", .int 32 ((cx + cv) ||| ((su <<< 8) ||| (su1 <<< 4)))),
                             ("%shl.2", .int 32 ((su <<< 8) ||| (su1 <<< 4))),
                             ("%13", .int 32 (su1 <<< 4)),
                             ("%12", .int 32 (su <<< 8)),
                             ("%sub.2", .int 32 (cx + cv)),
                             ("%.sink61", .int 32 cx)] env
       let st : State := stateAt e s
       if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump { st with pc := "for.inc.3", pre := some "for.inc.2" }
       else .jump { st with pc := "if.else.3", pre := some "for.inc.2" }) := by
  dsimp only
  have hpos3 : (BitVec.signExtend 64 (3#64)).toNat < 2 ^ 63 := by decide
  have hcode : denoteCode flatValidateCalls flatHex4ForInc2Instrs (stateAt env s) =
      some (stateAt (cells [("%or.cond.3", .int 1 (evalICmp .ult
          (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
        ("%15", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
        ("%conv.3", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
        ("%14", .int 8 (BitVec.ofNat 8 d3.toNat)),
        ("%arrayidx.3", .ptr (q + 3)),
        ("%or.2", .int 32 ((cx + cv) ||| ((su <<< 8) ||| (su1 <<< 4)))),
        ("%shl.2", .int 32 ((su <<< 8) ||| (su1 <<< 4))),
        ("%13", .int 32 (su1 <<< 4)),
        ("%12", .int 32 (su <<< 8)),
        ("%sub.2", .int 32 (cx + cv)),
        ("%.sink61", .int 32 cx)] env) s) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink61" (Ty.int 32)
          [("if.else17.2", (Operand.imm (Const.int 32 0xffffffc9#32))),
           ("if.else.2", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("for.inc.1", (Operand.imm (Const.int 32 0xffffffd0#32)))],
        Instr.binop "%sub.2" (BinOp.add) 32 (.reg "%.sink61") (.reg "%conv.2"),
        Instr.binop "%12" (BinOp.shl) 32 (.reg "%sub") (.imm (Const.int 32 0x00000008#32)),
        Instr.binop "%13" (BinOp.shl) 32 (.reg "%sub.1") (.imm (Const.int 32 0x00000004#32)),
        Instr.binop "%shl.2" (BinOp.or) 32 (.reg "%12") (.reg "%13"),
        Instr.binop "%or.2" (BinOp.or) 32 (.reg "%sub.2") (.reg "%shl.2"),
        Instr.gep "%arrayidx.3" (Ty.int 8) (.reg "%q") (.imm (Const.int 64 0x0000000000000003#64)),
        Instr.load "%14" (Ty.int 8) (.reg "%arrayidx.3"),
        Instr.zext "%conv.3" 8 32 (.reg "%14"),
        Instr.binop "%15" (BinOp.add) 8 (.reg "%14") (.imm (Const.int 8 0xd0#8)),
        Instr.icmp "%or.cond.3" (IPred.ult) 8 (.reg "%15") (.imm (Const.int 8 0x0a#8)) ]
      (stateAt env s) = _
    hex_block
    all_goals first | assumption | decide
  rw [hex_step_of (stateAt env s) "for.inc.2"
    ⟨"for.inc.2", flatHex4ForInc2Instrs,
     Term.condbr (.reg "%or.cond.3") "for.inc.3" "if.else.3"⟩ _ hpc flatHex4_findBlock_for_inc_2 hcode]
  have hlook : evalOperand (stateAt (cells [("%or.cond.3", .int 1 (evalICmp .ult
      (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
      ("%15", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
      ("%conv.3", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
      ("%14", .int 8 (BitVec.ofNat 8 d3.toNat)),
      ("%arrayidx.3", .ptr (q + 3)),
      ("%or.2", .int 32 ((cx + cv) ||| ((su <<< 8) ||| (su1 <<< 4)))),
      ("%shl.2", .int 32 ((su <<< 8) ||| (su1 <<< 4))),
      ("%13", .int 32 (su1 <<< 4)),
      ("%12", .int 32 (su <<< 8)),
      ("%sub.2", .int 32 (cx + cv)),
      ("%.sink61", .int 32 cx)] env) s) (.reg "%or.cond.3") =
      some (.int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)) :=
    BlockEval.evalOperand_reg_of _ _ _ _ (by block_lk)
  rw [hex_execTerm_condbr_ult _ "%or.cond.3" (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8
    "for.inc.3" "if.else.3" hlook]
  dsimp only [BlockEval.stateAt]
  rw [hpc]

private theorem hex_forinc3 (env : Env) (s : State) (out : Nat) (P : String) (cx cv : BitVec 32)
    (o2 : BitVec 32)
    (hpc : s.pc = "for.inc.3") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.3", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.3", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.2", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.3" = some (.int 32 cv))
    (hor2 : lookupName env "%or.2" = some (.int 32 o2))
    (hout : lookupName env "%out" = some (.ptr out)) :
    step flatValidateCalls flatHex4Body (stateAt env s) =
      (let e : Env := cells [("%or.3", .int 32 ((cx + cv) ||| (o2 <<< 4))),
                             ("%shl.3", .int 32 (o2 <<< 4)),
                             ("%sub.3", .int 32 (cx + cv)),
                             ("%.sink62", .int 32 cx)] env
       let st : State := stateAt e ({ s with mem := writeBytes s.mem out (natToBytes ((cx + cv) ||| (o2 <<< 4)).toNat 4) })
       .jump { st with pc := "cleanup35", pre := some "for.inc.3" }) := by
  dsimp only
  have hcode : denoteCode flatValidateCalls flatHex4ForInc3Instrs (stateAt env s) =
      some (stateAt (cells [("%or.3", .int 32 ((cx + cv) ||| (o2 <<< 4))),
        ("%shl.3", .int 32 (o2 <<< 4)),
        ("%sub.3", .int 32 (cx + cv)),
        ("%.sink62", .int 32 cx)] env)
        ({ s with mem := writeBytes s.mem out (natToBytes ((cx + cv) ||| (o2 <<< 4)).toNat 4) })) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink62" (Ty.int 32)
          [("if.else17.3", (Operand.imm (Const.int 32 0xffffffc9#32))),
           ("if.else.3", (Operand.imm (Const.int 32 0xffffffa9#32))),
           ("for.inc.2", (Operand.imm (Const.int 32 0xffffffd0#32)))],
        Instr.binop "%sub.3" (BinOp.add) 32 (.reg "%.sink62") (.reg "%conv.3"),
        Instr.binop "%shl.3" (BinOp.shl) 32 (.reg "%or.2") (.imm (Const.int 32 0x00000004#32)),
        Instr.binop "%or.3" (BinOp.or) 32 (.reg "%sub.3") (.reg "%shl.3"),
        Instr.store (Ty.int 32) (.reg "%or.3") (.reg "%out") ]
      (stateAt env s) = _
    hex_block
    all_goals first | assumption | decide
  rw [hex_step_of (stateAt env s) "for.inc.3"
    ⟨"for.inc.3", flatHex4ForInc3Instrs, Term.br "cleanup35"⟩ _ hpc flatHex4_findBlock_for_inc_3 hcode]
  rw [hex_execTerm_br]
  dsimp only [BlockEval.stateAt, State.bind]
  rw [hpc]

/-! #### The digit contribution and `hex4` -/

private theorem hex4_four_some (d0 d1 d2 d3 : UInt8) (v0 v1 v2 v3 : Nat)
    (h0 : hexDigit d0 = some v0) (h1 : hexDigit d1 = some v1)
    (h2 : hexDigit d2 = some v2) (h3 : hexDigit d3 = some v3) :
    hex4 [d0, d1, d2, d3] 0 = some (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) := by
  simp [hex4, h0, h1, h2, h3]

private theorem hex4_four_none (d0 d1 d2 d3 : UInt8)
    (h : hexDigit d0 = none ∨ hexDigit d1 = none ∨
         hexDigit d2 = none ∨ hexDigit d3 = none) :
    hex4 [d0, d1, d2, d3] 0 = none := by
  rcases h with h | h | h | h <;> simp [hex4, h]

private theorem hex_readBytes_length {m : Mem} {a n : Nat} {bs : List UInt8}
    (h : readBytes m a n = some bs) : bs.length = n := by
  induction n generalizing a bs with
  | zero => simp only [readBytes, Option.some.injEq] at h; subst h; rfl
  | succ n ih =>
      simp only [readBytes] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i b rest hrest
          cases h
          simp [ih hrest]

private theorem hex_readBytes_one {m : Mem} {a : Nat} {b : UInt8}
    (h : readByte m a = some b) : readBytes m a 1 = some [b] := by
  simp [readBytes, h]



/-! #### The digit classifications -/

private theorem hex_digit_none_tests (x : BitVec 8) (h : hexDigit (UInt8.ofBitVec x) = none) :
    BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
    BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
    BitVec.ult (x + 0xbf#8) 0x06#8 = false := by
  decide +revert

private theorem hex_digit_tests_some (d : UInt8) (v : Nat) (h : hexDigit d = some v) :
    (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = true ∧
       v = d.toNat - 0x30) ∨
    (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
     BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = true ∧
       v = d.toNat - 0x57) ∨
    (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
     BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
     BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = true ∧
       v = d.toNat - 0x37) := by
  have hbr := hexDigit_tests (BitVec.ofNat 8 d.toNat)
  rw [ofBitVec_ofNat d] at hbr
  rw [hbr] at h
  have hx : (BitVec.ofNat 8 d.toNat).toNat = d.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simpa using d.toBitVec.isLt)
  clear hbr
  split at h
  · rename_i ht1
    rw [hx] at h; cases h
    exact Or.inl ⟨ht1, rfl⟩
  · rename_i ht1
    have ht1f : BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false := by
      simpa [Bool.not_eq_true] using ht1
    split at h
    · rename_i ht2
      rw [hx] at h; cases h
      exact Or.inr (Or.inl ⟨ht1f, ht2, rfl⟩)
    · rename_i ht2
      have ht2f : BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false := by
        simpa [Bool.not_eq_true] using ht2
      split at h
      · rename_i ht3
        rw [hx] at h; cases h
        exact Or.inr (Or.inr ⟨ht1f, ht2f, ht3, rfl⟩)
      · cases h

/-- The byte at `q + k` from the four-byte read. -/
private theorem hex_read_at {mem : Mem} {q : Nat} {d0 d1 d2 d3 : UInt8}
    (h : readBytes mem q 4 = some [d0, d1, d2, d3]) :
    readBytes mem q 1 = some [d0] ∧ readBytes mem (q + 1) 1 = some [d1] ∧
    readBytes mem (q + 2) 1 = some [d2] ∧ readBytes mem (q + 3) 1 = some [d3] := by
  have h0 : readByte mem q = some d0 := by
    have := readByte_of_readBytes h (k := 0) (by decide); simpa using this
  have h1 : readByte mem (q + 1) = some d1 := by
    have := readByte_of_readBytes h (k := 1) (by decide); simpa using this
  have h2 : readByte mem (q + 2) = some d2 := by
    have := readByte_of_readBytes h (k := 2) (by decide); simpa using this
  have h3 : readByte mem (q + 3) = some d3 := by
    have := readByte_of_readBytes h (k := 3) (by decide); simpa using this
  exact ⟨hex_readBytes_one h0, hex_readBytes_one h1,
    hex_readBytes_one h2, hex_readBytes_one h3⟩

private theorem hex_run_fail0 (mem : Mem) (next q out : Nat) (d0 d1 d2 d3 : UInt8)
    (hread : readBytes mem q 4 = some [d0, d1, d2, d3])
    (h0 : hexDigit d0 = none) :
    ∃ M' : Mem,
      runFuel flatValidateCalls 32 flatHex4Body
        (stagedState flatHex4Body [.ptr q, .ptr out] mem next) =
        some (.ret (some (.int 32 0)) M') ∧ M' = mem := by
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hex_read_at hread
  obtain ⟨ht1, ht2, ht3⟩ :=
    hex_digit_none_tests (BitVec.ofNat 8 d0.toNat) (by rwa [ofBitVec_ofNat])
  let st0 : State := stagedState flatHex4Body [.ptr q, .ptr out] mem next
  have hpc0 : st0.pc = "entry" := rfl
  have hq0 : lookupName st0.env "%q" = some (.ptr q) := by
    have henv : st0.env = ([("%q", (.ptr q : Value)), ("%out", (.ptr out : Value))] : Env) := rfl
    rw [henv]; simp [lookupName]
  let e1 : Env := cells [("%or.cond", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
                         ("%1", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
                         ("%conv", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
                         ("%0", .int 8 (BitVec.ofNat 8 d0.toNat))] st0.env
  let s1 : State := { st0 with pc := "if.else", pre := some "entry" }
  have hstep1 : step flatValidateCalls flatHex4Body st0 = .jump (stateAt e1 s1) := by
    have he := hex_entry st0.env st0 q d0 hpc0 hq0 hr0
    dsimp only at he
    rw [hex_bif_false _ _ _ ht1] at he
    dsimp only [e1, s1, stateAt] at he ⊢
    exact he
  have hpc1 : s1.pc = "if.else" := rfl
  have hlook0 : lookupName e1 "%0" = some (.int 8 (BitVec.ofNat 8 d0.toNat)) := by
    dsimp only [e1]; block_lk
  let e2 : Env := cells [("%or.cond37", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8)),
                         ("%2", .int 8 (BitVec.ofNat 8 d0.toNat + 0x9f#8))] e1
  let s2 : State := { s1 with pc := "if.else17", pre := some "if.else" }
  have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
    have he := hex_test_block e1 s1 "if.else" "%0" "%2" "%or.cond37"
      (BitVec.ofNat 8 d0.toNat) 0x9f#8 0x06#8 "for.inc" "if.else17"
      hpc1 hlook0 flatHex4_findBlock_if_else
    dsimp only at he
    rw [hex_bif_false _ _ _ ht2] at he
    dsimp only [e2, s2, stateAt] at he ⊢
    exact he
  have hpc2 : s2.pc = "if.else17" := rfl
  have hlook1 : lookupName e2 "%0" = some (.int 8 (BitVec.ofNat 8 d0.toNat)) := by
    dsimp only [e2]; block_lk
  let e3 : Env := cells [("%or.cond38", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8)),
                         ("%3", .int 8 (BitVec.ofNat 8 d0.toNat + 0xbf#8))] e2
  let s3 : State := { s2 with pc := "cleanup35", pre := some "if.else17" }
  have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
    have he := hex_test_block e2 s2 "if.else17" "%0" "%3" "%or.cond38"
      (BitVec.ofNat 8 d0.toNat) 0xbf#8 0x06#8 "for.inc" "cleanup35"
      hpc2 hlook1 flatHex4_findBlock_if_else17
    dsimp only at he
    rw [hex_bif_false _ _ _ ht3] at he
    dsimp only [e3, s3, stateAt] at he ⊢
    exact he
  have hpc3 : s3.pc = "cleanup35" := rfl
  have hpre3 : s3.pre = some "if.else17" := rfl
  have hinc3 : phiIncoming "if.else17"
      [("for.inc.3", (Operand.imm (Const.int 32 0x00000001#32))),
       ("if.else17.3", (Operand.imm (Const.int 32 0x00000000#32))),
       ("if.else17.2", (Operand.imm (Const.int 32 0x00000000#32))),
       ("if.else17.1", (Operand.imm (Const.int 32 0x00000000#32))),
       ("if.else17", (Operand.imm (Const.int 32 0x00000000#32)))]
      = some (.imm (.int 32 0x00000000#32)) := by decide
  have hstep4 : step flatValidateCalls flatHex4Body (stateAt e3 s3) =
      .ret (some (.int 32 0x00000000#32)) (stateAt (cells [("%retval.3", .int 32 0x00000000#32)] e3) s3) :=
    hex_cleanup35 e3 s3 "if.else17" 0x00000000#32 hpc3 hpre3 hinc3
  have hrun : runFuel flatValidateCalls 32 flatHex4Body st0 =
      some (.ret (some (.int 32 0x00000000#32)) mem) := by
    rw [hex_runFuel_jump_succ hstep1, hex_runFuel_jump_succ hstep2,
      hex_runFuel_jump_succ hstep3]
    have h1 := hex_runFuel_ret_one hstep4
    have h2 := runFuel_mono_le (n := 1) (m := 29) (by decide) h1
    simpa only [stateAt, s3, s2, s1, st0, stagedState] using h2
  exact ⟨mem, hrun, rfl⟩



/-! #### Chain composition -/

private theorem hex_runFuel_jumps2 {calls : Calls} {f : Function} {s1 s2 s3 : State}
    (h1 : step calls f s1 = .jump s2) (h2 : step calls f s2 = .jump s3) (k : Nat) :
    runFuel calls (2 + k) f s1 = runFuel calls k f s3 := by
  rw [show 2 + k = (1 + k) + 1 from by omega, hex_runFuel_jump_succ h1]
  rw [show 1 + k = k + 1 from by omega, hex_runFuel_jump_succ h2]

private theorem hex_runFuel_jumps3 {calls : Calls} {f : Function} {s1 s2 s3 s4 : State}
    (h1 : step calls f s1 = .jump s2) (h2 : step calls f s2 = .jump s3)
    (h3 : step calls f s3 = .jump s4) (k : Nat) :
    runFuel calls (3 + k) f s1 = runFuel calls k f s4 := by
  rw [show 3 + k = (2 + k) + 1 from by omega, hex_runFuel_jump_succ h1]
  exact hex_runFuel_jumps2 h2 h3 k

private theorem hex_runFuel_ret2 {calls : Calls} {f : Function} {s1 s2 s3 : State}
    {v : Value}
    (h1 : step calls f s1 = .jump s2) (hr : step calls f s2 = .ret (some v) s3) :
    runFuel calls 2 f s1 = some (.ret (some v) s3.mem) := by
  rw [show 2 = 1 + 1 from rfl, hex_runFuel_jump_succ h1, hex_runFuel_ret_one hr]

private theorem hex_runFuel_ret3 {calls : Calls} {f : Function} {s1 s2 s3 s4 : State}
    {v : Value}
    (h1 : step calls f s1 = .jump s2) (h2 : step calls f s2 = .jump s3)
    (hr : step calls f s3 = .ret (some v) s4) :
    runFuel calls 3 f s1 = some (.ret (some v) s4.mem) := by
  rw [show 3 = 2 + 1 from rfl, hex_runFuel_jump_succ h1, hex_runFuel_ret2 h2 hr]

private theorem hex_runFuel_ret4 {calls : Calls} {f : Function} {s1 s2 s3 s4 s5 : State}
    {v : Value}
    (h1 : step calls f s1 = .jump s2) (h2 : step calls f s2 = .jump s3)
    (h3 : step calls f s3 = .jump s4) (hr : step calls f s4 = .ret (some v) s5) :
    runFuel calls 4 f s1 = some (.ret (some v) s5.mem) := by
  rw [show 4 = 3 + 1 from rfl, hex_runFuel_jump_succ h1, hex_runFuel_ret3 h2 h3 hr]

private theorem hex_runFuel_ret5 {calls : Calls} {f : Function} {s1 s2 s3 s4 s5 s6 : State}
    {v : Value}
    (h1 : step calls f s1 = .jump s2) (h2 : step calls f s2 = .jump s3)
    (h3 : step calls f s3 = .jump s4) (h4 : step calls f s4 = .jump s5)
    (hr : step calls f s5 = .ret (some v) s6) :
    runFuel calls 5 f s1 = some (.ret (some v) s6.mem) := by
  rw [show 5 = 4 + 1 from rfl, hex_runFuel_jump_succ h1, hex_runFuel_ret4 h2 h3 h4 hr]

private theorem hex_runFuel_ret6 {calls : Calls} {f : Function} {s1 s2 s3 s4 s5 s6 s7 : State}
    {v : Value}
    (h1 : step calls f s1 = .jump s2) (h2 : step calls f s2 = .jump s3)
    (h3 : step calls f s3 = .jump s4) (h4 : step calls f s4 = .jump s5)
    (h5 : step calls f s5 = .jump s6) (hr : step calls f s6 = .ret (some v) s7) :
    runFuel calls 6 f s1 = some (.ret (some v) s7.mem) := by
  rw [show 6 = 5 + 1 from rfl, hex_runFuel_jump_succ h1, hex_runFuel_ret5 h2 h3 h4 h5 hr]

/-! #### The head predicates -/

private def inForinc : List (String × Operand) :=
  [("entry", (Operand.imm (Const.int 32 0xffffffd0#32))),
   ("if.else", (Operand.imm (Const.int 32 0xffffffa9#32))),
   ("if.else17", (Operand.imm (Const.int 32 0xffffffc9#32)))]

private def inForinc1 : List (String × Operand) :=
  [("if.else17.1", (Operand.imm (Const.int 32 0xffffffc9#32))),
   ("if.else.1", (Operand.imm (Const.int 32 0xffffffa9#32))),
   ("for.inc", (Operand.imm (Const.int 32 0xffffffd0#32)))]

private def inForinc2 : List (String × Operand) :=
  [("if.else17.2", (Operand.imm (Const.int 32 0xffffffc9#32))),
   ("if.else.2", (Operand.imm (Const.int 32 0xffffffa9#32))),
   ("for.inc.1", (Operand.imm (Const.int 32 0xffffffd0#32)))]

private def inForinc3 : List (String × Operand) :=
  [("if.else17.3", (Operand.imm (Const.int 32 0xffffffc9#32))),
   ("if.else.3", (Operand.imm (Const.int 32 0xffffffa9#32))),
   ("for.inc.2", (Operand.imm (Const.int 32 0xffffffd0#32)))]

private def inCleanup35 : List (String × Operand) :=
  [("for.inc.3", (Operand.imm (Const.int 32 0x00000001#32))),
   ("if.else17.3", (Operand.imm (Const.int 32 0x00000000#32))),
   ("if.else17.2", (Operand.imm (Const.int 32 0x00000000#32))),
   ("if.else17.1", (Operand.imm (Const.int 32 0x00000000#32))),
   ("if.else17", (Operand.imm (Const.int 32 0x00000000#32)))]

private def HForinc (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 : Nat) : Prop :=
  s.mem = mem ∧ s.pc = "for.inc" ∧ s.pre = some P ∧
  phiIncoming P inForinc = some (.imm (.int 32 cx)) ∧
  lookupName env "%q" = some (.ptr q) ∧ lookupName env "%out" = some (.ptr out) ∧
  lookupName env "%conv" = some (.int 32 cv) ∧ cx + cv = BitVec.ofNat 32 v0

private def HForinc1 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 : Nat) : Prop :=
  s.mem = mem ∧ s.pc = "for.inc.1" ∧ s.pre = some P ∧
  phiIncoming P inForinc1 = some (.imm (.int 32 cx)) ∧
  lookupName env "%q" = some (.ptr q) ∧ lookupName env "%out" = some (.ptr out) ∧
  lookupName env "%conv.1" = some (.int 32 cv) ∧
  lookupName env "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
  cx + cv = BitVec.ofNat 32 v1

private def HForinc2 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 v2 : Nat) : Prop :=
  s.mem = mem ∧ s.pc = "for.inc.2" ∧ s.pre = some P ∧
  phiIncoming P inForinc2 = some (.imm (.int 32 cx)) ∧
  lookupName env "%q" = some (.ptr q) ∧ lookupName env "%out" = some (.ptr out) ∧
  lookupName env "%conv.2" = some (.int 32 cv) ∧
  lookupName env "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
  lookupName env "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) ∧
  cx + cv = BitVec.ofNat 32 v2

private def HForinc3 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 v2 v3 : Nat) : Prop :=
  s.mem = mem ∧ s.pc = "for.inc.3" ∧ s.pre = some P ∧
  phiIncoming P inForinc3 = some (.imm (.int 32 cx)) ∧
  lookupName env "%out" = some (.ptr out) ∧
  lookupName env "%conv.3" = some (.int 32 cv) ∧
  lookupName env "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
  lookupName env "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) ∧
  lookupName env "%sub.2" = some (.int 32 (BitVec.ofNat 32 v2)) ∧
  lookupName env "%or.2" = some (.int 32
    (BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) ∧
  cx + cv = BitVec.ofNat 32 v3



private theorem hex_entry_some (mem : Mem) (next q out : Nat) (d0 : UInt8) (v0 : Nat)
    (hd0 : hexDigit d0 = some v0)
    (hr0 : readBytes mem q 1 = some [d0]) :
    ∃ (n : Nat) (env : Env) (s : State) (P : String) (cx cv : BitVec 32),
      n ≤ 3 ∧ HForinc mem env s q out P cx cv v0 ∧
      (∀ k, runFuel flatValidateCalls (n + k) flatHex4Body
          (stagedState flatHex4Body [.ptr q, .ptr out] mem next) =
        runFuel flatValidateCalls k flatHex4Body (stateAt env s)) := by
  have hx : (BitVec.ofNat 8 d0.toNat).toNat = d0.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa using d0.toBitVec.isLt)
  let st0 : State := stagedState flatHex4Body [.ptr q, .ptr out] mem next
  have hpc0 : st0.pc = "entry" := rfl
  have hq0 : lookupName st0.env "%q" = some (.ptr q) := by
    have henv : st0.env = ([("%q", (.ptr q : Value)), ("%out", (.ptr out : Value))] : Env) := rfl
    rw [henv]; simp [lookupName]
  have hout0 : lookupName st0.env "%out" = some (.ptr out) := by
    have henv : st0.env = ([("%q", (.ptr q : Value)), ("%out", (.ptr out : Value))] : Env) := rfl
    rw [henv]; simp [lookupName]
  rcases hex_digit_tests_some d0 v0 hd0 with ⟨hb1, hv⟩ | ⟨hb1, hb2, hv⟩ | ⟨hb1, hb2, hb3, hv⟩
  · -- test 1: entry -> for.inc, constant -48
    let e1 : Env := cells [("%or.cond", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
                           ("%1", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
                           ("%conv", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
                           ("%0", .int 8 (BitVec.ofNat 8 d0.toNat))] st0.env
    let s1 : State := { st0 with pc := "for.inc", pre := some "entry" }
    have hstep : step flatValidateCalls flatHex4Body st0 = .jump (stateAt e1 s1) := by
      have he := hex_entry st0.env st0 q d0 hpc0 hq0 hr0
      dsimp only at he
      rw [hex_bif_true _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hconv : lookupName e1 "%conv" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)) := by
      dsimp only [e1]; block_lk
    have hcontr : (0xffffffd0#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat = BitVec.ofNat 32 v0 := by
      have hc := hex_contrib_b1 (BitVec.ofNat 8 d0.toNat) hb1
      rw [hx] at hc
      rw [hx, hv]
      exact hc
    refine ⟨1, e1, s1, "entry", 0xffffffd0#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, by decide, ?_, ?_, hconv, hcontr⟩
      · dsimp only [e1]; block_lk
      · dsimp only [e1]; block_lk
    · intro k
      simpa [st0, Nat.add_comm] using hex_runFuel_jump_succ hstep k
  · -- test 2: entry -> if.else -> for.inc, constant -87
    let e1 : Env := cells [("%or.cond", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
                           ("%1", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
                           ("%conv", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
                           ("%0", .int 8 (BitVec.ofNat 8 d0.toNat))] st0.env
    let s1 : State := { st0 with pc := "if.else", pre := some "entry" }
    have hstep1 : step flatValidateCalls flatHex4Body st0 = .jump (stateAt e1 s1) := by
      have he := hex_entry st0.env st0 q d0 hpc0 hq0 hr0
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else" := rfl
    have hd1 : lookupName e1 "%0" = some (.int 8 (BitVec.ofNat 8 d0.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8)),
                           ("%2", .int 8 (BitVec.ofNat 8 d0.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "for.inc", pre := some "if.else" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else" "%0" "%2" "%or.cond37"
        (BitVec.ofNat 8 d0.toNat) 0x9f#8 0x06#8 "for.inc" "if.else17"
        hpc1 hd1 flatHex4_findBlock_if_else
      dsimp only at he
      rw [hex_bif_true _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hconv : lookupName e2 "%conv" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)) := by
      dsimp only [e2, e1]; block_lk
    have hcontr : (0xffffffa9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat = BitVec.ofNat 32 v0 := by
      have hc := hex_contrib_b2 (BitVec.ofNat 8 d0.toNat) hb2
      rw [hx] at hc
      rw [hx, hv]
      exact hc
    refine ⟨2, e2, s2, "if.else", 0xffffffa9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, by decide, ?_, ?_, hconv, hcontr⟩
      · dsimp only [e2]; block_lk
      · dsimp only [e2]; block_lk
    · intro k
      simpa [st0] using hex_runFuel_jumps2 hstep1 hstep2 k
  · -- test 3: entry -> if.else -> if.else17 -> for.inc, constant -55
    let e1 : Env := cells [("%or.cond", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
                           ("%1", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
                           ("%conv", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
                           ("%0", .int 8 (BitVec.ofNat 8 d0.toNat))] st0.env
    let s1 : State := { st0 with pc := "if.else", pre := some "entry" }
    have hstep1 : step flatValidateCalls flatHex4Body st0 = .jump (stateAt e1 s1) := by
      have he := hex_entry st0.env st0 q d0 hpc0 hq0 hr0
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else" := rfl
    have hd1 : lookupName e1 "%0" = some (.int 8 (BitVec.ofNat 8 d0.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8)),
                           ("%2", .int 8 (BitVec.ofNat 8 d0.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "if.else17", pre := some "if.else" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else" "%0" "%2" "%or.cond37"
        (BitVec.ofNat 8 d0.toNat) 0x9f#8 0x06#8 "for.inc" "if.else17"
        hpc1 hd1 flatHex4_findBlock_if_else
      dsimp only at he
      rw [hex_bif_false _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hpc2 : s2.pc = "if.else17" := rfl
    have hd2 : lookupName e2 "%0" = some (.int 8 (BitVec.ofNat 8 d0.toNat)) := by
      dsimp only [e2, e1]; block_lk
    let e3 : Env := cells [("%or.cond38", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8)),
                           ("%3", .int 8 (BitVec.ofNat 8 d0.toNat + 0xbf#8))] e2
    let s3 : State := { s2 with pc := "for.inc", pre := some "if.else17" }
    have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
      have he := hex_test_block e2 s2 "if.else17" "%0" "%3" "%or.cond38"
        (BitVec.ofNat 8 d0.toNat) 0xbf#8 0x06#8 "for.inc" "cleanup35"
        hpc2 hd2 flatHex4_findBlock_if_else17
      dsimp only at he
      rw [hex_bif_true _ _ _ hb3] at he
      dsimp only [e3, s3, stateAt] at he ⊢
      exact he
    have hconv : lookupName e3 "%conv" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hcontr : (0xffffffc9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat = BitVec.ofNat 32 v0 := by
      have hc := hex_contrib_b3 (BitVec.ofNat 8 d0.toNat) hb3
      rw [hx] at hc
      rw [hx, hv]
      exact hc
    refine ⟨3, e3, s3, "if.else17", 0xffffffc9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, by decide, ?_, ?_, hconv, hcontr⟩
      · dsimp only [e3]; block_lk
      · dsimp only [e3]; block_lk
    · intro k
      simpa [st0] using hex_runFuel_jumps3 hstep1 hstep2 hstep3 k



private theorem hex_fail1 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 : Nat) (d1 : UInt8)
    (h : HForinc mem env s q out P cx cv v0)
    (hd1 : hexDigit d1 = none)
    (hread1 : readBytes s.mem (q + 1) 1 = some [d1]) :
    runFuel flatValidateCalls 4 flatHex4Body (stateAt env s) =
      some (.ret (some (.int 32 0)) mem) := by
  obtain ⟨hmem, hpc, hpre, hinc, hq, hout, hconv, hcontr⟩ := h
  obtain ⟨ht1, ht2, ht3⟩ :=
    hex_digit_none_tests (BitVec.ofNat 8 d1.toNat) (by rwa [ofBitVec_ofNat])
  let e1 : Env := cells [("%or.cond.1", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
                         ("%5", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
                         ("%conv.1", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
                         ("%4", .int 8 (BitVec.ofNat 8 d1.toNat)),
                         ("%arrayidx.1", .ptr (q + 1)),
                         ("%sub", .int 32 (cx + cv)),
                         ("%.sink", .int 32 cx)] env
  let s1 : State := { s with pc := "if.else.1", pre := some "for.inc" }
  have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
    have he := hex_forinc env s q P cx cv d1 hpc hpre hinc hq hconv hread1
    dsimp only at he
    rw [hex_bif_false _ _ _ ht1] at he
    dsimp only [e1, s1, stateAt] at he ⊢
    exact he
  have hpc1 : s1.pc = "if.else.1" := rfl
  have hd1' : lookupName e1 "%4" = some (.int 8 (BitVec.ofNat 8 d1.toNat)) := by
    dsimp only [e1]; block_lk
  let e2 : Env := cells [("%or.cond37.1", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d1.toNat + 0x9f#8) 0x06#8)),
                         ("%6", .int 8 (BitVec.ofNat 8 d1.toNat + 0x9f#8))] e1
  let s2 : State := { s1 with pc := "if.else17.1", pre := some "if.else.1" }
  have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
    have he := hex_test_block e1 s1 "if.else.1" "%4" "%6" "%or.cond37.1"
      (BitVec.ofNat 8 d1.toNat) 0x9f#8 0x06#8 "for.inc.1" "if.else17.1"
      hpc1 hd1' flatHex4_findBlock_if_else_1
    dsimp only at he
    rw [hex_bif_false _ _ _ ht2] at he
    dsimp only [e2, s2, stateAt] at he ⊢
    exact he
  have hpc2 : s2.pc = "if.else17.1" := rfl
  have hd2 : lookupName e2 "%4" = some (.int 8 (BitVec.ofNat 8 d1.toNat)) := by
    dsimp only [e2, e1]; block_lk
  let e3 : Env := cells [("%or.cond38.1", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d1.toNat + 0xbf#8) 0x06#8)),
                         ("%7", .int 8 (BitVec.ofNat 8 d1.toNat + 0xbf#8))] e2
  let s3 : State := { s2 with pc := "cleanup35", pre := some "if.else17.1" }
  have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
    have he := hex_test_block e2 s2 "if.else17.1" "%4" "%7" "%or.cond38.1"
      (BitVec.ofNat 8 d1.toNat) 0xbf#8 0x06#8 "for.inc.1" "cleanup35"
      hpc2 hd2 flatHex4_findBlock_if_else17_1
    dsimp only at he
    rw [hex_bif_false _ _ _ ht3] at he
    dsimp only [e3, s3, stateAt] at he ⊢
    exact he
  have hpc3 : s3.pc = "cleanup35" := rfl
  have hpre3 : s3.pre = some "if.else17.1" := rfl
  have hinc3 : phiIncoming "if.else17.1" inCleanup35 =
      some (.imm (.int 32 0x00000000#32)) := by decide
  have hstep4 : step flatValidateCalls flatHex4Body (stateAt e3 s3) =
      .ret (some (.int 32 0x00000000#32))
        (stateAt (cells [("%retval.3", .int 32 0x00000000#32)] e3) s3) :=
    hex_cleanup35 e3 s3 "if.else17.1" 0x00000000#32 hpc3 hpre3 hinc3
  have hz : (0x00000000#32 : BitVec 32) = 0 := rfl
  have hrun := hex_runFuel_ret4 hstep1 hstep2 hstep3 hstep4
  simpa only [stateAt, s3, s2, s1, hmem, hz] using hrun

private theorem hex_advance0 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 : Nat) (d1 : UInt8) (v1 : Nat)
    (h : HForinc mem env s q out P cx cv v0)
    (hd1 : hexDigit d1 = some v1)
    (hread1 : readBytes s.mem (q + 1) 1 = some [d1]) :
    ∃ (n : Nat) (env' : Env) (s' : State) (P' : String) (cx' cv' : BitVec 32),
      n ≤ 3 ∧ HForinc1 mem env' s' q out P' cx' cv' v0 v1 ∧
      (∀ k, runFuel flatValidateCalls (n + k) flatHex4Body (stateAt env s) =
        runFuel flatValidateCalls k flatHex4Body (stateAt env' s')) := by
  obtain ⟨hmem, hpc, hpre, hinc, hq, hout, hconv, hcontr⟩ := h
  have hx1 : (BitVec.ofNat 8 d1.toNat).toNat = d1.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa using d1.toBitVec.isLt)
  rcases hex_digit_tests_some d1 v1 hd1 with ⟨hb1, hv⟩ | ⟨hb1, hb2, hv⟩ | ⟨hb1, hb2, hb3, hv⟩
  · -- for.inc -> for.inc.1, constant -48
    let e1 : Env := cells [("%or.cond.1", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
                           ("%5", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
                           ("%conv.1", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
                           ("%4", .int 8 (BitVec.ofNat 8 d1.toNat)),
                           ("%arrayidx.1", .ptr (q + 1)),
                           ("%sub", .int 32 (cx + cv)),
                           ("%.sink", .int 32 cx)] env
    let s1 : State := { s with pc := "for.inc.1", pre := some "for.inc" }
    have hstep : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc env s q P cx cv d1 hpc hpre hinc hq hconv hread1
      dsimp only at he
      rw [hex_bif_true _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e1 "%conv.1" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)) := by
      dsimp only [e1]; block_lk
    have hsub : lookupName e1 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      have hh : lookupName e1 "%sub" = some (.int 32 (cx + cv)) := by
        dsimp only [e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffd0#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat = BitVec.ofNat 32 v1 := by
      have hc := hex_contrib_b1 (BitVec.ofNat 8 d1.toNat) hb1
      rw [hx1] at hc
      rw [hx1, hv]
      exact hc
    refine ⟨1, e1, s1, "for.inc", 0xffffffd0#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s1] using hmem, rfl, rfl, by decide, ?_, ?_, hconv', hsub, hcontr'⟩, ?_⟩
    · dsimp only [e1]; block_lk
    · dsimp only [e1]; block_lk
    · intro k
      simpa [Nat.add_comm] using hex_runFuel_jump_succ hstep k
  · -- for.inc -> if.else.1 -> for.inc.1, constant -87
    let e1 : Env := cells [("%or.cond.1", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
                           ("%5", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
                           ("%conv.1", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
                           ("%4", .int 8 (BitVec.ofNat 8 d1.toNat)),
                           ("%arrayidx.1", .ptr (q + 1)),
                           ("%sub", .int 32 (cx + cv)),
                           ("%.sink", .int 32 cx)] env
    let s1 : State := { s with pc := "if.else.1", pre := some "for.inc" }
    have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc env s q P cx cv d1 hpc hpre hinc hq hconv hread1
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else.1" := rfl
    have hd1' : lookupName e1 "%4" = some (.int 8 (BitVec.ofNat 8 d1.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37.1", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d1.toNat + 0x9f#8) 0x06#8)),
                           ("%6", .int 8 (BitVec.ofNat 8 d1.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "for.inc.1", pre := some "if.else.1" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else.1" "%4" "%6" "%or.cond37.1"
        (BitVec.ofNat 8 d1.toNat) 0x9f#8 0x06#8 "for.inc.1" "if.else17.1"
        hpc1 hd1' flatHex4_findBlock_if_else_1
      dsimp only at he
      rw [hex_bif_true _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e2 "%conv.1" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)) := by
      dsimp only [e2, e1]; block_lk
    have hsub : lookupName e2 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      have hh : lookupName e2 "%sub" = some (.int 32 (cx + cv)) := by
        dsimp only [e2, e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffa9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat = BitVec.ofNat 32 v1 := by
      have hc := hex_contrib_b2 (BitVec.ofNat 8 d1.toNat) hb2
      rw [hx1] at hc
      rw [hx1, hv]
      exact hc
    refine ⟨2, e2, s2, "if.else.1", 0xffffffa9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s2, s1] using hmem, rfl, rfl, by decide, ?_, ?_, hconv', hsub, hcontr'⟩, ?_⟩
    · dsimp only [e2, e1]; block_lk
    · dsimp only [e2, e1]; block_lk
    · intro k
      exact hex_runFuel_jumps2 hstep1 hstep2 k
  · -- for.inc -> if.else.1 -> if.else17.1 -> for.inc.1, constant -55
    let e1 : Env := cells [("%or.cond.1", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
                           ("%5", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
                           ("%conv.1", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
                           ("%4", .int 8 (BitVec.ofNat 8 d1.toNat)),
                           ("%arrayidx.1", .ptr (q + 1)),
                           ("%sub", .int 32 (cx + cv)),
                           ("%.sink", .int 32 cx)] env
    let s1 : State := { s with pc := "if.else.1", pre := some "for.inc" }
    have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc env s q P cx cv d1 hpc hpre hinc hq hconv hread1
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else.1" := rfl
    have hd1' : lookupName e1 "%4" = some (.int 8 (BitVec.ofNat 8 d1.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37.1", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d1.toNat + 0x9f#8) 0x06#8)),
                           ("%6", .int 8 (BitVec.ofNat 8 d1.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "if.else17.1", pre := some "if.else.1" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else.1" "%4" "%6" "%or.cond37.1"
        (BitVec.ofNat 8 d1.toNat) 0x9f#8 0x06#8 "for.inc.1" "if.else17.1"
        hpc1 hd1' flatHex4_findBlock_if_else_1
      dsimp only at he
      rw [hex_bif_false _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hpc2 : s2.pc = "if.else17.1" := rfl
    have hd2 : lookupName e2 "%4" = some (.int 8 (BitVec.ofNat 8 d1.toNat)) := by
      dsimp only [e2, e1]; block_lk
    let e3 : Env := cells [("%or.cond38.1", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d1.toNat + 0xbf#8) 0x06#8)),
                           ("%7", .int 8 (BitVec.ofNat 8 d1.toNat + 0xbf#8))] e2
    let s3 : State := { s2 with pc := "for.inc.1", pre := some "if.else17.1" }
    have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
      have he := hex_test_block e2 s2 "if.else17.1" "%4" "%7" "%or.cond38.1"
        (BitVec.ofNat 8 d1.toNat) 0xbf#8 0x06#8 "for.inc.1" "cleanup35"
        hpc2 hd2 flatHex4_findBlock_if_else17_1
      dsimp only at he
      rw [hex_bif_true _ _ _ hb3] at he
      dsimp only [e3, s3, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e3 "%conv.1" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hsub : lookupName e3 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      have hh : lookupName e3 "%sub" = some (.int 32 (cx + cv)) := by
        dsimp only [e3, e2, e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffc9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat = BitVec.ofNat 32 v1 := by
      have hc := hex_contrib_b3 (BitVec.ofNat 8 d1.toNat) hb3
      rw [hx1] at hc
      rw [hx1, hv]
      exact hc
    refine ⟨3, e3, s3, "if.else17.1", 0xffffffc9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s3, s2, s1] using hmem, rfl, rfl, by decide, ?_, ?_, hconv', hsub, hcontr'⟩, ?_⟩
    · dsimp only [e3, e2, e1]; block_lk
    · dsimp only [e3, e2, e1]; block_lk
    · intro k
      exact hex_runFuel_jumps3 hstep1 hstep2 hstep3 k



private theorem hex_fail2 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 : Nat) (d2 : UInt8)
    (h : HForinc1 mem env s q out P cx cv v0 v1)
    (hd2 : hexDigit d2 = none)
    (hread2 : readBytes s.mem (q + 2) 1 = some [d2]) :
    runFuel flatValidateCalls 4 flatHex4Body (stateAt env s) =
      some (.ret (some (.int 32 0)) mem) := by
  obtain ⟨hmem, hpc, hpre, hinc, hq, hout, hconv, hsub, hcontr⟩ := h
  obtain ⟨ht1, ht2, ht3⟩ :=
    hex_digit_none_tests (BitVec.ofNat 8 d2.toNat) (by rwa [ofBitVec_ofNat])
  let e1 : Env := cells [("%or.cond.2", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
                         ("%9", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
                         ("%conv.2", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
                         ("%8", .int 8 (BitVec.ofNat 8 d2.toNat)),
                         ("%arrayidx.2", .ptr (q + 2)),
                         ("%sub.1", .int 32 (cx + cv)),
                         ("%.sink60", .int 32 cx)] env
  let s1 : State := { s with pc := "if.else.2", pre := some "for.inc.1" }
  have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
    have he := hex_forinc1 env s q P cx cv d2 hpc hpre hinc hq hconv hread2
    dsimp only at he
    rw [hex_bif_false _ _ _ ht1] at he
    dsimp only [e1, s1, stateAt] at he ⊢
    exact he
  have hpc1 : s1.pc = "if.else.2" := rfl
  have hd1' : lookupName e1 "%8" = some (.int 8 (BitVec.ofNat 8 d2.toNat)) := by
    dsimp only [e1]; block_lk
  let e2 : Env := cells [("%or.cond37.2", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d2.toNat + 0x9f#8) 0x06#8)),
                         ("%10", .int 8 (BitVec.ofNat 8 d2.toNat + 0x9f#8))] e1
  let s2 : State := { s1 with pc := "if.else17.2", pre := some "if.else.2" }
  have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
    have he := hex_test_block e1 s1 "if.else.2" "%8" "%10" "%or.cond37.2"
      (BitVec.ofNat 8 d2.toNat) 0x9f#8 0x06#8 "for.inc.2" "if.else17.2"
      hpc1 hd1' flatHex4_findBlock_if_else_2
    dsimp only at he
    rw [hex_bif_false _ _ _ ht2] at he
    dsimp only [e2, s2, stateAt] at he ⊢
    exact he
  have hpc2 : s2.pc = "if.else17.2" := rfl
  have hd2' : lookupName e2 "%8" = some (.int 8 (BitVec.ofNat 8 d2.toNat)) := by
    dsimp only [e2, e1]; block_lk
  let e3 : Env := cells [("%or.cond38.2", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d2.toNat + 0xbf#8) 0x06#8)),
                         ("%11", .int 8 (BitVec.ofNat 8 d2.toNat + 0xbf#8))] e2
  let s3 : State := { s2 with pc := "cleanup35", pre := some "if.else17.2" }
  have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
    have he := hex_test_block e2 s2 "if.else17.2" "%8" "%11" "%or.cond38.2"
      (BitVec.ofNat 8 d2.toNat) 0xbf#8 0x06#8 "for.inc.2" "cleanup35"
      hpc2 hd2' flatHex4_findBlock_if_else17_2
    dsimp only at he
    rw [hex_bif_false _ _ _ ht3] at he
    dsimp only [e3, s3, stateAt] at he ⊢
    exact he
  have hpc3 : s3.pc = "cleanup35" := rfl
  have hpre3 : s3.pre = some "if.else17.2" := rfl
  have hinc3 : phiIncoming "if.else17.2" inCleanup35 =
      some (.imm (.int 32 0x00000000#32)) := by decide
  have hstep4 : step flatValidateCalls flatHex4Body (stateAt e3 s3) =
      .ret (some (.int 32 0x00000000#32))
        (stateAt (cells [("%retval.3", .int 32 0x00000000#32)] e3) s3) :=
    hex_cleanup35 e3 s3 "if.else17.2" 0x00000000#32 hpc3 hpre3 hinc3
  have hz : (0x00000000#32 : BitVec 32) = 0 := rfl
  have hrun := hex_runFuel_ret4 hstep1 hstep2 hstep3 hstep4
  simpa only [stateAt, s3, s2, s1, hmem, hz] using hrun

private theorem hex_advance1 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 : Nat) (d2 : UInt8) (v2 : Nat)
    (h : HForinc1 mem env s q out P cx cv v0 v1)
    (hd2 : hexDigit d2 = some v2)
    (hread2 : readBytes s.mem (q + 2) 1 = some [d2]) :
    ∃ (n : Nat) (env' : Env) (s' : State) (P' : String) (cx' cv' : BitVec 32),
      n ≤ 3 ∧ HForinc2 mem env' s' q out P' cx' cv' v0 v1 v2 ∧
      (∀ k, runFuel flatValidateCalls (n + k) flatHex4Body (stateAt env s) =
        runFuel flatValidateCalls k flatHex4Body (stateAt env' s')) := by
  obtain ⟨hmem, hpc, hpre, hinc, hq, hout, hconv, hsub, hcontr⟩ := h
  have hx2 : (BitVec.ofNat 8 d2.toNat).toNat = d2.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa using d2.toBitVec.isLt)
  rcases hex_digit_tests_some d2 v2 hd2 with ⟨hb1, hv⟩ | ⟨hb1, hb2, hv⟩ | ⟨hb1, hb2, hb3, hv⟩
  · -- for.inc.1 -> for.inc.2, constant -48
    let e1 : Env := cells [("%or.cond.2", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
                           ("%9", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
                           ("%conv.2", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
                           ("%8", .int 8 (BitVec.ofNat 8 d2.toNat)),
                           ("%arrayidx.2", .ptr (q + 2)),
                           ("%sub.1", .int 32 (cx + cv)),
                           ("%.sink60", .int 32 cx)] env
    let s1 : State := { s with pc := "for.inc.2", pre := some "for.inc.1" }
    have hstep : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc1 env s q P cx cv d2 hpc hpre hinc hq hconv hread2
      dsimp only at he
      rw [hex_bif_true _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e1 "%conv.2" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) := by
      dsimp only [e1]; block_lk
    have hsub0 : lookupName e1 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      dsimp only [e1]; block_lk
    have hsub1 : lookupName e1 "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) := by
      have hh : lookupName e1 "%sub.1" = some (.int 32 (cx + cv)) := by
        dsimp only [e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffd0#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat = BitVec.ofNat 32 v2 := by
      have hc := hex_contrib_b1 (BitVec.ofNat 8 d2.toNat) hb1
      rw [hx2] at hc
      rw [hx2, hv]
      exact hc
    refine ⟨1, e1, s1, "for.inc.1", 0xffffffd0#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s1] using hmem, rfl, rfl, by decide, ?_, ?_, hconv', hsub0, hsub1, hcontr'⟩, ?_⟩
    · dsimp only [e1]; block_lk
    · dsimp only [e1]; block_lk
    · intro k
      simpa [Nat.add_comm] using hex_runFuel_jump_succ hstep k
  · -- for.inc.1 -> if.else.2 -> for.inc.2, constant -87
    let e1 : Env := cells [("%or.cond.2", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
                           ("%9", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
                           ("%conv.2", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
                           ("%8", .int 8 (BitVec.ofNat 8 d2.toNat)),
                           ("%arrayidx.2", .ptr (q + 2)),
                           ("%sub.1", .int 32 (cx + cv)),
                           ("%.sink60", .int 32 cx)] env
    let s1 : State := { s with pc := "if.else.2", pre := some "for.inc.1" }
    have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc1 env s q P cx cv d2 hpc hpre hinc hq hconv hread2
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else.2" := rfl
    have hd1' : lookupName e1 "%8" = some (.int 8 (BitVec.ofNat 8 d2.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37.2", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d2.toNat + 0x9f#8) 0x06#8)),
                           ("%10", .int 8 (BitVec.ofNat 8 d2.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "for.inc.2", pre := some "if.else.2" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else.2" "%8" "%10" "%or.cond37.2"
        (BitVec.ofNat 8 d2.toNat) 0x9f#8 0x06#8 "for.inc.2" "if.else17.2"
        hpc1 hd1' flatHex4_findBlock_if_else_2
      dsimp only at he
      rw [hex_bif_true _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e2 "%conv.2" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) := by
      dsimp only [e2, e1]; block_lk
    have hsub0 : lookupName e2 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      dsimp only [e2, e1]; block_lk
    have hsub1 : lookupName e2 "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) := by
      have hh : lookupName e2 "%sub.1" = some (.int 32 (cx + cv)) := by
        dsimp only [e2, e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffa9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat = BitVec.ofNat 32 v2 := by
      have hc := hex_contrib_b2 (BitVec.ofNat 8 d2.toNat) hb2
      rw [hx2] at hc
      rw [hx2, hv]
      exact hc
    refine ⟨2, e2, s2, "if.else.2", 0xffffffa9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s2, s1] using hmem, rfl, rfl, by decide, ?_, ?_, hconv', hsub0, hsub1, hcontr'⟩, ?_⟩
    · dsimp only [e2, e1]; block_lk
    · dsimp only [e2, e1]; block_lk
    · intro k
      exact hex_runFuel_jumps2 hstep1 hstep2 k
  · -- for.inc.1 -> if.else.2 -> if.else17.2 -> for.inc.2, constant -55
    let e1 : Env := cells [("%or.cond.2", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
                           ("%9", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
                           ("%conv.2", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
                           ("%8", .int 8 (BitVec.ofNat 8 d2.toNat)),
                           ("%arrayidx.2", .ptr (q + 2)),
                           ("%sub.1", .int 32 (cx + cv)),
                           ("%.sink60", .int 32 cx)] env
    let s1 : State := { s with pc := "if.else.2", pre := some "for.inc.1" }
    have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc1 env s q P cx cv d2 hpc hpre hinc hq hconv hread2
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else.2" := rfl
    have hd1' : lookupName e1 "%8" = some (.int 8 (BitVec.ofNat 8 d2.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37.2", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d2.toNat + 0x9f#8) 0x06#8)),
                           ("%10", .int 8 (BitVec.ofNat 8 d2.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "if.else17.2", pre := some "if.else.2" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else.2" "%8" "%10" "%or.cond37.2"
        (BitVec.ofNat 8 d2.toNat) 0x9f#8 0x06#8 "for.inc.2" "if.else17.2"
        hpc1 hd1' flatHex4_findBlock_if_else_2
      dsimp only at he
      rw [hex_bif_false _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hpc2 : s2.pc = "if.else17.2" := rfl
    have hd2' : lookupName e2 "%8" = some (.int 8 (BitVec.ofNat 8 d2.toNat)) := by
      dsimp only [e2, e1]; block_lk
    let e3 : Env := cells [("%or.cond38.2", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d2.toNat + 0xbf#8) 0x06#8)),
                           ("%11", .int 8 (BitVec.ofNat 8 d2.toNat + 0xbf#8))] e2
    let s3 : State := { s2 with pc := "for.inc.2", pre := some "if.else17.2" }
    have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
      have he := hex_test_block e2 s2 "if.else17.2" "%8" "%11" "%or.cond38.2"
        (BitVec.ofNat 8 d2.toNat) 0xbf#8 0x06#8 "for.inc.2" "cleanup35"
        hpc2 hd2' flatHex4_findBlock_if_else17_2
      dsimp only at he
      rw [hex_bif_true _ _ _ hb3] at he
      dsimp only [e3, s3, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e3 "%conv.2" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hsub0 : lookupName e3 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hsub1 : lookupName e3 "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) := by
      have hh : lookupName e3 "%sub.1" = some (.int 32 (cx + cv)) := by
        dsimp only [e3, e2, e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffc9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat = BitVec.ofNat 32 v2 := by
      have hc := hex_contrib_b3 (BitVec.ofNat 8 d2.toNat) hb3
      rw [hx2] at hc
      rw [hx2, hv]
      exact hc
    refine ⟨3, e3, s3, "if.else17.2", 0xffffffc9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s3, s2, s1] using hmem, rfl, rfl, by decide, ?_, ?_, hconv', hsub0, hsub1, hcontr'⟩, ?_⟩
    · dsimp only [e3, e2, e1]; block_lk
    · dsimp only [e3, e2, e1]; block_lk
    · intro k
      exact hex_runFuel_jumps3 hstep1 hstep2 hstep3 k



private theorem hex_fail3 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 v2 : Nat) (d3 : UInt8)
    (h : HForinc2 mem env s q out P cx cv v0 v1 v2)
    (hd3 : hexDigit d3 = none)
    (hread3 : readBytes s.mem (q + 3) 1 = some [d3]) :
    runFuel flatValidateCalls 4 flatHex4Body (stateAt env s) =
      some (.ret (some (.int 32 0)) mem) := by
  obtain ⟨hmem, hpc, hpre, hinc, hq, hout, hconv, hsub, hsub1, hcontr⟩ := h
  obtain ⟨ht1, ht2, ht3⟩ :=
    hex_digit_none_tests (BitVec.ofNat 8 d3.toNat) (by rwa [ofBitVec_ofNat])
  let e1 : Env := cells [("%or.cond.3", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
                         ("%15", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
                         ("%conv.3", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
                         ("%14", .int 8 (BitVec.ofNat 8 d3.toNat)),
                         ("%arrayidx.3", .ptr (q + 3)),
                         ("%or.2", .int 32 ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))),
                         ("%shl.2", .int 32 ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))),
                         ("%13", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
                         ("%12", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
                         ("%sub.2", .int 32 (cx + cv)),
                         ("%.sink61", .int 32 cx)] env
  let s1 : State := { s with pc := "if.else.3", pre := some "for.inc.2" }
  have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
    have he := hex_forinc2 env s q P cx cv (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3
      hpc hpre hinc hq hconv hsub hsub1 hread3
    dsimp only at he
    rw [hex_bif_false _ _ _ ht1] at he
    dsimp only [e1, s1, stateAt] at he ⊢
    exact he
  have hpc1 : s1.pc = "if.else.3" := rfl
  have hd1' : lookupName e1 "%14" = some (.int 8 (BitVec.ofNat 8 d3.toNat)) := by
    dsimp only [e1]; block_lk
  let e2 : Env := cells [("%or.cond37.3", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8)),
                         ("%16", .int 8 (BitVec.ofNat 8 d3.toNat + 0x9f#8))] e1
  let s2 : State := { s1 with pc := "if.else17.3", pre := some "if.else.3" }
  have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
    have he := hex_test_block e1 s1 "if.else.3" "%14" "%16" "%or.cond37.3"
      (BitVec.ofNat 8 d3.toNat) 0x9f#8 0x06#8 "for.inc.3" "if.else17.3"
      hpc1 hd1' flatHex4_findBlock_if_else_3
    dsimp only at he
    rw [hex_bif_false _ _ _ ht2] at he
    dsimp only [e2, s2, stateAt] at he ⊢
    exact he
  have hpc2 : s2.pc = "if.else17.3" := rfl
  have hd2' : lookupName e2 "%14" = some (.int 8 (BitVec.ofNat 8 d3.toNat)) := by
    dsimp only [e2, e1]; block_lk
  let e3 : Env := cells [("%or.cond38.3", .int 1 (evalICmp .ult
                         (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8)),
                         ("%17", .int 8 (BitVec.ofNat 8 d3.toNat + 0xbf#8))] e2
  let s3 : State := { s2 with pc := "cleanup35", pre := some "if.else17.3" }
  have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
    have he := hex_test_block e2 s2 "if.else17.3" "%14" "%17" "%or.cond38.3"
      (BitVec.ofNat 8 d3.toNat) 0xbf#8 0x06#8 "for.inc.3" "cleanup35"
      hpc2 hd2' flatHex4_findBlock_if_else17_3
    dsimp only at he
    rw [hex_bif_false _ _ _ ht3] at he
    dsimp only [e3, s3, stateAt] at he ⊢
    exact he
  have hpc3 : s3.pc = "cleanup35" := rfl
  have hpre3 : s3.pre = some "if.else17.3" := rfl
  have hinc3 : phiIncoming "if.else17.3" inCleanup35 =
      some (.imm (.int 32 0x00000000#32)) := by decide
  have hstep4 : step flatValidateCalls flatHex4Body (stateAt e3 s3) =
      .ret (some (.int 32 0x00000000#32))
        (stateAt (cells [("%retval.3", .int 32 0x00000000#32)] e3) s3) :=
    hex_cleanup35 e3 s3 "if.else17.3" 0x00000000#32 hpc3 hpre3 hinc3
  have hz : (0x00000000#32 : BitVec 32) = 0 := rfl
  have hrun := hex_runFuel_ret4 hstep1 hstep2 hstep3 hstep4
  simpa only [stateAt, s3, s2, s1, hmem, hz] using hrun

private theorem hex_advance2 (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 v2 : Nat) (d3 : UInt8) (v3 : Nat)
    (h : HForinc2 mem env s q out P cx cv v0 v1 v2)
    (hd3 : hexDigit d3 = some v3)
    (hread3 : readBytes s.mem (q + 3) 1 = some [d3]) :
    ∃ (n : Nat) (env' : Env) (s' : State) (P' : String) (cx' cv' : BitVec 32),
      n ≤ 3 ∧ HForinc3 mem env' s' q out P' cx' cv' v0 v1 v2 v3 ∧
      (∀ k, runFuel flatValidateCalls (n + k) flatHex4Body (stateAt env s) =
        runFuel flatValidateCalls k flatHex4Body (stateAt env' s')) := by
  obtain ⟨hmem, hpc, hpre, hinc, hq, hout, hconv, hsub, hsub1, hcontr⟩ := h
  have hx3 : (BitVec.ofNat 8 d3.toNat).toNat = d3.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa using d3.toBitVec.isLt)
  rcases hex_digit_tests_some d3 v3 hd3 with ⟨hb1, hv⟩ | ⟨hb1, hb2, hv⟩ | ⟨hb1, hb2, hb3, hv⟩
  · -- for.inc.2 -> for.inc.3, constant -48
    let e1 : Env := cells [("%or.cond.3", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
                           ("%15", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
                           ("%conv.3", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
                           ("%14", .int 8 (BitVec.ofNat 8 d3.toNat)),
                           ("%arrayidx.3", .ptr (q + 3)),
                           ("%or.2", .int 32 ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))),
                           ("%shl.2", .int 32 ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))),
                           ("%13", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
                           ("%12", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
                           ("%sub.2", .int 32 (cx + cv)),
                           ("%.sink61", .int 32 cx)] env
    let s1 : State := { s with pc := "for.inc.3", pre := some "for.inc.2" }
    have hstep : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc2 env s q P cx cv (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3
        hpc hpre hinc hq hconv hsub hsub1 hread3
      dsimp only at he
      rw [hex_bif_true _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e1 "%conv.3" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) := by
      dsimp only [e1]; block_lk
    have hout' : lookupName e1 "%out" = some (.ptr out) := by
      dsimp only [e1]; block_lk
    have hsub0 : lookupName e1 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      dsimp only [e1]; block_lk
    have hsub1' : lookupName e1 "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) := by
      dsimp only [e1]; block_lk
    have hsub2 : lookupName e1 "%sub.2" = some (.int 32 (BitVec.ofNat 32 v2)) := by
      have hh : lookupName e1 "%sub.2" = some (.int 32 (cx + cv)) := by
        dsimp only [e1]; block_lk
      simpa [hcontr] using hh
    have hor2 : lookupName e1 "%or.2" = some (.int 32
        (BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) := by
      have hh : lookupName e1 "%or.2" = some (.int 32
          ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) := by
        dsimp only [e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffd0#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat = BitVec.ofNat 32 v3 := by
      have hc := hex_contrib_b1 (BitVec.ofNat 8 d3.toNat) hb1
      rw [hx3] at hc
      rw [hx3, hv]
      exact hc
    refine ⟨1, e1, s1, "for.inc.2", 0xffffffd0#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s1] using hmem, rfl, rfl, by decide, hout', hconv', hsub0, hsub1', hsub2, hor2, hcontr'⟩, ?_⟩
    · intro k
      simpa [Nat.add_comm] using hex_runFuel_jump_succ hstep k
  · -- for.inc.2 -> if.else.3 -> for.inc.3, constant -87
    let e1 : Env := cells [("%or.cond.3", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
                           ("%15", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
                           ("%conv.3", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
                           ("%14", .int 8 (BitVec.ofNat 8 d3.toNat)),
                           ("%arrayidx.3", .ptr (q + 3)),
                           ("%or.2", .int 32 ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))),
                           ("%shl.2", .int 32 ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))),
                           ("%13", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
                           ("%12", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
                           ("%sub.2", .int 32 (cx + cv)),
                           ("%.sink61", .int 32 cx)] env
    let s1 : State := { s with pc := "if.else.3", pre := some "for.inc.2" }
    have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc2 env s q P cx cv (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3
        hpc hpre hinc hq hconv hsub hsub1 hread3
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else.3" := rfl
    have hd1' : lookupName e1 "%14" = some (.int 8 (BitVec.ofNat 8 d3.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37.3", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8)),
                           ("%16", .int 8 (BitVec.ofNat 8 d3.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "for.inc.3", pre := some "if.else.3" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else.3" "%14" "%16" "%or.cond37.3"
        (BitVec.ofNat 8 d3.toNat) 0x9f#8 0x06#8 "for.inc.3" "if.else17.3"
        hpc1 hd1' flatHex4_findBlock_if_else_3
      dsimp only at he
      rw [hex_bif_true _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e2 "%conv.3" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) := by
      dsimp only [e2, e1]; block_lk
    have hout' : lookupName e2 "%out" = some (.ptr out) := by
      dsimp only [e2, e1]; block_lk
    have hsub0 : lookupName e2 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      dsimp only [e2, e1]; block_lk
    have hsub1' : lookupName e2 "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) := by
      dsimp only [e2, e1]; block_lk
    have hsub2 : lookupName e2 "%sub.2" = some (.int 32 (BitVec.ofNat 32 v2)) := by
      have hh : lookupName e2 "%sub.2" = some (.int 32 (cx + cv)) := by
        dsimp only [e2, e1]; block_lk
      simpa [hcontr] using hh
    have hor2 : lookupName e2 "%or.2" = some (.int 32
        (BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) := by
      have hh : lookupName e2 "%or.2" = some (.int 32
          ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) := by
        dsimp only [e2, e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffa9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat = BitVec.ofNat 32 v3 := by
      have hc := hex_contrib_b2 (BitVec.ofNat 8 d3.toNat) hb2
      rw [hx3] at hc
      rw [hx3, hv]
      exact hc
    refine ⟨2, e2, s2, "if.else.3", 0xffffffa9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s2, s1] using hmem, rfl, rfl, by decide, hout', hconv', hsub0, hsub1', hsub2, hor2, hcontr'⟩, ?_⟩
    · intro k
      exact hex_runFuel_jumps2 hstep1 hstep2 k
  · -- for.inc.2 -> if.else.3 -> if.else17.3 -> for.inc.3, constant -55
    let e1 : Env := cells [("%or.cond.3", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
                           ("%15", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
                           ("%conv.3", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
                           ("%14", .int 8 (BitVec.ofNat 8 d3.toNat)),
                           ("%arrayidx.3", .ptr (q + 3)),
                           ("%or.2", .int 32 ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))),
                           ("%shl.2", .int 32 ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))),
                           ("%13", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
                           ("%12", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
                           ("%sub.2", .int 32 (cx + cv)),
                           ("%.sink61", .int 32 cx)] env
    let s1 : State := { s with pc := "if.else.3", pre := some "for.inc.2" }
    have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
      have he := hex_forinc2 env s q P cx cv (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3
        hpc hpre hinc hq hconv hsub hsub1 hread3
      dsimp only at he
      rw [hex_bif_false _ _ _ hb1] at he
      dsimp only [e1, s1, stateAt] at he ⊢
      exact he
    have hpc1 : s1.pc = "if.else.3" := rfl
    have hd1' : lookupName e1 "%14" = some (.int 8 (BitVec.ofNat 8 d3.toNat)) := by
      dsimp only [e1]; block_lk
    let e2 : Env := cells [("%or.cond37.3", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8)),
                           ("%16", .int 8 (BitVec.ofNat 8 d3.toNat + 0x9f#8))] e1
    let s2 : State := { s1 with pc := "if.else17.3", pre := some "if.else.3" }
    have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) = .jump (stateAt e2 s2) := by
      have he := hex_test_block e1 s1 "if.else.3" "%14" "%16" "%or.cond37.3"
        (BitVec.ofNat 8 d3.toNat) 0x9f#8 0x06#8 "for.inc.3" "if.else17.3"
        hpc1 hd1' flatHex4_findBlock_if_else_3
      dsimp only at he
      rw [hex_bif_false _ _ _ hb2] at he
      dsimp only [e2, s2, stateAt] at he ⊢
      exact he
    have hpc2 : s2.pc = "if.else17.3" := rfl
    have hd2' : lookupName e2 "%14" = some (.int 8 (BitVec.ofNat 8 d3.toNat)) := by
      dsimp only [e2, e1]; block_lk
    let e3 : Env := cells [("%or.cond38.3", .int 1 (evalICmp .ult
                           (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8)),
                           ("%17", .int 8 (BitVec.ofNat 8 d3.toNat + 0xbf#8))] e2
    let s3 : State := { s2 with pc := "for.inc.3", pre := some "if.else17.3" }
    have hstep3 : step flatValidateCalls flatHex4Body (stateAt e2 s2) = .jump (stateAt e3 s3) := by
      have he := hex_test_block e2 s2 "if.else17.3" "%14" "%17" "%or.cond38.3"
        (BitVec.ofNat 8 d3.toNat) 0xbf#8 0x06#8 "for.inc.3" "cleanup35"
        hpc2 hd2' flatHex4_findBlock_if_else17_3
      dsimp only at he
      rw [hex_bif_true _ _ _ hb3] at he
      dsimp only [e3, s3, stateAt] at he ⊢
      exact he
    have hconv' : lookupName e3 "%conv.3" =
        some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hout' : lookupName e3 "%out" = some (.ptr out) := by
      dsimp only [e3, e2, e1]; block_lk
    have hsub0 : lookupName e3 "%sub" = some (.int 32 (BitVec.ofNat 32 v0)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hsub1' : lookupName e3 "%sub.1" = some (.int 32 (BitVec.ofNat 32 v1)) := by
      dsimp only [e3, e2, e1]; block_lk
    have hsub2 : lookupName e3 "%sub.2" = some (.int 32 (BitVec.ofNat 32 v2)) := by
      have hh : lookupName e3 "%sub.2" = some (.int 32 (cx + cv)) := by
        dsimp only [e3, e2, e1]; block_lk
      simpa [hcontr] using hh
    have hor2 : lookupName e3 "%or.2" = some (.int 32
        (BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) := by
      have hh : lookupName e3 "%or.2" = some (.int 32
          ((cx + cv) ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4)))) := by
        dsimp only [e3, e2, e1]; block_lk
      simpa [hcontr] using hh
    have hcontr' : (0xffffffc9#32 : BitVec 32) +
        BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat = BitVec.ofNat 32 v3 := by
      have hc := hex_contrib_b3 (BitVec.ofNat 8 d3.toNat) hb3
      rw [hx3] at hc
      rw [hx3, hv]
      exact hc
    refine ⟨3, e3, s3, "if.else17.3", 0xffffffc9#32,
      (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat), ?_⟩
    refine ⟨by decide, ?_⟩
    refine ⟨⟨by simpa only [s3, s2, s1] using hmem, rfl, rfl, by decide, hout', hconv', hsub0, hsub1', hsub2, hor2, hcontr'⟩, ?_⟩
    · intro k
      exact hex_runFuel_jumps3 hstep1 hstep2 hstep3 k

private theorem hex_finish (mem : Mem) (env : Env) (s : State) (q out : Nat) (P : String)
    (cx cv : BitVec 32) (v0 v1 v2 v3 : Nat)
    (h : HForinc3 mem env s q out P cx cv v0 v1 v2 v3)
    (hv0 : v0 < 16) (hv1 : v1 < 16) (hv2 : v2 < 16) (hv3 : v3 < 16) :
    runFuel flatValidateCalls 2 flatHex4Body (stateAt env s) =
      some (.ret (some (.int 32 1))
        (writeBytes mem out (wordBytes 4 (4096 * v0 + 256 * v1 + 16 * v2 + v3)))) := by
  obtain ⟨hmem, hpc, hpre, hinc, hout, hconv, hsub, hsub1, hsub2, hor2, hcontr⟩ := h
  let o2 : BitVec 32 := BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))
  let e1 : Env := cells [("%or.3", .int 32
                         ((cx + cv) ||| (o2 <<< 4))),
                         ("%shl.3", .int 32 (o2 <<< 4)),
                         ("%sub.3", .int 32 (cx + cv)),
                         ("%.sink62", .int 32 cx)] env
  let m1 : Mem := writeBytes s.mem out (natToBytes ((cx + cv) ||| (o2 <<< 4)).toNat 4)
  let s1 : State := { s with pc := "cleanup35", pre := some "for.inc.3", mem := m1 }
  have hstep1 : step flatValidateCalls flatHex4Body (stateAt env s) = .jump (stateAt e1 s1) := by
    have he := hex_forinc3 env s out P cx cv o2 hpc hpre hinc hconv hor2 hout
    dsimp only at he
    dsimp only [e1, s1, stateAt] at he ⊢
    exact he
  have hpc1 : s1.pc = "cleanup35" := rfl
  have hpre1 : s1.pre = some "for.inc.3" := rfl
  have hinc1 : phiIncoming "for.inc.3" inCleanup35 =
      some (.imm (.int 32 0x00000001#32)) := by decide
  have hstep2 : step flatValidateCalls flatHex4Body (stateAt e1 s1) =
      .ret (some (.int 32 0x00000001#32))
        (stateAt (cells [("%retval.3", .int 32 0x00000001#32)] e1) s1) :=
    hex_cleanup35 e1 s1 "for.inc.3" 0x00000001#32 hpc1 hpre1 hinc1
  have hrun := hex_runFuel_ret2 hstep1 hstep2
  -- the stored word
  have hz1 : (0x00000001#32 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  have h0t : (BitVec.ofNat 32 v0).toNat < 16 := by
    rw [hex_ofNat32_toNat v0 (by omega)]; exact hv0
  have h1t : (BitVec.ofNat 32 v1).toNat < 16 := by
    rw [hex_ofNat32_toNat v1 (by omega)]; exact hv1
  have h2t : (BitVec.ofNat 32 v2).toNat < 16 := by
    rw [hex_ofNat32_toNat v2 (by omega)]; exact hv2
  have h3t : (BitVec.ofNat 32 v3).toNat < 16 := by
    rw [hex_ofNat32_toNat v3 (by omega)]; exact hv3
  have hpack := pack_hex4 (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1)
    (BitVec.ofNat 32 v2) (BitVec.ofNat 32 v3) h0t h1t h2t h3t
  rw [hex_ofNat32_toNat v0 (by omega), hex_ofNat32_toNat v1 (by omega),
    hex_ofNat32_toNat v2 (by omega), hex_ofNat32_toNat v3 (by omega)] at hpack
  have hor : (BitVec.ofNat 32 v3 ||| ((BitVec.ofNat 32 v2 ||| ((BitVec.ofNat 32 v0 <<< 8) ||| (BitVec.ofNat 32 v1 <<< 4))) <<< 4)).toNat =
      4096 * v0 + 256 * v1 + 16 * v2 + v3 := hpack
  have hm1eq : m1 = writeBytes mem out (wordBytes 4 (4096 * v0 + 256 * v1 + 16 * v2 + v3)) := by
    dsimp only [m1, wordBytes, o2]
    rw [hcontr, hor, hmem]
  dsimp only [stateAt, s1] at hrun
  rw [hm1eq] at hrun
  exact hrun



private theorem hexDigit_lt_16 (d : UInt8) (v : Nat) (h : hexDigit d = some v) : v < 16 := by
  unfold hexDigit at h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    rw [← h]
    have h1 : 48 ≤ d.toNat := UInt8.le_iff_toNat_le.mp hb.1
    have h2 : d.toNat ≤ 57 := UInt8.le_iff_toNat_le.mp hb.2
    omega
  · split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      rw [← h]
      have h1 : 65 ≤ d.toNat := UInt8.le_iff_toNat_le.mp hb.1
      have h2 : d.toNat ≤ 70 := UInt8.le_iff_toNat_le.mp hb.2
      omega
    · split at h
      · rename_i hb
        simp only [Option.some.injEq] at h
        rw [← h]
        have h1 : 97 ≤ d.toNat := UInt8.le_iff_toNat_le.mp hb.1
        have h2 : d.toNat ≤ 102 := UInt8.le_iff_toNat_le.mp hb.2
        omega
      · simp at h

theorem flatHex4_refines_proof : flatHex4_refines := by
  intro mem next q out ds hread
  have hlen : ds.length = 4 := hex_readBytes_length hread
  obtain ⟨d0, d1, d2, d3, rfl⟩ : ∃ a b c d, ds = [a, b, c, d] := by
    cases ds with
    | nil => simp at hlen
    | cons a ds1 =>
      cases ds1 with
      | nil => simp at hlen
      | cons b ds2 =>
        cases ds2 with
        | nil => simp at hlen
        | cons c ds3 =>
          cases ds3 with
          | nil => simp at hlen
          | cons d ds4 =>
            cases ds4 with
            | nil => exact ⟨a, b, c, d, rfl⟩
            | cons e es => simp at hlen
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hex_read_at hread
  let st0 : State := stagedState flatHex4Body [.ptr q, .ptr out] mem next
  by_cases h0 : hexDigit d0 = none
  · -- digit 0 refuses
    obtain ⟨M', hrun, hM⟩ := hex_run_fail0 mem next q out d0 d1 d2 d3 hread h0
    refine ⟨.int 32 0, M', hrun, ?_, ?_⟩
    · rw [hex4_four_none d0 d1 d2 d3 (Or.inl h0)]
      rfl
    · rw [hex4_four_none d0 d1 d2 d3 (Or.inl h0)]
      exact hM
  · obtain ⟨v0, hv0⟩ : ∃ v, hexDigit d0 = some v := by
      cases h : hexDigit d0 with
      | none => exact absurd h h0
      | some v => exact ⟨v, rfl⟩
    obtain ⟨n0, env0, s0, P0, cx0, cv0, hn0, hH0, hrun0⟩ :=
      hex_entry_some mem next q out d0 v0 hv0 hr0
    have hm0 : s0.mem = mem := hH0.1
    by_cases h1 : hexDigit d1 = none
    · -- digit 1 refuses
      have hf1 := hex_fail1 mem env0 s0 q out P0 cx0 cv0 v0 d1 hH0 h1 (by rwa [hm0])
      refine ⟨.int 32 0, mem, ?_, ?_, ?_⟩
      · have hc : runFuel flatValidateCalls (n0 + 4) flatHex4Body st0 =
            some (.ret (some (.int 32 0)) mem) := by
          rw [hrun0 (k := 4)]; exact hf1
        exact runFuel_mono_le (by omega) hc
      · rw [hex4_four_none d0 d1 d2 d3 (Or.inr (Or.inl h1))]
        rfl
      · rw [hex4_four_none d0 d1 d2 d3 (Or.inr (Or.inl h1))]
    · obtain ⟨v1, hv1⟩ : ∃ v, hexDigit d1 = some v := by
        cases h : hexDigit d1 with
        | none => exact absurd h h1
        | some v => exact ⟨v, rfl⟩
      obtain ⟨n1, env1, s1, P1, cx1, cv1, hn1, hH1, hrun1⟩ :=
        hex_advance0 mem env0 s0 q out P0 cx0 cv0 v0 d1 v1 hH0 hv1 (by rwa [hm0])
      have hm1 : s1.mem = mem := hH1.1
      by_cases h2 : hexDigit d2 = none
      · -- digit 2 refuses
        have hf2 := hex_fail2 mem env1 s1 q out P1 cx1 cv1 v0 v1 d2 hH1 h2 (by rwa [hm1])
        refine ⟨.int 32 0, mem, ?_, ?_, ?_⟩
        · have hc : runFuel flatValidateCalls (n0 + (n1 + 4)) flatHex4Body st0 =
              some (.ret (some (.int 32 0)) mem) := by
            rw [hrun0 (k := n1 + 4), hrun1 (k := 4)]
            exact hf2
          exact runFuel_mono_le (by omega) hc
        · rw [hex4_four_none d0 d1 d2 d3 (Or.inr (Or.inr (Or.inl h2)))]
          rfl
        · rw [hex4_four_none d0 d1 d2 d3 (Or.inr (Or.inr (Or.inl h2)))]
      · obtain ⟨v2, hv2⟩ : ∃ v, hexDigit d2 = some v := by
          cases h : hexDigit d2 with
          | none => exact absurd h h2
          | some v => exact ⟨v, rfl⟩
        obtain ⟨n2, env2, s2, P2, cx2, cv2, hn2, hH2, hrun2⟩ :=
          hex_advance1 mem env1 s1 q out P1 cx1 cv1 v0 v1 d2 v2 hH1 hv2 (by rwa [hm1])
        have hm2 : s2.mem = mem := hH2.1
        by_cases h3 : hexDigit d3 = none
        · -- digit 3 refuses
          have hf3 := hex_fail3 mem env2 s2 q out P2 cx2 cv2 v0 v1 v2 d3 hH2 h3 (by rwa [hm2])
          refine ⟨.int 32 0, mem, ?_, ?_, ?_⟩
          · have hc : runFuel flatValidateCalls (n0 + (n1 + (n2 + 4))) flatHex4Body st0 =
                some (.ret (some (.int 32 0)) mem) := by
              rw [hrun0 (k := n1 + (n2 + 4)), hrun1 (k := n2 + 4), hrun2 (k := 4)]
              exact hf3
            exact runFuel_mono_le (by omega) hc
          · rw [hex4_four_none d0 d1 d2 d3 (Or.inr (Or.inr (Or.inr h3)))]
            rfl
          · rw [hex4_four_none d0 d1 d2 d3 (Or.inr (Or.inr (Or.inr h3)))]
        · obtain ⟨v3, hv3⟩ : ∃ v, hexDigit d3 = some v := by
            cases h : hexDigit d3 with
            | none => exact absurd h h3
            | some v => exact ⟨v, rfl⟩
          obtain ⟨n3, env3, s3, P3, cx3, cv3, hn3, hH3, hrun3⟩ :=
            hex_advance2 mem env2 s2 q out P2 cx2 cv2 v0 v1 v2 d3 v3 hH2 hv3 (by rwa [hm2])
          have hfin := hex_finish mem env3 s3 q out P3 cx3 cv3 v0 v1 v2 v3 hH3
            (hexDigit_lt_16 d0 v0 hv0) (hexDigit_lt_16 d1 v1 hv1)
            (hexDigit_lt_16 d2 v2 hv2) (hexDigit_lt_16 d3 v3 hv3)
          refine ⟨.int 32 1,
            writeBytes mem out (wordBytes 4 (4096 * v0 + 256 * v1 + 16 * v2 + v3)), ?_, ?_, ?_⟩
          · have hc : runFuel flatValidateCalls (n0 + (n1 + (n2 + (n3 + 2)))) flatHex4Body st0 =
                some (.ret (some (.int 32 1))
                  (writeBytes mem out (wordBytes 4 (4096 * v0 + 256 * v1 + 16 * v2 + v3)))) := by
              rw [hrun0 (k := n1 + (n2 + (n3 + 2))), hrun1 (k := n2 + (n3 + 2)),
                hrun2 (k := n3 + 2), hrun3 (k := 2)]
              exact hfin
            exact runFuel_mono_le (by omega) hc
          · rw [hex4_four_some d0 d1 d2 d3 v0 v1 v2 v3 hv0 hv1 hv2 hv3]
            rfl
          · rw [hex4_four_some d0 d1 d2 d3 v0 v1 v2 v3 hv0 hv1 hv2 hv3]
            congr 1
            congr 1
            congr 1
            omega

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatHex4_refines_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatHex4_refines_proof

/-! ### The control exit: `if.end`'s true edge, the sink and the cleanup

A control byte leaves `if.end` by its true edge (`%cmp5 = 1`) into
`cleanup134.sink.split`; the sink selects the reason word `9` and the cursor
`%inc = k+1` and writes `%reason` and `%conv = q` at `%off`; `cleanup134` stores
the cursor at `%xj` and returns zero.  `n8u_ifEnd_control_step` is the true case
of the existing `n8_ifEnd_step`; that lemma is the false case and is unchanged. -/

private theorem n8u_sink_split_step (env : Env) (s : State) (P : String)
    (rw : BitVec 32) (op : Operand) {cur : BitVec 64} {q reason off : Nat}
    (hpc : s.pc = "cleanup134.sink.split")
    (hpre : s.pre = some P)
    (hincR : phiIncoming P
      [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
       ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
       ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
       ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
       ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))]
      = some (.imm (.int 32 rw)))
    (hincC : phiIncoming P
      [("if.end95.thread232", (Operand.reg "%inc")),
       ("if.end", (Operand.reg "%inc")),
       ("lor.lhs.false", (Operand.reg "%inc")),
       ("if.end8", (Operand.reg "%inc")),
       ("lor.lhs.false47", (Operand.reg "%inc")),
       ("if.else17.3.i", (Operand.reg "%inc")),
       ("if.else17.2.i", (Operand.reg "%inc")),
       ("if.else17.1.i", (Operand.reg "%inc")),
       ("if.else17.i", (Operand.reg "%inc")),
       ("if.then61", (Operand.reg "%inc")),
       ("land.lhs.true65", (Operand.reg "%inc")),
       ("land.lhs.true71", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc")),
       ("if.end106", (Operand.reg "%k.3")),
       ("LeafBlock", (Operand.reg "%inc")),
       ("LeafBlock1", (Operand.reg "%inc")),
       ("LeafBlock3", (Operand.reg "%inc")),
       ("LeafBlock5", (Operand.reg "%inc")),
       ("LeafBlock11", (Operand.reg "%inc")),
       ("LeafBlock13", (Operand.reg "%inc")),
       ("LeafBlock17", (Operand.reg "%inc")),
       ("LeafBlock19", (Operand.reg "%inc"))]
      = some op)
    (hop : evalOperand (n8uStateAt env s) op = some (.int 64 cur))
    (hq64 : q < 2 ^ 64)
    (hconv : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hreason : lookupName env "%reason" = some (.ptr reason))
    (hoff : lookupName env "%off" = some (.ptr off)) :
    ∃ s', step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) = .jump s' ∧
      s'.pc = "cleanup134" ∧
      s'.pre = some "cleanup134.sink.split" ∧
      s'.mem = writeBytes (writeBytes s.mem reason (natToBytes rw.toNat 4)) off
        (natToBytes q 8) ∧
      s'.next = s.next ∧
      s'.env = [("%inc.lcssa288.sink.ph", .int 64 cur),
                ("%.sink", .int 32 rw)] ++ env := by
  have hcode : denoteCode flatValidateCalls flatValidateBodyCleanup134SinkSplitInstrs
      (n8uStateAt env s) = some (n8uStateAt (n8uCells
        [("%inc.lcssa288.sink.ph", .int 64 cur), ("%.sink", .int 32 rw)] env)
        { s with mem := writeBytes (writeBytes s.mem reason (natToBytes rw.toNat 4)) off (natToBytes q 8) }) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%.sink" (Ty.int 32)
          [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
           ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
           ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
           ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
           ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
           ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
           ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
           ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
           ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
           ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
           ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
           ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
           ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
           ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
           ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
           ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))],
        Instr.phi "%inc.lcssa288.sink.ph" (Ty.int 64)
          [("if.end95.thread232", (Operand.reg "%inc")),
           ("if.end", (Operand.reg "%inc")),
           ("lor.lhs.false", (Operand.reg "%inc")),
           ("if.end8", (Operand.reg "%inc")),
           ("lor.lhs.false47", (Operand.reg "%inc")),
           ("if.else17.3.i", (Operand.reg "%inc")),
           ("if.else17.2.i", (Operand.reg "%inc")),
           ("if.else17.1.i", (Operand.reg "%inc")),
           ("if.else17.i", (Operand.reg "%inc")),
           ("if.then61", (Operand.reg "%inc")),
           ("land.lhs.true65", (Operand.reg "%inc")),
           ("land.lhs.true71", (Operand.reg "%inc")),
           ("LeafBlock31", (Operand.reg "%inc")),
           ("if.end106", (Operand.reg "%k.3")),
           ("LeafBlock", (Operand.reg "%inc")),
           ("LeafBlock1", (Operand.reg "%inc")),
           ("LeafBlock3", (Operand.reg "%inc")),
           ("LeafBlock5", (Operand.reg "%inc")),
           ("LeafBlock11", (Operand.reg "%inc")),
           ("LeafBlock13", (Operand.reg "%inc")),
           ("LeafBlock17", (Operand.reg "%inc")),
           ("LeafBlock19", (Operand.reg "%inc"))],
        Instr.store (Ty.int 32) (Operand.reg "%.sink") (Operand.reg "%reason"),
        Instr.store (Ty.int 64) (Operand.reg "%conv") (Operand.reg "%off") ]
      (n8uStateAt env s) = _
    rw [n8u_dc_phi2 flatValidateCalls env s _ _ _ _ _ _
      hpre hincR (n8u_evalOperand_lit_of (n8uStateAt env s) 32 rw) hincC hop
      [Instr.store (Ty.int 32) (Operand.reg "%.sink") (Operand.reg "%reason"),
       Instr.store (Ty.int 64) (Operand.reg "%conv") (Operand.reg "%off")]
      (by rfl)]
    rw [n8u_dc_store32 flatValidateCalls
      (("%inc.lcssa288.sink.ph", .int 64 cur) :: ("%.sink", .int 32 rw) :: env) s
      "%.sink" "%reason"
      (by
        rw [lookupName_cons_ne _ _ (by decide)]
        exact lookupName_cons_self _ _ _)
      (by
        rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
        exact hreason)
      [Instr.store (Ty.int 64) (Operand.reg "%conv") (Operand.reg "%off")]]
    rw [n8u_dc_store64 flatValidateCalls
      (("%inc.lcssa288.sink.ph", .int 64 cur) :: ("%.sink", .int 32 rw) :: env)
      { s with mem := writeBytes s.mem reason (natToBytes rw.toNat 4) }
      "%conv" "%off"
      (by
        rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
        exact hconv)
      (by
        rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
        exact hoff)
      []]
    simp only [n8uCells, denoteCode, denoteRun, State.bindAll,
      JsonEntrySteps.toNat_ofNat64 q hq64]
  let s' : State :=
    { n8uStateAt (n8uCells [("%inc.lcssa288.sink.ph", .int 64 cur),
                            ("%.sink", .int 32 rw)] env)
        { s with mem := writeBytes (writeBytes s.mem reason (natToBytes rw.toNat 4)) off (natToBytes q 8) }
      with pc := "cleanup134", pre := some "cleanup134.sink.split" }
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) = .jump s' := by
    rw [n8u_step_block env s "cleanup134.sink.split" _ _ _
      hpc JsonTapeValidateIR.flatValidateBody_findBlock_cleanup134_sink_split hcode]
    simp only [execTerm]
    dsimp only [s']
    have hpc' : (n8uStateAt (n8uCells [("%inc.lcssa288.sink.ph", .int 64 cur),
        ("%.sink", .int 32 rw)] env)
        { s with mem := writeBytes (writeBytes s.mem reason (natToBytes rw.toNat 4)) off (natToBytes q 8) }).pc = "cleanup134.sink.split" := by
      simp [n8uStateAt, hpc]
    simp only [hpc']
  exact ⟨s', hstep, rfl, rfl, rfl, rfl, rfl⟩

private theorem n8u_cleanup134_step (env : Env) (s : State) {j xj : Nat}
    (hpc : s.pc = "cleanup134")
    (hpre : s.pre = some "cleanup134.sink.split")
    (hinc : lookupName env "%inc.lcssa288.sink.ph" = some (.int 64 (BitVec.ofNat 64 j)))
    (hxj : lookupName env "%xj" = some (.ptr xj))
    (hj : j < 2 ^ 64) :
    ∃ s', step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
        .ret (some (.int 32 0)) s' ∧
      s'.mem = writeBytes s.mem xj (wordBytes 8 j) := by
  have hinc1 : phiIncoming "cleanup134.sink.split"
      [("entry", (Operand.reg "%0")),
       ("cleanup134.sink.split", (Operand.reg "%inc.lcssa288.sink.ph")),
       ("while.body", (Operand.reg "%k.0267")),
       ("cleanup131", (Operand.reg "%k.7"))]
      = some (.reg "%inc.lcssa288.sink.ph") := by decide
  have hinc2 : phiIncoming "cleanup134.sink.split"
      [("entry", (Operand.imm (Const.int 32 0x00000001#32))),
       ("cleanup134.sink.split", (Operand.imm (Const.int 32 0x00000000#32))),
       ("cleanup131", (Operand.imm (Const.int 32 0x00000001#32))),
       ("while.body", (Operand.imm (Const.int 32 0x00000001#32)))]
      = some (.imm (.int 32 0)) := by decide
  have hcode : denoteCode flatValidateCalls flatValidateBodyCleanup134Instrs
      (n8uStateAt env s) = some (n8uStateAt (n8uCells
        [("%retval.7", .int 32 0),
         ("%inc.lcssa288.sink", .int 64 (BitVec.ofNat 64 j))] env)
        { s with mem := writeBytes s.mem xj (wordBytes 8 j) }) := by
    show denoteCode flatValidateCalls
      [ Instr.phi "%inc.lcssa288.sink" (Ty.int 64)
          [("entry", (Operand.reg "%0")),
           ("cleanup134.sink.split", (Operand.reg "%inc.lcssa288.sink.ph")),
           ("while.body", (Operand.reg "%k.0267")),
           ("cleanup131", (Operand.reg "%k.7"))],
        Instr.phi "%retval.7" (Ty.int 32)
          [("entry", (Operand.imm (Const.int 32 0x00000001#32))),
           ("cleanup134.sink.split", (Operand.imm (Const.int 32 0x00000000#32))),
           ("cleanup131", (Operand.imm (Const.int 32 0x00000001#32))),
           ("while.body", (Operand.imm (Const.int 32 0x00000001#32)))],
        Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj") ]
      (n8uStateAt env s) = _
    rw [n8u_dc_phi2 flatValidateCalls env s _ _ _ _ _ _
      hpre hinc1
      (n8u_evalOperand_reg_of env s "%inc.lcssa288.sink.ph" (.int 64 (BitVec.ofNat 64 j)) hinc)
      hinc2 (n8u_evalOperand_lit_of (n8uStateAt env s) 32 0)
      [Instr.store (Ty.int 64) (Operand.reg "%inc.lcssa288.sink") (Operand.reg "%xj")]
      (by rfl)]
    rw [n8u_dc_store64 flatValidateCalls
      (("%retval.7", .int 32 0) ::
        ("%inc.lcssa288.sink", .int 64 (BitVec.ofNat 64 j)) :: env) s
      "%inc.lcssa288.sink" "%xj"
      (by
        rw [lookupName_cons_ne _ _ (by decide)]
        exact lookupName_cons_self _ _ _)
      (by
        rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
        exact hxj)
      []]
    simp only [n8uCells, denoteCode, denoteRun, State.bindAll,
      JsonEntrySteps.toNat_ofNat64 j hj, wordBytes]
  let st : State :=
    n8uStateAt (n8uCells [("%retval.7", .int 32 0),
        ("%inc.lcssa288.sink", .int 64 (BitVec.ofNat 64 j))] env)
      { s with mem := writeBytes s.mem xj (wordBytes 8 j) }
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      .ret (some (.int 32 0)) st := by
    rw [n8u_step_block env s "cleanup134" _ _ _ hpc
      JsonTapeValidateIR.flatValidateBody_findBlock_cleanup134 hcode]
    simp only [execTerm]
    have hlook : evalOperand st (.reg "%retval.7") = some (.int 32 0) :=
      n8u_evalOperand_reg_of
        (n8uCells [("%retval.7", .int 32 0),
          ("%inc.lcssa288.sink", .int 64 (BitVec.ofNat 64 j))] env)
        { s with mem := writeBytes s.mem xj (wordBytes 8 j) }
        "%retval.7" (.int 32 0) (by simp [n8uCells, lookupName_cons_self])
    rw [hlook]
  exact ⟨st, hstep, rfl⟩

private theorem n8u_ifEnd_control_step
    {bs : List UInt8} {p pos0 : Nat} {k : Nat} {q : Nat} {b : UInt8} (t : State)
    (hpc : t.pc = "if.end")
    (hk : lookupName t.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)))
    (hconv : lookupName t.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hpos0 : lookupName t.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)))
    (hp : lookupName t.env "%p" = some (.ptr p))
    (hbytes : readBytes t.mem p bs.length = some bs)
    (hb : bs[q - pos0]? = some b)
    (hpos0q : pos0 ≤ q) (hq32 : q < 2 ^ 32) (hctl : IsControlB b = true) :
    ∃ s', step flatValidateCalls flatValidateBodyBody t = .jump s' ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some "if.end" ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      s'.env = [("%cmp5", .int 1 (1 : BitVec 1)),
                ("%2", .int 8 (BitVec.ofNat 8 b.toNat)),
                ("%arrayidx3", .ptr (p + (q - pos0))),
                ("%sub", .int 64 (BitVec.ofNat 64 (q - pos0))),
                ("%inc", .int 64 (BitVec.ofNat 64 (k + 1)))] ++ t.env := by
  have hbyte : readBytes t.mem (p + (q - pos0)) 1 = some [b] :=
    n8_readBytes_byte_of hbytes hb
  have hload : loadValue t.mem (.int 8) (p + (q - pos0))
      = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    rw [n8_loadValue_i8_of_readBytes hbyte, n8_bytesToNat_single]
  let env0 : Env := t.env
  let vinc : Value := .int 64 (BitVec.ofNat 64 (k + 1))
  let vsub : Value := .int 64 (BitVec.ofNat 64 (q - pos0))
  let v2 : Value := .int 8 (BitVec.ofNat 8 b.toNat)
  let env1 : Env := ("%inc", vinc) :: env0
  let env2 : Env := ("%sub", vsub) :: env1
  let env3 : Env := ("%arrayidx3", .ptr (p + (q - pos0))) :: env2
  let env4 : Env := ("%2", v2) :: env3
  let env5 : Env := ("%cmp5", .int 1 (1 : BitVec 1)) :: env4
  have hincI : evalInstr flatValidateCalls (withEnv env0 t)
      (.binop "%inc" (BinOp.add) 64 (Operand.reg "%k.0267")
        (Operand.imm (Const.int 64 0x0000000000000001#64)))
      = some (withEnv env1 t) := by
    refine n8_evalInstr_binop_imm env0 t "%inc" "%k.0267" (BinOp.add) 64
      (BitVec.ofNat 64 k) 0x1#64 ((BitVec.ofNat 64 k + 0x1#64).toNat)
      (BitVec.ofNat 64 (k + 1)) ?_ ?_ ?_
    · simpa [env0] using hk
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_add k 1
  have hsubI : evalInstr flatValidateCalls (withEnv env1 t)
      (.binop "%sub" (BinOp.sub) 64 (Operand.reg "%conv") (Operand.reg "%pos0"))
      = some (withEnv env2 t) := by
    have hconv1 : lookupName env1 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
      simp only [env1, env0, lookupName_cons_ne]; exact hconv
    have hpos01 : lookupName env1 "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
      simp only [env1, env0, lookupName_cons_ne]; exact hpos0
    refine n8_evalInstr_binop_reg env1 t "%sub" "%conv" "%pos0" (BinOp.sub) 64
      (BitVec.ofNat 64 q) (BitVec.ofNat 64 pos0)
      ((BitVec.ofNat 64 q - BitVec.ofNat 64 pos0).toNat)
      (BitVec.ofNat 64 (q - pos0)) hconv1 hpos01 ?_ ?_
    · simp [evalBinopNat, evalBinop]
    · exact n8_ofNat64_sub hpos0q (by omega)
  have hgepI : evalInstr flatValidateCalls (withEnv env2 t)
      (.gep "%arrayidx3" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%sub"))
      = some (withEnv env3 t) := by
    have hp2 : lookupName env2 "%p" = some (.ptr p) := by
      simp only [env2, env1, env0, lookupName_cons_ne]; exact hp
    have hsub2 : lookupName env2 "%sub" = some vsub := by
      simp [env2, lookupName_cons_self, vsub]
    refine n8_evalInstr_gep_reg env2 t "%arrayidx3" "%p" "%sub" (Ty.int 8) p
      (BitVec.ofNat 64 (q - pos0)) (p + (q - pos0)) hp2 ?_ ?_ ?_
    · simpa [vsub] using hsub2
    · rw [JsonEntrySteps.toNat_ofNat64 (q - pos0) (by omega)]; omega
    · rw [JsonEntrySteps.toNat_ofNat64 (q - pos0) (by omega)]; simp [Ty.sizeBytes]
  have hloadI : evalInstr flatValidateCalls (withEnv env3 t)
      (.load "%2" (Ty.int 8) (Operand.reg "%arrayidx3")) = some (withEnv env4 t) := by
    have ha3 : lookupName env3 "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
      simp [env3, lookupName_cons_self]
    exact n8_evalInstr_load_i8 env3 t "%2" "%arrayidx3" (p + (q - pos0))
      (BitVec.ofNat 8 b.toNat) ha3 hload
  have hctl' : evalICmp .ult (BitVec.ofNat 8 b.toNat) (0x20#8) = (1 : BitVec 1) := by
    unfold IsControlB at hctl
    simp only [decide_eq_true_eq] at hctl
    have h31 : (31 : UInt8).toNat = 31 := by decide
    rw [UInt8.le_iff_toNat_le, h31] at hctl
    have hb8 : b.toNat < 256 := b.toNat_lt
    have hlt : b.toNat < 32 := by omega
    simp only [evalICmp]
    rw [BitVec.ult, BitVec.toNat_ofNat,
      show (0x20#8 : BitVec 8).toNat = 32 from by decide,
      Nat.mod_eq_of_lt hb8, decide_eq_true hlt]
    rfl
  have hicmpI : evalInstr flatValidateCalls (withEnv env4 t)
      (.icmp "%cmp5" (IPred.ult) 8 (Operand.reg "%2") (Operand.imm (Const.int 8 0x20#8)))
      = some (withEnv env5 t) := by
    have h2l : lookupName env4 "%2" = some v2 := by
      simp [env4, lookupName_cons_self, v2]
    refine n8_evalInstr_icmp_imm env4 t "%cmp5" (IPred.ult) 8 "%2"
      (BitVec.ofNat 8 b.toNat) (0x20#8) (1 : BitVec 1) ?_ ?_
    · simpa [v2] using h2l
    · exact hctl'
  have hcode : denoteCode flatValidateCalls flatValidateBodyIfEndInstrs t
      = some (withEnv env5 t) := by
    rw [show flatValidateBodyIfEndInstrs =
        [Instr.binop "%inc" (BinOp.add) 64 (Operand.reg "%k.0267")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.binop "%sub" (BinOp.sub) 64 (Operand.reg "%conv") (Operand.reg "%pos0"),
         Instr.gep "%arrayidx3" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%sub"),
         Instr.load "%2" (Ty.int 8) (Operand.reg "%arrayidx3"),
         Instr.icmp "%cmp5" (IPred.ult) 8 (Operand.reg "%2")
           (Operand.imm (Const.int 8 0x20#8))] from rfl]
    show denoteCode flatValidateCalls
        [Instr.binop "%inc" (BinOp.add) 64 (Operand.reg "%k.0267")
           (Operand.imm (Const.int 64 0x0000000000000001#64)),
         Instr.binop "%sub" (BinOp.sub) 64 (Operand.reg "%conv") (Operand.reg "%pos0"),
         Instr.gep "%arrayidx3" (Ty.int 8) (Operand.reg "%p") (Operand.reg "%sub"),
         Instr.load "%2" (Ty.int 8) (Operand.reg "%arrayidx3"),
         Instr.icmp "%cmp5" (IPred.ult) 8 (Operand.reg "%2")
           (Operand.imm (Const.int 8 0x20#8))] (withEnv env0 t) = some (withEnv env5 t)
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hincI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hsubI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hgepI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hloadI]
    rw [JsonEntrySteps.denoteCode_cons_of flatValidateCalls _ _ _ _ hicmpI]
    rfl
  have hstep0 : step flatValidateCalls flatValidateBodyBody t
      = execTerm (withEnv env5 t)
        (Term.condbr (Operand.reg "%cmp5") "cleanup134.sink.split" "if.end8") :=
    n8_step_of t "if.end"
      ⟨"if.end", flatValidateBodyIfEndInstrs,
        Term.condbr (Operand.reg "%cmp5") "cleanup134.sink.split" "if.end8"⟩
      (withEnv env5 t) hpc JsonTapeValidateIR.flatValidateBody_findBlock_if_end hcode
  have hlook : evalOperand (withEnv env5 t) (.reg "%cmp5")
      = some (.int 1 (1 : BitVec 1)) := by
    refine LeanLLVM.evalOperand_reg_of (s := withEnv env5 t) ?_
    simp [env5, lookupName_cons_self]
  let s' : State :=
    { withEnv env5 t with pc := "cleanup134.sink.split", pre := some (withEnv env5 t).pc }
  have hstep : step flatValidateCalls flatValidateBodyBody t = .jump s' := by
    rw [hstep0]
    simp [execTerm, hlook, s']
  refine ⟨s', hstep, rfl, ?_, rfl, rfl, ?_⟩
  · show some (withEnv env5 t).pc = some "if.end"
    show some t.pc = some "if.end"
    rw [hpc]
  · rfl

/-- **The control refusal.**  From the loop head at cursor `k`, under the arm
hypotheses, a control byte at the listed position leaves `if.end` by its true edge,
the sink writes reason `9` and the position `q`, and `cleanup134` stores the cursor
`k+1` at `%xj` and returns zero.  The exit is `FlatValidateBodyExit.control` at the
body-relative position `q - pos0`. -/
theorem flatValidateBody_exec_control
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = true) :
    ∃ (f : Nat) (M' : Mem),
      f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv,
    hxjv, hreasonv, hoffv, hlov, hkps_le⟩ := hhead
  obtain ⟨hread_p, hread_xp, hpos0le, hlist, hq32all, hklt, hpos0lt, hpos0len,
    hps63, hnextlt, hxjp, hxjxp, hxjreason, hxjoff, hxjnext, hreasonp, hreasonxp,
    hreasonoff, hreasonnext, hoffp, hoffxp, hoffnext, hnextp, hnextxp⟩ := hhyps
  have hqmem : q ∈ ps := List.mem_of_getElem? hq
  have hpos0q : pos0 ≤ q := hpos0le q hqmem
  have hq32 : q < 2 ^ 32 := hq32all q hqmem
  have hq64 : q < 2 ^ 64 := by omega
  have hread_s : readBytes s.mem xp (4 * ps.length) = some (positionsBytes 4 ps) := by
    rw [hmem]
    rw [n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := 4 * ps.length) (addr := xp) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnextxp)]
    exact hread_xp
  have hbytes_s : readBytes s.mem p bs.length = some bs := by
    rw [hmem]
    rw [n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnextp)]
    exact hread_p
  obtain ⟨s1, hstep1, hs1pc, hs1pre, hs1mem, hs1next, hs1env⟩ :=
    n8_whileBody_step (bs := bs) (ps := ps) (xp := xp) (pos0 := pos0) (k := k) s
      hpc hpre hadd hxpv hread_s hlist hq hq32 hklt hps63 hpos0len
  have hk1 : lookupName s1.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hconv1 : lookupName s1.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hpos01 : lookupName s1.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have hp1 : lookupName s1.env "%p" = some (.ptr p) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have hbytes1 : readBytes s1.mem p bs.length = some bs := by
    rw [hs1mem, hmem]
    rw [n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnextp)]
    exact hread_p
  obtain ⟨s2, hstep2, hs2pc, hs2pre, hs2mem, hs2next, hs2env⟩ :=
    n8u_ifEnd_control_step (t := s1) hs1pc hk1 hconv1 hpos01 hp1 hbytes1 hb hpos0q hq32 hctl
  have hconv2 : lookupName s2.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hconv1
  have hreason1 : lookupName s1.env "%reason" = some (.ptr reason) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hreasonv
  have hreason2 : lookupName s2.env "%reason" = some (.ptr reason) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hreason1
  have hoff1 : lookupName s1.env "%off" = some (.ptr off) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hoffv
  have hoff2 : lookupName s2.env "%off" = some (.ptr off) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hoff1
  have hinc2 : lookupName s2.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hop : evalOperand (n8uStateAt s2.env s2) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of s2.env s2 "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hinc2
  obtain ⟨s3, hstep3', hs3pc, hs3pre, hs3mem, hs3next, hs3env⟩ :=
    n8u_sink_split_step (env := s2.env) (s := s2) (P := "if.end")
      (rw := (0x00000009#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      hs2pc hs2pre (by decide) (by decide) hop hq64 hconv2 hreason2 hoff2
  have hs2self : n8uStateAt s2.env s2 = s2 := by cases s2; rfl
  have hstep3 : step flatValidateCalls flatValidateBodyBody s2 = .jump s3 := by
    simpa only [hs2self] using hstep3'
  have hxj1 : lookupName s1.env "%xj" = some (.ptr xj) := by
    rw [hs1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxjv
  have hxj2 : lookupName s2.env "%xj" = some (.ptr xj) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxj1
  have hxj3 : lookupName s3.env "%xj" = some (.ptr xj) := by
    rw [hs3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxj2
  have hinc3 : lookupName s3.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs3env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s4, hstep4', hs4mem⟩ :=
    n8u_cleanup134_step (env := s3.env) (s := s3) (j := k + 1) (xj := xj)
      hs3pc hs3pre hinc3 hxj3 (by omega)
  have hs3self : n8uStateAt s3.env s3 = s3 := by cases s3; rfl
  have hstep4 : step flatValidateCalls flatValidateBodyBody s3 = .ret (some (.int 32 0)) s4 := by
    simpa only [hs3self] using hstep4'
  have hrun : runFuel flatValidateCalls 4 flatValidateBodyBody s =
      some (.ret (some (.int 32 0))
        (writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 9 4)) off
          (natToBytes q 8)) xj (wordBytes 8 (k + 1)))) := by
    simp only [runFuel, hstep1, hstep2, hstep3, hstep4, hs4mem, hs3mem, hs2mem,
      hs1mem, show (0x00000009#32).toNat = 9 from by decide]
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.control (q - pos0)) := by
    have hlen : ¬ bs.length ≤ q - pos0 := by
      have := lt_length_of_getElem?_eq_some hb
      omega
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    have hlen : ¬ bs.length ≤ q - pos0 := by
      have := lt_length_of_getElem?_eq_some hb
      omega
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl]
  refine ⟨4, writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 9 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)), by decide, hrun, ?_⟩
  refine FlatValidateBodyExit.control _ (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8 (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 9 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 9 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjreason)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 9 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreasonoff with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 9 4) (addr := reason)
  · rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 9 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjoff)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 9 4))
        (natToBytes q 8) (addr := off)
  · rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 9 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-! ### Footprint of the control exit -/

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_control


/-! ### Bad-escape execution steps -/

theorem flatValidateBody_exec_badEscape_truncated
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (htr : bs[q - pos0 + 1]? = none) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhead' := hhead
  have hhyps' := hhyps
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hbs64 : bs.length < 2 ^ 64 := by omega
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbsmem : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  obtain ⟨t, hrun3, htpc, htmem, htnext, ht2, hta3, htsub, htconv, htinc, htp,
    htxp, htxj, htreason, htoff, htlo, htpos0, htlen, htadd, htnxp⟩ :=
    n8_prefix_to_lor hhead' hhyps' hq hb hctl
  obtain ⟨s1, hstep1, hs1pc, hs1pre, hs1mem, hs1next, hs1env⟩ :=
    n8_lorLhsFalse_truncated_step (bs := bs) (pos0 := pos0) (q := q) t htpc htsub
      htlen hq32 hbs64 htr
  have hconv1 : lookupName s1.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hs1env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htconv
  have hreason1 : lookupName s1.env "%reason" = some (.ptr reason) := by
    rw [hs1env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htreason
  have hoff1 : lookupName s1.env "%off" = some (.ptr off) := by
    rw [hs1env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htoff
  have hxj1 : lookupName s1.env "%xj" = some (.ptr xj) := by
    rw [hs1env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htxj
  have hinc1 : lookupName s1.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs1env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htinc
  have hop : evalOperand (n8uStateAt s1.env s1) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of s1.env s1 "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hinc1
  have hs1self : n8uStateAt s1.env s1 = s1 := n8uStateAt_self s1
  obtain ⟨s2, hstep2', hs2pc, hs2pre, hs2mem, hs2next, hs2env⟩ :=
    n8u_sink_split_step (env := s1.env) (s := s1) (P := "lor.lhs.false")
      (rw := (0x00000006#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      hs1pc hs1pre (by decide) (by decide) hop hq64 hconv1 hreason1 hoff1
  have hstep2 : step flatValidateCalls flatValidateBodyBody s1 = .jump s2 := by
    simpa only [hs1self] using hstep2'
  have hxj2 : lookupName s2.env "%xj" = some (.ptr xj) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxj1
  have hinc2 : lookupName s2.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs2env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s3, hstep3', hs3mem⟩ :=
    n8u_cleanup134_step (env := s2.env) (s := s2) (j := k + 1) (xj := xj)
      hs2pc hs2pre hinc2 hxj2 (by omega)
  have hs2self : n8uStateAt s2.env s2 = s2 := n8uStateAt_self s2
  have hstep3 : step flatValidateCalls flatValidateBodyBody s2 =
      .ret (some (.int 32 0)) s3 := by
    simpa only [hs2self] using hstep3'
  let M' : Mem := writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
    (natToBytes q 8)) xj (wordBytes 8 (k + 1))
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := rfl
  have hs3memM : s3.mem = M' := by
    rw [hM']
    rw [hs3mem, hs2mem, hs1mem, htmem]
    simp only [show (0x00000006#32).toNat = 6 from by decide]
  have hrun1 : runFuel flatValidateCalls 3 flatValidateBodyBody t =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 3 = 2 + 1 from by omega, n8_runFuel_jump_succ hstep1]
    rw [show 2 = 1 + 1 from by omega, n8_runFuel_jump_succ hstep2]
    simpa only [hs3memM] using hex_runFuel_ret_one hstep3
  have hrun : runFuel flatValidateCalls 6 flatValidateBodyBody s =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 6 = 3 + 3 from by omega]
    rw [hrun3 3]
    exact hrun1
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb
    omega
  have hesc : escapeAtCp bs (q - pos0) = none := by
    simp [escapeAtCp, htr]
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.badEscape (q - pos0)) := by
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc]
  refine ⟨6, M', by decide, hrun, ?_⟩
  refine FlatValidateBodyExit.badEscape M' (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    rw [hM']
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 6 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreo with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 6 4) (addr := reason)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 6 4))
        (natToBytes q 8) (addr := off)
  · rw [hM']
    rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 6 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_badEscape_truncated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_badEscape_truncated

/-! ### T3 — a truncated `\u` escape -/

theorem flatValidateBody_exec_badEscape_short_u
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    (hshort : bs.length < q - pos0 + 6) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhead' := hhead
  have hhyps' := hhyps
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hbs64 : bs.length < 2 ^ 64 := by omega
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbsmem : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  obtain ⟨t, hrun3, htpc, htmem, htnext, ht2, hta3, htsub, htconv, htinc, htp,
    htxp, htxj, htreason, htoff, htlo, htpos0, htlen, htadd, htnxp⟩ :=
    n8_prefix_to_lor hhead' hhyps' hq hb hctl
  obtain ⟨sa, hstepa, hsapc, hsapre, hsamem, hsanext, hsaenv⟩ :=
    n8_lorLhsFalse_step (bs := bs) (pos0 := pos0) (q := q) t htpc htsub htlen
      hq32 hbs64 hc1
  have hp_a : lookupName sa.env "%p" = some (.ptr p) := by
    rw [hsaenv, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htp
  have hadd13_a : lookupName sa.env "%add13"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
    rw [hsaenv]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbytes_a : readBytes sa.mem p bs.length = some bs := by
    rw [hsamem, htmem]
    exact hbsmem
  obtain ⟨sb, hstepb, hsbpc, hsbpre, hsbmem, hsbnext, hsbenv⟩ :=
    n8_ifEnd17_step (bs := bs) (p := p) (pos0 := pos0) (q := q) sa hsapc hp_a
      hadd13_a hbytes_a hq32 hc1
  have h3_b : lookupName sb.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    rw [hsbenv]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨sc, _, hrun_c, hpc_c, hpre_c, hmem_c, hnext_c, hscenv, hdsmem,
    h3_c, hsub_c_eq, hlen_c_eq, hconv_c_eq, hinc_c_eq, ha3_c_eq, hp_c_eq,
    hxp_c_eq, hxj_c_eq, hreason_c_eq, hoff_c_eq, hlo_c_eq, hpos0_c_eq,
    hadd_c_eq, hnxp_c_eq⟩ :=
    n8_chain_to_lor47 sb hsbpc h3_b
  have hsub_b : lookupName sb.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htsub
  have hlen_b : lookupName sb.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htlen
  have hconv_c : lookupName sc.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hconv_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htconv
  have hinc_c : lookupName sc.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hinc_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htinc
  have hsub_c : lookupName sc.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsub_c_eq]; exact hsub_b
  have hlen_c : lookupName sc.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hlen_c_eq]; exact hlen_b
  have ha3_c : lookupName sc.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [ha3_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hta3
  have hxj_c : lookupName sc.env "%xj" = some (.ptr xj) := by
    rw [hxj_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htxj
  have hreason_c : lookupName sc.env "%reason" = some (.ptr reason) := by
    rw [hreason_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htreason
  have hoff_c : lookupName sc.env "%off" = some (.ptr off) := by
    rw [hoff_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htoff
  obtain ⟨s4, hstep4, hs4pre, hs4mem, hs4next, hs4env, hs4disj⟩ :=
    n8_lorLhsFalse47_step (bs := bs) (pos0 := pos0) (q := q) sc hpc_c hsub_c hlen_c
      hq32 hbs64
  have hs4pc : s4.pc = "cleanup134.sink.split" := by
    rcases hs4disj with ⟨_, hpcsink⟩ | ⟨hge, _⟩
    · exact hpcsink
    · exfalso; omega
  have hconv4 : lookupName s4.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hconv_c
  have hreason4 : lookupName s4.env "%reason" = some (.ptr reason) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hreason_c
  have hoff4 : lookupName s4.env "%off" = some (.ptr off) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hoff_c
  have hinc4 : lookupName s4.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hinc_c
  have hxj4 : lookupName s4.env "%xj" = some (.ptr xj) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hxj_c
  have hop : evalOperand (n8uStateAt s4.env s4) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of s4.env s4 "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hinc4
  have hs4self : n8uStateAt s4.env s4 = s4 := n8uStateAt_self s4
  obtain ⟨s5, hstep5', hs5pc, hs5pre, hs5mem, hs5next, hs5env⟩ :=
    n8u_sink_split_step (env := s4.env) (s := s4) (P := "lor.lhs.false47")
      (rw := (0x00000006#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      hs4pc hs4pre (by decide) (by decide) hop hq64 hconv4 hreason4 hoff4
  have hstep5 : step flatValidateCalls flatValidateBodyBody s4 = .jump s5 := by
    simpa only [hs4self] using hstep5'
  have hxj5 : lookupName s5.env "%xj" = some (.ptr xj) := by
    rw [hs5env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxj4
  have hinc5 : lookupName s5.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs5env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s6, hstep6', hs6mem⟩ :=
    n8u_cleanup134_step (env := s5.env) (s := s5) (j := k + 1) (xj := xj)
      hs5pc hs5pre hinc5 hxj5 (by omega)
  have hs5self : n8uStateAt s5.env s5 = s5 := n8uStateAt_self s5
  have hstep6 : step flatValidateCalls flatValidateBodyBody s5 =
      .ret (some (.int 32 0)) s6 := by
    simpa only [hs5self] using hstep6'
  let M' : Mem := writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
    (natToBytes q 8)) xj (wordBytes 8 (k + 1))
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := rfl
  have hs6memM : s6.mem = M' := by
    rw [hM']
    rw [hs6mem, hs5mem, hs4mem, hmem_c, hsbmem, hsamem, htmem]
    simp only [show (0x00000006#32).toNat = 6 from by decide]
  have h1 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody t
      = runFuel flatValidateCalls j flatValidateBodyBody sa := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepa j]
  have h2 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sa
      = runFuel flatValidateCalls j flatValidateBodyBody sb := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepb j]
  have h4 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sc
      = runFuel flatValidateCalls j flatValidateBodyBody s4 := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep4 j]
  have hr1 := n8u_prefix_trans hrun3 h1
  have hr2 := n8u_prefix_trans hr1 h2
  have hr3 := n8u_prefix_trans hr2 hrun_c
  have hmain := n8u_prefix_trans hr3 h4
  have hrun : runFuel flatValidateCalls 13 flatValidateBodyBody s =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 13 = (3 + 1 + 1 + 5 + 1) + 2 from by omega]
    rw [hmain 2]
    rw [show 2 = 1 + 1 from by omega, n8_runFuel_jump_succ hstep5]
    simpa only [hs6memM] using hex_runFuel_ret_one hstep6
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb
    omega
  have hhexnone : hex4 bs (q - pos0 + 2) = none := by
    have hd3 : bs[(q - pos0 + 2) + 3]? = none :=
      List.getElem?_eq_none_iff.2 (by omega)
    cases h0 : bs[(q - pos0 + 2)]? with
    | none => simp [hex4, h0]
    | some d0 =>
      cases h1 : bs[(q - pos0 + 2) + 1]? with
      | none => simp [hex4, h0, h1]
      | some d1 =>
        cases h2 : bs[(q - pos0 + 2) + 2]? with
        | none => simp [hex4, h0, h1, h2]
        | some d2 => simp [hex4, h0, h1, h2, hd3]
  have hse75 : simpleEscape (0x75 : UInt8) = none := by simp [simpleEscape]
  have hesc : escapeAtCp bs (q - pos0) = none := by
    simp [escapeAtCp, hc1, hse75, hhexnone]
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.badEscape (q - pos0)) := by
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc]
  refine ⟨13, M', by decide, hrun, ?_⟩
  refine FlatValidateBodyExit.badEscape M' (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    rw [hM']
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 6 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreo with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 6 4) (addr := reason)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 6 4))
        (natToBytes q 8) (addr := off)
  · rw [hM']
    rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 6 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_badEscape_short_u' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_badEscape_short_u

private theorem n8u_ifEnd52_push_full
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 : UInt8) (v0 : Nat)
    {lx xj reason off : Nat}
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 2) 1 = some [d0])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen0 : lookupName env "%len" = some (.int 64 (BitVec.ofNat 64 lx)))
    (hxj0 : lookupName env "%xj" = some (.ptr xj))
    (hreason0 : lookupName env "%reason" = some (.ptr reason))
    (hoff0 : lookupName env "%off" = some (.ptr off))
    (hhex : hexDigit d0 = some v0) :
    ∃ (n : Nat) (P : String) (cx : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "for.inc.i" ∧ s'.pre = some P ∧
      phiIncoming P [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
                      ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                      ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))]
        = some (.imm (.int 32 cx)) ∧
      cx + BitVec.ofNat 32 d0.toNat = BitVec.ofNat 32 v0 ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat)) ∧
      lookupName s'.env "%arrayidx3" = some (.ptr a) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName s'.env "%len" = some (.int 64 (BitVec.ofNat 64 lx)) ∧
      lookupName s'.env "%xj" = some (.ptr xj) ∧
      lookupName s'.env "%reason" = some (.ptr reason) ∧
      lookupName s'.env "%off" = some (.ptr off) := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d0.toNat) = d0 := n8u_ofBitVec_ofNat d0
  have hxnat : (BitVec.ofNat 8 d0.toNat).toNat = d0.toNat := n8u_ofNat8_toNat d0
  have hcontr := n8u_hex_digit_contrib (BitVec.ofNat 8 d0.toNat) v0 (by rw [hx]; exact hhex)
  rw [hxnat] at hcontr
  have hclass : BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d0.toNat) d0 hx hhex with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (a + 2))] env) s "for.inc.i" "if.end52")
       else .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (a + 2))] env) s "if.else.i" "if.end52")) := by
    rw [n8u_ifEnd52_step env s a d0 hpc harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d0.toNat)
      [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
       ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
       ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
       ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
       ("%add.ptr53", .ptr (a + 2))]
      "if.end52" "for.inc.i" "if.else.i" "if.else17.i" "cleanup134.sink.split"
      "%4" "%6" "%or.cond37.i" "%4" "%7" "%or.cond38.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, "if.end52", 0xffffffd0#32, n8uJ e s "for.inc.i" "if.end52",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_pos hA] at hcontr
      exact hcontr
    · show lookupName e "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
          = BitVec.ofNat 32 d0.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · subst s'
    refine ⟨2, "if.else.i", 0xffffffa9#32, n8uJ e s "for.inc.i" "if.else.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr
      exact hcontr
    · show lookupName e "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
          = BitVec.ofNat 32 d0.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · subst s'
    refine ⟨3, "if.else17.i", 0xffffffc9#32, n8uJ e s "for.inc.i" "if.else17.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr
      exact hcontr
    · show lookupName e "%conv.i" = some (.int 32 (BitVec.ofNat 32 d0.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
          = BitVec.ofNat 32 d0.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d0.toNat) d0 hx hhex hD0 hD1 hD2)

private theorem n8u_forIncI_push_full
    (env : Env) (s : State) (P : String) (cx cv : BitVec 32)
    (a k q pos0 : Nat) (d : UInt8) (v0 v : Nat)
    {lx xj reason off : Nat}
    (hsubval : cx + cv = BitVec.ofNat 32 v0)
    (hpc : s.pc = "for.inc.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.end52", (Operand.imm (Const.int 32 0xffffffd0#32))),
                            ("if.else.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("if.else17.i", (Operand.imm (Const.int 32 0xffffffc9#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 3) 1 = some [d])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen0 : lookupName env "%len" = some (.int 64 (BitVec.ofNat 64 lx)))
    (hxj0 : lookupName env "%xj" = some (.ptr xj))
    (hreason0 : lookupName env "%reason" = some (.ptr reason))
    (hoff0 : lookupName env "%off" = some (.ptr off))
    (hhex : hexDigit d = some v) :
    ∃ (n : Nat) (P' : String) (cx' : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "for.inc.1.i" ∧ s'.pre = some P' ∧
      phiIncoming P' [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                       ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                       ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
        = some (.imm (.int 32 cx')) ∧
      cx' + BitVec.ofNat 32 d.toNat = BitVec.ofNat 32 v ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
      lookupName s'.env "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat)) ∧
      lookupName s'.env "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat)) ∧
      lookupName s'.env "%arrayidx3" = some (.ptr a) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName s'.env "%len" = some (.int 64 (BitVec.ofNat 64 lx)) ∧
      lookupName s'.env "%xj" = some (.ptr xj) ∧
      lookupName s'.env "%reason" = some (.ptr reason) ∧
      lookupName s'.env "%off" = some (.ptr off) := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := n8u_ofBitVec_ofNat d
  have hxnat : (BitVec.ofNat 8 d.toNat).toNat = d.toNat := n8u_ofNat8_toNat d
  have hcontr := n8u_hex_digit_contrib (BitVec.ofNat 8 d.toNat) v (by rw [hx]; exact hhex)
  rw [hxnat] at hcontr
  have hclass : BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d.toNat) d hx hhex with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.1.i", .ptr (a + 3)),
            ("%sub.i", .int 32 (cx + cv)),
            ("%.sink.i", .int 32 cx)] env) s "for.inc.1.i" "for.inc.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.1.i", .ptr (a + 3)),
            ("%sub.i", .int 32 (cx + cv)),
            ("%.sink.i", .int 32 cx)] env) s "if.else.1.i" "for.inc.i")) := by
    rw [n8u_forIncI_step env s P cx cv d a hpc hpre hinc hconv harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d.toNat)
      [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
       ("%9", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
       ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
       ("%8", .int 8 (BitVec.ofNat 8 d.toNat)),
       ("%arrayidx.1.i", .ptr (a + 3)),
       ("%sub.i", .int 32 (cx + cv)),
       ("%.sink.i", .int 32 cx)]
      "for.inc.i" "for.inc.1.i" "if.else.1.i" "if.else17.1.i" "cleanup134.sink.split"
      "%8" "%10" "%or.cond37.1.i" "%8" "%11" "%or.cond38.1.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_1_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_1_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, "for.inc.i", 0xffffffd0#32, n8uJ e s "for.inc.1.i" "for.inc.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_pos hA] at hcontr
      exact hcontr
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · subst s'
    refine ⟨2, "if.else.1.i", 0xffffffa9#32, n8uJ e s "for.inc.1.i" "if.else.1.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr
      exact hcontr
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · subst s'
    refine ⟨3, "if.else17.1.i", 0xffffffc9#32, n8uJ e s "for.inc.1.i" "if.else17.1.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr
      exact hcontr
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.1.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%8" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d.toNat) d hx hhex hD0 hD1 hD2)

private theorem n8u_forInc1I_push_full
    (env : Env) (s : State) (P : String) (cx cv : BitVec 32)
    (a k q pos0 : Nat) (d : UInt8) (v0 v1 v : Nat)
    {lx xj reason off : Nat}
    (hsubval : cx + cv = BitVec.ofNat 32 v1)
    (hpc : s.pc = "for.inc.1.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.1.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.1.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hconv : lookupName env "%conv.1.i" = some (.int 32 cv))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 4) 1 = some [d])
    (hsubi : lookupName env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)))
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen0 : lookupName env "%len" = some (.int 64 (BitVec.ofNat 64 lx)))
    (hxj0 : lookupName env "%xj" = some (.ptr xj))
    (hreason0 : lookupName env "%reason" = some (.ptr reason))
    (hoff0 : lookupName env "%off" = some (.ptr off))
    (hhex : hexDigit d = some v) :
    ∃ (n : Nat) (P' : String) (cx' : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "for.inc.2.i" ∧ s'.pre = some P' ∧
      phiIncoming P' [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                       ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                       ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
        = some (.imm (.int 32 cx')) ∧
      cx' + BitVec.ofNat 32 d.toNat = BitVec.ofNat 32 v ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1)) ∧
      lookupName s'.env "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat)) ∧
      lookupName s'.env "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat)) ∧
      lookupName s'.env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)) ∧
      lookupName s'.env "%arrayidx3" = some (.ptr a) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName s'.env "%len" = some (.int 64 (BitVec.ofNat 64 lx)) ∧
      lookupName s'.env "%xj" = some (.ptr xj) ∧
      lookupName s'.env "%reason" = some (.ptr reason) ∧
      lookupName s'.env "%off" = some (.ptr off) := by
  have hx : UInt8.ofBitVec (BitVec.ofNat 8 d.toNat) = d := n8u_ofBitVec_ofNat d
  have hxnat : (BitVec.ofNat 8 d.toNat).toNat = d.toNat := n8u_ofNat8_toNat d
  have hcontr := n8u_hex_digit_contrib (BitVec.ofNat 8 d.toNat) v (by rw [hx]; exact hhex)
  rw [hxnat] at hcontr
  have hclass : BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d.toNat) d hx hhex with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.2.i", .ptr (a + 4)),
            ("%sub.1.i", .int 32 (cx + cv)),
            ("%.sink60.i", .int 32 cx)] env) s "for.inc.2.i" "for.inc.1.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d.toNat)),
            ("%arrayidx.2.i", .ptr (a + 4)),
            ("%sub.1.i", .int 32 (cx + cv)),
            ("%.sink60.i", .int 32 cx)] env) s "if.else.2.i" "for.inc.1.i")) := by
    rw [n8u_forInc1I_step env s P cx cv d a hpc hpre hinc hconv harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d.toNat)
      [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d.toNat + 0xd0#8) 0x0a#8)),
       ("%13", .int 8 (BitVec.ofNat 8 d.toNat + 0xd0#8)),
       ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat)),
       ("%12", .int 8 (BitVec.ofNat 8 d.toNat)),
       ("%arrayidx.2.i", .ptr (a + 4)),
       ("%sub.1.i", .int 32 (cx + cv)),
       ("%.sink60.i", .int 32 cx)]
      "for.inc.1.i" "for.inc.2.i" "if.else.2.i" "if.else17.2.i" "cleanup134.sink.split"
      "%12" "%14" "%or.cond37.2.i" "%12" "%15" "%or.cond38.2.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_2_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_2_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, "for.inc.1.i", 0xffffffd0#32, n8uJ e s "for.inc.2.i" "for.inc.1.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos hA] at hcontr
      exact hcontr
    · show lookupName e "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · subst s'
    refine ⟨2, "if.else.2.i", 0xffffffa9#32, n8uJ e s "for.inc.2.i" "if.else.2.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr
      exact hcontr
    · show lookupName e "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · subst s'
    refine ⟨3, "if.else17.2.i", 0xffffffc9#32, n8uJ e s "for.inc.2.i" "if.else17.2.i",
      by omega, hrun, rfl, rfl, by decide, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr
      exact hcontr
    · show lookupName e "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1))
      rw [he, ← hsubval]; n8u_lk
    · show lookupName e "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d.toNat))
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d.toNat).toNat
          = BitVec.ofNat 32 d.toNat from by rw [hxnat]]
      n8u_lk
    · show lookupName e "%12" = some (.int 8 (BitVec.ofNat 8 d.toNat))
      rw [he]; n8u_lk
    · show lookupName e "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0))
      rw [he]; n8u_lk
    · show lookupName e "%arrayidx3" = some (.ptr a)
      rw [he]; n8u_lk
    · show lookupName e "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      rw [he]; n8u_lk
    · show lookupName e "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      rw [he]; n8u_lk
    · show lookupName e "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      rw [he]; n8u_lk
    · show lookupName e "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      rw [he]; n8u_lk
    · show lookupName e "%xj" = some (.ptr xj)
      rw [he]; n8u_lk
    · show lookupName e "%reason" = some (.ptr reason)
      rw [he]; n8u_lk
    · show lookupName e "%off" = some (.ptr off)
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d.toNat) d hx hhex hD0 hD1 hD2)

private theorem n8u_forInc2I_push_full
    (env : Env) (s : State) (P : String) (cx : BitVec 32)
    (a k q pos0 : Nat) (d2 d3 : UInt8) (v0 v1 v2 v3 : Nat)
    {lx xj reason off : Nat}
    (hsubval : cx + BitVec.ofNat 32 d2.toNat = BitVec.ofNat 32 v2)
    (hv0 : v0 < 16) (hv1 : v1 < 16) (hv2 : v2 < 16)
    (hpc : s.pc = "for.inc.2.i") (hpre : s.pre = some P)
    (hinc : phiIncoming P [("if.else17.2.i", (Operand.imm (Const.int 32 0xffffffc9#32))),
                            ("if.else.2.i", (Operand.imm (Const.int 32 0xffffffa9#32))),
                            ("for.inc.1.i", (Operand.imm (Const.int 32 0xffffffd0#32)))]
      = some (.imm (.int 32 cx)))
    (hcv2 : lookupName env "%conv.2.i" = some (.int 32 (BitVec.ofNat 32 d2.toNat)))
    (hsubi : lookupName env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)))
    (hsub1 : lookupName env "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1)))
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hread : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen0 : lookupName env "%len" = some (.int 64 (BitVec.ofNat 64 lx)))
    (hxj0 : lookupName env "%xj" = some (.ptr xj))
    (hreason0 : lookupName env "%reason" = some (.ptr reason))
    (hoff0 : lookupName env "%off" = some (.ptr off))
    (hhex3 : hexDigit d3 = some v3) :
    ∃ (n : Nat) (s' : State),
      n ≤ 10 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "NodeBlock33" ∧ s'.pre = some "if.end56" ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%or.3.i" =
        some (.int 32 (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3))) ∧
      lookupName s'.env "%22" = some (.int 32
        (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32)) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName s'.env "%len" = some (.int 64 (BitVec.ofNat 64 lx)) ∧
      lookupName s'.env "%xj" = some (.ptr xj) ∧
      lookupName s'.env "%reason" = some (.ptr reason) ∧
      lookupName s'.env "%off" = some (.ptr off) := by
  have hx3 : UInt8.ofBitVec (BitVec.ofNat 8 d3.toNat) = d3 := n8u_ofBitVec_ofNat d3
  have hxnat3 : (BitVec.ofNat 8 d3.toNat).toNat = d3.toNat := n8u_ofNat8_toNat d3
  have hcontr3 := n8u_hex_digit_contrib (BitVec.ofNat 8 d3.toNat) v3 (by rw [hx3]; exact hhex3)
  rw [hxnat3] at hcontr3
  have hclass : BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class (BitVec.ofNat 8 d3.toNat) d3 hx3 hhex3 with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  have hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (a + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx + BitVec.ofNat 32 d2.toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
            ("%.sink61.i", .int 32 cx)] env) s "if.end56" "for.inc.2.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (a + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx + BitVec.ofNat 32 d2.toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
            ("%.sink61.i", .int 32 cx)] env) s "if.else.3.i" "for.inc.2.i")) := by
    rw [n8u_forInc2I_step env s P cx (BitVec.ofNat 32 d2.toNat)
      (BitVec.ofNat 32 v0) (BitVec.ofNat 32 v1) d3 a hpc hpre hinc hcv2 hsubi hsub1 harr hread]
    dsimp only
    rfl
  rcases n8u_digit_route env s (BitVec.ofNat 8 d3.toNat)
      [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
       ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
       ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
       ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
       ("%arrayidx.3.i", .ptr (a + 5)),
       ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
         (cx + BitVec.ofNat 32 d2.toNat))),
       ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
       ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
       ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
       ("%sub.2.i", .int 32 (cx + BitVec.ofNat 32 d2.toNat)),
       ("%.sink61.i", .int 32 cx)]
      "for.inc.2.i" "if.end56" "if.else.3.i" "if.else17.3.i" "cleanup134.sink.split"
      "%18" "%20" "%or.cond37.3.i" "%18" "%21" "%or.cond38.3.i" _ _ _ _ hstep
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else_3_i (by rfl) (by rfl)
      JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_3_i (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk) hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    have hc3 : (0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat
        = BitVec.ofNat 32 v3 := by
      rw [if_pos hA] at hcontr3
      exact hcontr3
    have hval3 := n8u_or3_of_contrib v0 v1 v2 v3 cx (BitVec.ofNat 32 d2.toNat)
      0xffffffd0#32 (BitVec.ofNat 32 d3.toNat) hsubval hc3 hv0 hv1 hv2
      (n8u_hexDigit_lt hhex3)
    let c3 : List (String × Value) :=
      [("%22", .int 32 ((((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)),
       ("%or.3.i", .int 32 (((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4))),
       ("%shl.3.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)),
       ("%sub.3.i", .int 32 ((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat)),
       ("%.sink62.i", .int 32 (0xffffffd0#32 : BitVec 32))]
    have h22 : ((((0xffffffd0#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
          (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)
        = (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32) := by
      rw [hval3]
    have hconv3 : lookupName e "%conv.3.i" = some (.int 32 (BitVec.ofNat 32 d3.toNat)) := by
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat
          = BitVec.ofNat 32 d3.toNat from by rw [hxnat3]]
      n8u_lk
    have hor2 : lookupName e "%or.2.i" = some (.int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))) := by
      rw [he]; n8u_lk
    have hstepE : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt e { s with pc := "if.end56", pre := some "for.inc.2.i" }) =
        .jump (n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56") := by
      rw [n8u_ifEnd56_step e { s with pc := "if.end56", pre := some "for.inc.2.i" }
        "for.inc.2.i" 0xffffffd0#32 (BitVec.ofNat 32 d3.toNat)
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))
        rfl rfl (by decide) hconv3 hor2]
      dsimp only
      rfl
    refine ⟨1 + 1, n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56",
      by omega, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (1 : Nat) + 1 + j = 1 + (1 + j) from by omega, hrun (1 + j)]
      rw [n8uJ_def]
      rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepE j]
    · show lookupName (n8uCells c3 e) "%or.3.i" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)))
      dsimp only [c3]
      rw [← hval3]; n8u_lk
    · show lookupName (n8uCells c3 e) "%22" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32))
      dsimp only [c3]
      rw [← h22]; n8u_lk
    · show lookupName (n8uCells c3 e) "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%xj" = some (.ptr xj)
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%reason" = some (.ptr reason)
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%off" = some (.ptr off)
      dsimp only [c3]
      rw [he]; n8u_lk
  · subst s'
    have hc3 : (0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat
        = BitVec.ofNat 32 v3 := by
      rw [if_neg (by rw [hB0]; decide), if_pos hB1] at hcontr3
      exact hcontr3
    have hval3 := n8u_or3_of_contrib v0 v1 v2 v3 cx (BitVec.ofNat 32 d2.toNat)
      0xffffffa9#32 (BitVec.ofNat 32 d3.toNat) hsubval hc3 hv0 hv1 hv2
      (n8u_hexDigit_lt hhex3)
    let c3 : List (String × Value) :=
      [("%22", .int 32 ((((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)),
       ("%or.3.i", .int 32 (((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4))),
       ("%shl.3.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)),
       ("%sub.3.i", .int 32 ((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat)),
       ("%.sink62.i", .int 32 (0xffffffa9#32 : BitVec 32))]
    have h22 : ((((0xffffffa9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
          (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)
        = (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32) := by
      rw [hval3]
    have hconv3 : lookupName e "%conv.3.i" = some (.int 32 (BitVec.ofNat 32 d3.toNat)) := by
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat
          = BitVec.ofNat 32 d3.toNat from by rw [hxnat3]]
      n8u_lk
    have hor2 : lookupName e "%or.2.i" = some (.int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))) := by
      rw [he]; n8u_lk
    have hstepE : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt e { s with pc := "if.end56", pre := some "if.else.3.i" }) =
        .jump (n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56") := by
      rw [n8u_ifEnd56_step e { s with pc := "if.end56", pre := some "if.else.3.i" }
        "if.else.3.i" 0xffffffa9#32 (BitVec.ofNat 32 d3.toNat)
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))
        rfl rfl (by decide) hconv3 hor2]
      dsimp only
      rfl
    refine ⟨2 + 1, n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56",
      by omega, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (2 : Nat) + 1 + j = 2 + (1 + j) from by omega, hrun (1 + j)]
      rw [n8uJ_def]
      rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepE j]
    · show lookupName (n8uCells c3 e) "%or.3.i" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)))
      dsimp only [c3]
      rw [← hval3]; n8u_lk
    · show lookupName (n8uCells c3 e) "%22" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32))
      dsimp only [c3]
      rw [← h22]; n8u_lk
    · show lookupName (n8uCells c3 e) "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%xj" = some (.ptr xj)
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%reason" = some (.ptr reason)
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%off" = some (.ptr off)
      dsimp only [c3]
      rw [he]; n8u_lk
  · subst s'
    have hc3 : (0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat
        = BitVec.ofNat 32 v3 := by
      rw [if_neg (by rw [hC0]; decide), if_neg (by rw [hC1]; decide)] at hcontr3
      exact hcontr3
    have hval3 := n8u_or3_of_contrib v0 v1 v2 v3 cx (BitVec.ofNat 32 d2.toNat)
      0xffffffc9#32 (BitVec.ofNat 32 d3.toNat) hsubval hc3 hv0 hv1 hv2
      (n8u_hexDigit_lt hhex3)
    let c3 : List (String × Value) :=
      [("%22", .int 32 ((((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)),
       ("%or.3.i", .int 32 (((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
          (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4))),
       ("%shl.3.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
            (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)),
       ("%sub.3.i", .int 32 ((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat)),
       ("%.sink62.i", .int 32 (0xffffffc9#32 : BitVec 32))]
    have h22 : ((((0xffffffc9#32 : BitVec 32) + BitVec.ofNat 32 d3.toNat) |||
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8) |||
          (cx + BitVec.ofNat 32 d2.toNat)) <<< 4)) &&& 0xfffffc00#32)
        = (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32) := by
      rw [hval3]
    have hconv3 : lookupName e "%conv.3.i" = some (.int 32 (BitVec.ofNat 32 d3.toNat)) := by
      rw [he]
      rw [show BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat
          = BitVec.ofNat 32 d3.toNat from by rw [hxnat3]]
      n8u_lk
    have hor2 : lookupName e "%or.2.i" = some (.int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))) := by
      rw [he]; n8u_lk
    have hstepE : step flatValidateCalls flatValidateBodyBody
        (n8uStateAt e { s with pc := "if.end56", pre := some "if.else17.3.i" }) =
        .jump (n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56") := by
      rw [n8u_ifEnd56_step e { s with pc := "if.end56", pre := some "if.else17.3.i" }
        "if.else17.3.i" 0xffffffc9#32 (BitVec.ofNat 32 d3.toNat)
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx + BitVec.ofNat 32 d2.toNat))
        rfl rfl (by decide) hconv3 hor2]
      dsimp only
      rfl
    refine ⟨3 + 1, n8uJ (n8uCells c3 e) s "NodeBlock33" "if.end56",
      by omega, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (3 : Nat) + 1 + j = 3 + (1 + j) from by omega, hrun (1 + j)]
      rw [n8uJ_def]
      rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepE j]
    · show lookupName (n8uCells c3 e) "%or.3.i" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)))
      dsimp only [c3]
      rw [← hval3]; n8u_lk
    · show lookupName (n8uCells c3 e) "%22" = some (.int 32
          (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32))
      dsimp only [c3]
      rw [← h22]; n8u_lk
    · show lookupName (n8uCells c3 e) "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%conv" = some (.int 64 (BitVec.ofNat 64 q))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0)))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%len" = some (.int 64 (BitVec.ofNat 64 lx))
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%xj" = some (.ptr xj)
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%reason" = some (.ptr reason)
      dsimp only [c3]
      rw [he]; n8u_lk
    · show lookupName (n8uCells c3 e) "%off" = some (.ptr off)
      dsimp only [c3]
      rw [he]; n8u_lk
  · exact False.elim (n8u_hexDigit_ne_none (BitVec.ofNat 8 d3.toNat) d3 hx3 hhex3 hD0 hD1 hD2)

private theorem n8v_hex4_chain_some_keep
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 d1 d2 d3 : UInt8)
    (v0 v1 v2 v3 : Nat)
    {lx xj reason off : Nat}
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hr0 : readBytes s.mem (a + 2) 1 = some [d0])
    (hr1 : readBytes s.mem (a + 3) 1 = some [d1])
    (hr2 : readBytes s.mem (a + 4) 1 = some [d2])
    (hr3 : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen0 : lookupName env "%len" = some (.int 64 (BitVec.ofNat 64 lx)))
    (hxj0 : lookupName env "%xj" = some (.ptr xj))
    (hreason0 : lookupName env "%reason" = some (.ptr reason))
    (hoff0 : lookupName env "%off" = some (.ptr off))
    (h0 : hexDigit d0 = some v0) (h1 : hexDigit d1 = some v1)
    (h2 : hexDigit d2 = some v2) (h3 : hexDigit d3 = some v3) :
    ∃ (n : Nat) (s' : State), n ≤ flatValidateBodyArmBound ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "NodeBlock33" ∧ s'.pre = some "if.end56" ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%or.3.i" =
        some (.int 32 (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3))) ∧
      lookupName s'.env "%22" = some (.int 32
        (BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) &&& 0xfffffc00#32)) ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName s'.env "%len" = some (.int 64 (BitVec.ofNat 64 lx)) ∧
      lookupName s'.env "%xj" = some (.ptr xj) ∧
      lookupName s'.env "%reason" = some (.ptr reason) ∧
      lookupName s'.env "%off" = some (.ptr off) ∧
      hex4 [d0, d1, d2, d3] 0 =
        some (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) := by
  obtain ⟨n0, P0, cx0, s0, hn0, hrun0, hpc0, hpre0, hinc0', hc0, hmem0, hnext0,
    hcvi0, harr0, hi0, hcv0, hsb0, hlenS0, hxjS0, hreasonS0, hoffS0⟩ :=
    n8u_ifEnd52_push_full env s a k q pos0 d0 v0 hpc harr hr0 hinc0 hconv0 hsub0
      hlen0 hxj0 hreason0 hoff0 h0
  have hread1' : readBytes s0.mem (a + 3) 1 = some [d1] := by rw [hmem0]; exact hr1
  obtain ⟨n1, P1, cx1, s1, hn1, hrun1, hpc1, hpre1, hinc1', hc1, hmem1, hnext1,
    hsubi1, hcv1, h8_1, harr1, hi1, hcv1', hsb1, hlenS1, hxjS1, hreasonS1, hoffS1⟩ :=
    n8u_forIncI_push_full s0.env s0 P0 cx0 (BitVec.ofNat 32 d0.toNat) a k q pos0 d1 v0 v1
      hc0 hpc0 hpre0 hinc0' hcvi0 harr0 hread1' hi0 hcv0 hsb0 hlenS0 hxjS0 hreasonS0
      hoffS0 h1
  have hread2' : readBytes s1.mem (a + 4) 1 = some [d2] := by
    rw [hmem1, hmem0]; exact hr2
  obtain ⟨n2, P2, cx2, s2, hn2, hrun2, hpc2, hpre2, hinc2', hc2, hmem2, hnext2,
    hsub1_2, hcv2, h12_2, hsubi2, harr2, hi2, hcv2', hsb2, hlenS2, hxjS2, hreasonS2,
    hoffS2⟩ :=
    n8u_forInc1I_push_full s1.env s1 P1 cx1 (BitVec.ofNat 32 d1.toNat) a k q pos0 d2 v0 v1 v2
      hc1 hpc1 hpre1 hinc1' hcv1 harr1 hread2' hsubi1 hi1 hcv1' hsb1 hlenS1 hxjS1
      hreasonS1 hoffS1 h2
  have hread3' : readBytes s2.mem (a + 5) 1 = some [d3] := by
    rw [hmem2, hmem1, hmem0]; exact hr3
  obtain ⟨n3, s3, hn3, hrun3, hpc3, hpre3, hmem3, hnext3, hor3, h22, hi3, hcv3, hsb3,
    hlenS3, hxjS3, hreasonS3, hoffS3⟩ :=
    n8u_forInc2I_push_full s2.env s2 P2 cx2 a k q pos0 d2 d3 v0 v1 v2 v3 hc2
      (n8u_hexDigit_lt h0) (n8u_hexDigit_lt h1) (n8u_hexDigit_lt h2)
      hpc2 hpre2 hinc2' hcv2 hsubi2 hsub1_2 harr2 hread3' hi2 hcv2' hsb2
      hlenS2 hxjS2 hreasonS2 hoffS2 h3
  have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
      = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
    intro j
    rw [← n8uStateAt_self s0]
    exact hrun1 j
  have hrun2' : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
      = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
    intro j
    rw [← n8uStateAt_self s1]
    exact hrun2 j
  have hrun3' : ∀ j, runFuel flatValidateCalls (n3 + j) flatValidateBodyBody s2
      = runFuel flatValidateCalls j flatValidateBodyBody s3 := by
    intro j
    rw [← n8uStateAt_self s2]
    exact hrun3 j
  have hr01 : ∀ j, runFuel flatValidateCalls (n0 + n1 + j) flatValidateBodyBody
        (n8uStateAt env s) = runFuel flatValidateCalls j flatValidateBodyBody s1 :=
    n8u_prefix_trans hrun0 hrun1'
  have hr012 : ∀ j, runFuel flatValidateCalls (n0 + n1 + n2 + j) flatValidateBodyBody
        (n8uStateAt env s) = runFuel flatValidateCalls j flatValidateBodyBody s2 :=
    n8u_prefix_trans hr01 hrun2'
  have hr0123 : ∀ j, runFuel flatValidateCalls (n0 + n1 + n2 + n3 + j) flatValidateBodyBody
        (n8uStateAt env s) = runFuel flatValidateCalls j flatValidateBodyBody s3 :=
    n8u_prefix_trans hr012 hrun3'
  have hmem3s : s3.mem = s.mem := by rw [hmem3, hmem2, hmem1, hmem0]
  have hnext3s : s3.next = s.next := by rw [hnext3, hnext2, hnext1, hnext0]
  exact ⟨n0 + n1 + n2 + n3, s3, by unfold flatValidateBodyArmBound; omega, hr0123,
    hpc3, hpre3, hmem3s, hnext3s, hor3, h22, hi3, hcv3, hsb3, hlenS3, hxjS3,
    hreasonS3, hoffS3, n8u_hex4_four_some d0 d1 d2 d3 v0 v1 v2 v3 h0 h1 h2 h3⟩

private theorem n8u_mask_nat (x : Nat) (hx : x < 0x10000) :
    x &&& 0xFFFFFC00 = x - x % 0x400 := by
  have hmask : (0xFFFFFC00 : Nat) = 2 ^ 32 - 2 ^ 10 := by decide
  rw [hmask]
  have hx' : x - x % 2 ^ 10 = 2 ^ 10 * (x / 2 ^ 10) := by
    rw [show (2 : Nat) ^ 10 = 1024 from by decide]
    have h := Nat.div_add_mod x 1024
    omega
  have hdiv : (x &&& (2 ^ 32 - 2 ^ 10)) / 2 ^ 10 = (x - x % 2 ^ 10) / 2 ^ 10 := by
    rw [Nat.and_div_two_pow]
    have hm : (2 ^ 32 - 2 ^ 10) / 2 ^ 10 = 2 ^ 22 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have hlt : x / 2 ^ 10 % 2 ^ 22 = x / 2 ^ 10 := by
      rw [Nat.mod_eq_of_lt]
      rw [show (2 : Nat) ^ 10 = 1024 from by decide,
        show (2 : Nat) ^ 22 = 4194304 from by decide]
      have h1 : x / 1024 ≤ x := Nat.div_le_self x 1024
      omega
    rw [hlt, hx']
    rw [show (2 : Nat) ^ 10 = 1024 from by decide]
    simp
  have hmod : (x &&& (2 ^ 32 - 2 ^ 10)) % 2 ^ 10 = (x - x % 2 ^ 10) % 2 ^ 10 := by
    rw [Nat.and_mod_two_pow]
    have hm : (2 ^ 32 - 2 ^ 10) % 2 ^ 10 = 0 := by decide
    rw [hm, Nat.and_zero, hx']
    rw [show (2 : Nat) ^ 10 = 1024 from by decide]
    simp
  calc x &&& (2 ^ 32 - 2 ^ 10)
      = 2 ^ 10 * ((x &&& (2 ^ 32 - 2 ^ 10)) / 2 ^ 10) +
          (x &&& (2 ^ 32 - 2 ^ 10)) % 2 ^ 10 := (Nat.div_add_mod _ _).symm
    _ = 2 ^ 10 * ((x - x % 2 ^ 10) / 2 ^ 10) + (x - x % 2 ^ 10) % 2 ^ 10 := by
          rw [hdiv, hmod]
    _ = x - x % 2 ^ 10 := Nat.div_add_mod _ _

private theorem n8u_mask_toNat (cp : Nat) (hlt : cp < 0x10000) :
    (BitVec.ofNat 32 cp &&& 0xfffffc00#32).toNat = cp - cp % 0x400 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm1 : (0xFFFFFC00 : Nat) % 2 ^ 32 = 0xFFFFFC00 := by decide
  have hm2 : cp % 2 ^ 32 = cp := by
    rw [show (2 : Nat) ^ 32 = 4294967296 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2]
  exact n8u_mask_nat cp hlt

private theorem n8u_mask_high {hi : Nat} (h1 : 0xD800 ≤ hi) (h2 : hi ≤ 0xDBFF) :
    BitVec.ofNat 32 hi &&& 0xfffffc00#32 = 0x0000d800#32 := by
  have hlt : hi < 0x10000 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [n8u_mask_toNat hi hlt]
  rw [show (0x0000d800#32).toNat = 0xD800 from by decide]
  have hd := Nat.div_add_mod hi 0x400
  have hq : hi / 0x400 = 0x36 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · omega
  have hstep := congrArg (fun t => t - hi % 0x400) hd
  rw [← hstep, hq, Nat.add_sub_cancel]
private theorem n8u_mask_low {lo : Nat} (h1 : 0xDC00 ≤ lo) (h2 : lo ≤ 0xDFFF) :
    BitVec.ofNat 32 lo &&& 0xfffffc00#32 = 0x0000dc00#32 := by
  have hlt : lo < 0x10000 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [n8u_mask_toNat lo hlt]
  rw [show (0x0000dc00#32).toNat = 0xDC00 from by decide]
  have hd := Nat.div_add_mod lo 0x400
  have hq : lo / 0x400 = 0x37 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · omega
  have hstep := congrArg (fun t => t - lo % 0x400) hd
  rw [← hstep, hq, Nat.add_sub_cancel]

/-- Skip a literal list of bound registers in an environment lookup. -/
local macro "n8v_lk" : tactic => `(tactic|
  (simp (config := { failIfUnchanged := false }) only [List.cons_append, List.nil_append]
   repeat rw [lookupName_cons_ne _ _ (by decide)]))
/-- The four bytes `hex4` reads are inside the body. -/
private theorem n8v_hex4_length {bs : List UInt8} {k c : Nat} (h : hex4 bs k = some c) :
    k + 4 ≤ bs.length := by
  unfold hex4 at h
  split at h
  · rename_i d0 d1 d2 d3 h0 h1 h2 h3
    have := lt_length_of_getElem?_eq_some h3
    omega
  · cases h

/-- A `some` four-digit read exposes the four digits and their values. -/
private theorem n8v_hex4_some_digits {d0 d1 d2 d3 : UInt8} {hi : Nat}
    (h : hex4 [d0, d1, d2, d3] 0 = some hi) :
    ∃ v0 v1 v2 v3, hexDigit d0 = some v0 ∧ hexDigit d1 = some v1 ∧
      hexDigit d2 = some v2 ∧ hexDigit d3 = some v3 ∧
      hi = v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 := by
  have e0 : ∃ v0, hexDigit d0 = some v0 := by
    cases hh : hexDigit d0 with
    | none =>
      exfalso
      have hz : hex4 [d0, d1, d2, d3] 0 = none := by simp [hex4, hh]
      rw [hz] at h; cases h
    | some v0 => exact ⟨v0, rfl⟩
  obtain ⟨v0, h0⟩ := e0
  have e1 : ∃ v1, hexDigit d1 = some v1 := by
    cases hh : hexDigit d1 with
    | none =>
      exfalso
      have hz : hex4 [d0, d1, d2, d3] 0 = none := by simp [hex4, hh]
      rw [hz] at h; cases h
    | some v1 => exact ⟨v1, rfl⟩
  obtain ⟨v1, h1⟩ := e1
  have e2 : ∃ v2, hexDigit d2 = some v2 := by
    cases hh : hexDigit d2 with
    | none =>
      exfalso
      have hz : hex4 [d0, d1, d2, d3] 0 = none := by simp [hex4, hh]
      rw [hz] at h; cases h
    | some v2 => exact ⟨v2, rfl⟩
  obtain ⟨v2, h2⟩ := e2
  have e3 : ∃ v3, hexDigit d3 = some v3 := by
    cases hh : hexDigit d3 with
    | none =>
      exfalso
      have hz : hex4 [d0, d1, d2, d3] 0 = none := by simp [hex4, hh]
      rw [hz] at h; cases h
    | some v3 => exact ⟨v3, rfl⟩
  obtain ⟨v3, h3⟩ := e3
  have hsome : some (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) = some hi := by
    rw [← n8u_hex4_four_some d0 d1 d2 d3 v0 v1 v2 v3 h0 h1 h2 h3]
    exact h
  exact ⟨v0, v1, v2, v3, h0, h1, h2, h3, (Option.some.inj hsome).symm⟩

/-- The shared 11-step prefix from the head to the `if.end52` state. -/
private theorem n8v_prefix_to_ifend52
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    (hge6 : q - pos0 + 6 ≤ bs.length) :
    ∃ (s4 : State),
      (∀ j, runFuel flatValidateCalls (11 + j) flatValidateBodyBody s
        = runFuel flatValidateCalls j flatValidateBodyBody s4) ∧
      s4.pc = "if.end52" ∧ s4.mem = s.mem ∧ s4.next = s.next ∧
      lookupName s4.env "%arrayidx3" = some (.ptr (p + (q - pos0))) ∧
      lookupName s4.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) ∧
      lookupName s4.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s4.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s4.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) ∧
      lookupName s4.env "%xj" = some (.ptr xj) ∧
      lookupName s4.env "%reason" = some (.ptr reason) ∧
      lookupName s4.env "%off" = some (.ptr off) ∧
      readBytes s4.mem p bs.length = some bs := by
  obtain ⟨t, hrun3, htpc, htmem, htnext, ht2, hta3, htsub, htconv, htinc, htp,
    htxp, htxj, htreason, htoff, htlo, htpos0, htlen, htadd, htnxp⟩ :=
    n8_prefix_to_lor hhead hhyps hq hb hctl
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hbs64 : bs.length < 2 ^ 64 := by omega
  have hbsmem : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  obtain ⟨sa, hstepa, hsapc, hsapre, hsamem, hsanext, hsaenv⟩ :=
    n8_lorLhsFalse_step (bs := bs) (pos0 := pos0) (q := q) t htpc htsub htlen
      hq32 hbs64 hc1
  have hp_a : lookupName sa.env "%p" = some (.ptr p) := by
    rw [hsaenv]
    n8v_lk
    exact htp
  have hadd13_a : lookupName sa.env "%add13"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
    rw [hsaenv]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbytes_a : readBytes sa.mem p bs.length = some bs := by
    rw [hsamem, htmem]
    exact hbsmem
  obtain ⟨sb, hstepb, hsbpc, hsbpre, hsbmem, hsbnext, hsbenv⟩ :=
    n8_ifEnd17_step (bs := bs) (p := p) (pos0 := pos0) (q := q) sa hsapc hp_a
      hadd13_a hbytes_a hq32 hc1
  have h3_b : lookupName sb.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    rw [hsbenv]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨sc, _, hrun_c, hpc_c, hpre_c, hmem_c, hnext_c, hscenv, hdsmem,
    h3_c, hsub_c_eq, hlen_c_eq, hconv_c_eq, hinc_c_eq, ha3_c_eq, hp_c_eq,
    hxp_c_eq, hxj_c_eq, hreason_c_eq, hoff_c_eq, hlo_c_eq, hpos0_c_eq,
    hadd_c_eq, hnxp_c_eq⟩ :=
    n8_chain_to_lor47 sb hsbpc h3_b
  have hsub_b : lookupName sb.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htsub
  have hlen_b : lookupName sb.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htlen
  have hconv_c : lookupName sc.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hconv_c_eq, hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htconv
  have hinc_c : lookupName sc.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hinc_c_eq, hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htinc
  have hsub_c : lookupName sc.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsub_c_eq]; exact hsub_b
  have hlen_c : lookupName sc.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hlen_c_eq]; exact hlen_b
  have ha3_c : lookupName sc.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [ha3_c_eq, hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact hta3
  have hxj_c : lookupName sc.env "%xj" = some (.ptr xj) := by
    rw [hxj_c_eq, hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htxj
  have hreason_c : lookupName sc.env "%reason" = some (.ptr reason) := by
    rw [hreason_c_eq, hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htreason
  have hoff_c : lookupName sc.env "%off" = some (.ptr off) := by
    rw [hoff_c_eq, hsbenv, hsaenv]
    n8v_lk
    n8v_lk
    exact htoff
  obtain ⟨s4, hstep4, hs4pre, hs4mem, hs4next, hs4env, hs4disj⟩ :=
    n8_lorLhsFalse47_step (bs := bs) (pos0 := pos0) (q := q) sc hpc_c hsub_c hlen_c
      hq32 hbs64
  have hs4pc : s4.pc = "if.end52" := by
    rcases hs4disj with ⟨hlt, _⟩ | ⟨_, hpce⟩
    · exfalso; omega
    · exact hpce
  have hconv4 : lookupName s4.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hs4env]
    n8v_lk
    exact hconv_c
  have hreason4 : lookupName s4.env "%reason" = some (.ptr reason) := by
    rw [hs4env]
    n8v_lk
    exact hreason_c
  have hoff4 : lookupName s4.env "%off" = some (.ptr off) := by
    rw [hs4env]
    n8v_lk
    exact hoff_c
  have hinc4 : lookupName s4.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs4env]
    n8v_lk
    exact hinc_c
  have hsub4 : lookupName s4.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hs4env]
    n8v_lk
    exact hsub_c
  have hlen4 : lookupName s4.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hs4env]
    n8v_lk
    exact hlen_c
  have hxj4 : lookupName s4.env "%xj" = some (.ptr xj) := by
    rw [hs4env]
    n8v_lk
    exact hxj_c
  have ha3_4 : lookupName s4.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [hs4env]
    n8v_lk
    exact ha3_c
  have hbytes4 : readBytes s4.mem p bs.length = some bs := by
    rw [hs4mem, hmem_c, hsbmem, hsamem, htmem]
    exact hbsmem
  have h1 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody t
      = runFuel flatValidateCalls j flatValidateBodyBody sa := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepa j]
  have h2 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sa
      = runFuel flatValidateCalls j flatValidateBodyBody sb := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepb j]
  have h4 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sc
      = runFuel flatValidateCalls j flatValidateBodyBody s4 := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep4 j]
  have hr1 := n8u_prefix_trans hrun3 h1
  have hr2 := n8u_prefix_trans hr1 h2
  have hr3 := n8u_prefix_trans hr2 hrun_c
  have hrall := n8u_prefix_trans hr3 h4
  refine ⟨s4, ?_, hs4pc, by rw [hs4mem, hmem_c, hsbmem, hsamem, htmem],
    by rw [hs4next, hnext_c, hsbnext, hsanext, htnext], ha3_4, hsub4, hconv4,
    hinc4, hlen4, hxj4, hreason4, hoff4, hbytes4⟩
  intro j
  simpa only [show 3 + 1 + 1 + 5 + 1 = 11 from by omega] using hrall j

/-- A high surrogate whose twelve-byte window is truncated. -/
theorem flatValidateBody_exec_surrogate_high
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    {hi : Nat} (hhex : hex4 bs (q - pos0 + 2) = some hi)
    (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF) (htrunc : bs.length < q - pos0 + 12) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hge6 : q - pos0 + 6 ≤ bs.length := by
    have := n8v_hex4_length (k := q - pos0 + 2) hhex
    omega
  obtain ⟨s4, hrun4, hs4pc, hs4mem, hs4next, ha3_4, hsub4, hconv4, hinc4, hlen4,
    hxj4, hreason4, hoff4, hbytes4⟩ :=
    n8v_prefix_to_ifend52 hhead hhyps hq hb hctl hc1 hge6
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hbs64 : bs.length < 2 ^ 64 := by
    have := hpos0len; omega
  have hi0 : q - pos0 + 2 < bs.length := by omega
  have hi1 : q - pos0 + 3 < bs.length := by omega
  have hi2 : q - pos0 + 4 < bs.length := by omega
  have hi3 : q - pos0 + 5 < bs.length := by omega
  obtain ⟨d0, hd0⟩ : ∃ d, bs[q - pos0 + 2]? = some d := by
    rw [List.getElem?_eq_getElem hi0]; exact ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, bs[q - pos0 + 3]? = some d := by
    rw [List.getElem?_eq_getElem hi1]; exact ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, bs[q - pos0 + 4]? = some d := by
    rw [List.getElem?_eq_getElem hi2]; exact ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, bs[q - pos0 + 5]? = some d := by
    rw [List.getElem?_eq_getElem hi3]; exact ⟨_, rfl⟩
  have hhex4 : hex4 bs (q - pos0 + 2) = hex4 [d0, d1, d2, d3] 0 := by
    simp [hex4, hd0, hd1, hd2, hd3]
  have hsome4 : hex4 [d0, d1, d2, d3] 0 = some hi := by
    rw [← hhex4]; exact hhex
  obtain ⟨v0, v1, v2, v3, h0, h1, h2, h3, hV⟩ := n8v_hex4_some_digits hsome4
  have hr0 : readBytes s4.mem ((p + (q - pos0)) + 2) 1 = some [d0] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd0
  have hr1 : readBytes s4.mem ((p + (q - pos0)) + 3) 1 = some [d1] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd1
  have hr2 : readBytes s4.mem ((p + (q - pos0)) + 4) 1 = some [d2] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd2
  have hr3 : readBytes s4.mem ((p + (q - pos0)) + 5) 1 = some [d3] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd3
  obtain ⟨n4, s5, hn4, hrun5', hs5pc, hs5pre, hs5mem, hs5next, hor5, h22, hi5,
    hcv5, hsub5, hlen5, hxj5, hreason5, hoff5, hhex5⟩ :=
    n8v_hex4_chain_some_keep (env := s4.env) (s := s4) (a := p + (q - pos0)) (k := k)
      (q := q) (pos0 := pos0) (lx := bs.length) (xj := xj) (reason := reason)
      (off := off) (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3)
      hs4pc ha3_4 hr0 hr1 hr2 hr3 hinc4 hconv4 hsub4 hlen4 hxj4 hreason4 hoff4
      h0 h1 h2 h3
  have hrun5 : ∀ j, runFuel flatValidateCalls (n4 + j) flatValidateBodyBody s4
      = runFuel flatValidateCalls j flatValidateBodyBody s5 := by
    intro j
    rw [← n8uStateAt_self s4]
    exact hrun5' j
  have hV' : v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 = hi := hV.symm
  have h22' : lookupName s5.env "%22" = some (.int 32 (0x0000d800#32)) := by
    rw [hV'] at h22
    rw [n8u_mask_high hhi.1 hhi.2] at h22
    exact h22
  let e5 : Env := n8uCells
    [("%Pivot34", .int 1 (evalICmp .slt (0x0000d800#32) (0x0000dc00#32)))] s5.env
  have hslt5 : BitVec.slt (0x0000d800#32) (0x0000dc00#32) = true := by decide
  have h22e5 : lookupName e5 "%22" = some (.int 32 (0x0000d800#32)) := by
    dsimp only [e5]; n8u_lk
  have hstepN' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s5.env s5) =
      .jump (n8uStateAt e5 { s5 with pc := "LeafBlock29", pre := some "NodeBlock33" }) := by
    rw [n8u_nodeBlock33_step s5.env s5 (0x0000d800#32) hs5pc h22']
    dsimp only
    rw [if_pos hslt5]
    rfl
  have hstepN : step flatValidateCalls flatValidateBodyBody s5 =
      .jump (n8uStateAt e5 { s5 with pc := "LeafBlock29", pre := some "NodeBlock33" }) := by
    simpa only [n8uStateAt_self] using hstepN'
  let s5L : State := { s5 with pc := "LeafBlock29", pre := some "NodeBlock33" }
  let e6 : Env := n8uCells
    [("%SwitchLeaf30", .int 1 (evalICmp .eq (0x0000d800#32) (0x0000d800#32)))] e5
  have hslt6 : (0x0000d800#32 : BitVec 32) = 0x0000d800#32 := by decide
  have hstepL' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
      .jump (n8uStateAt e6 { s5 with pc := "if.then61", pre := some "LeafBlock29" }) := by
    rw [n8u_leafBlock29_step e5 s5L (0x0000d800#32) rfl h22e5]
    dsimp only
    rw [if_pos hslt6]
    rfl
  let s5I : State := { s5 with pc := "if.then61", pre := some "LeafBlock29" }
  have hstepL : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
      .jump (n8uStateAt e6 s5I) := hstepL'
  have hsx : BitVec.ofNat 64 (q - pos0) + 0x000000000000000c#64
      = BitVec.ofNat 64 (q - pos0 + 12) := by
    rw [BitVec.ofNat_add_ofNat]
  have hult : BitVec.ult (BitVec.ofNat 64 bs.length)
      (BitVec.ofNat 64 (q - pos0) + 0x000000000000000c#64) = true := by
    rw [hsx]
    exact ult_ofNat64 bs.length (q - pos0 + 12) hbs64 (by omega) htrunc
  have hsub6 : lookupName e6 "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    dsimp only [e6, e5]; n8u_lk
  have hlen6 : lookupName e6 "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    dsimp only [e6, e5]; n8u_lk
  let e7 : Env := n8uCells
    [("%cmp63.not", .int 1 (evalICmp .ugt (BitVec.ofNat 64 (q - pos0)
        + 0x000000000000000c#64) (BitVec.ofNat 64 bs.length))),
     ("%add62", .int 64 (BitVec.ofNat 64 (q - pos0) + 0x000000000000000c#64))] e6
  have hstepI' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 s5I) =
      .jump (n8uStateAt e7 { s5 with pc := "cleanup134.sink.split", pre := some "if.then61" }) := by
    rw [n8u_ifThen61_step e6 s5I (BitVec.ofNat 64 (q - pos0)) (BitVec.ofNat 64 bs.length)
      rfl hsub6 hlen6]
    dsimp only
    rw [if_pos hult]
    rfl
  let s5S : State := { s5 with pc := "cleanup134.sink.split", pre := some "if.then61" }
  have hstepI : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 s5I) =
      .jump (n8uStateAt e7 s5S) := hstepI'
  have hconvS : lookupName e7 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    dsimp only [e7, e6, e5]; n8u_lk
  have hreasonS : lookupName e7 "%reason" = some (.ptr reason) := by
    dsimp only [e7, e6, e5]; n8u_lk
  have hoffS : lookupName e7 "%off" = some (.ptr off) := by
    dsimp only [e7, e6, e5]; n8u_lk
  have hincS : lookupName e7 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    dsimp only [e7, e6, e5]; n8u_lk
  have hincR : phiIncoming "if.then61"
      [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
       ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
       ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
       ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
       ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))]
      = some (.imm (.int 32 (0x00000008#32))) := by decide
  have hincC : phiIncoming "if.then61"
      [("if.end95.thread232", (Operand.reg "%inc")),
       ("if.end", (Operand.reg "%inc")),
       ("lor.lhs.false", (Operand.reg "%inc")),
       ("if.end8", (Operand.reg "%inc")),
       ("lor.lhs.false47", (Operand.reg "%inc")),
       ("if.else17.3.i", (Operand.reg "%inc")),
       ("if.else17.2.i", (Operand.reg "%inc")),
       ("if.else17.1.i", (Operand.reg "%inc")),
       ("if.else17.i", (Operand.reg "%inc")),
       ("if.then61", (Operand.reg "%inc")),
       ("land.lhs.true65", (Operand.reg "%inc")),
       ("land.lhs.true71", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc")),
       ("if.end106", (Operand.reg "%k.3")),
       ("LeafBlock", (Operand.reg "%inc")),
       ("LeafBlock1", (Operand.reg "%inc")),
       ("LeafBlock3", (Operand.reg "%inc")),
       ("LeafBlock5", (Operand.reg "%inc")),
       ("LeafBlock11", (Operand.reg "%inc")),
       ("LeafBlock13", (Operand.reg "%inc")),
       ("LeafBlock17", (Operand.reg "%inc")),
       ("LeafBlock19", (Operand.reg "%inc"))]
      = some (.reg "%inc") := by decide
  have hopS : evalOperand (n8uStateAt e7 s5S) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of e7 s5S "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hincS
  obtain ⟨s9, hstepS', hs9pc, hs9pre, hs9mem, hs9next, hs9env⟩ :=
    n8u_sink_split_step (env := e7) (s := s5S) (P := "if.then61")
      (rw := (0x00000008#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      rfl rfl hincR hincC hopS hq64 hconvS hreasonS hoffS
  have hstepS : step flatValidateCalls flatValidateBodyBody (n8uStateAt e7 s5S) =
      .jump s9 := hstepS'
  have hxj9 : lookupName s9.env "%xj" = some (.ptr xj) := by
    rw [hs9env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    dsimp only [e7, e6, e5]; n8u_lk
  have hinc9 : lookupName s9.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs9env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s10, hstepC', hs10mem⟩ :=
    n8u_cleanup134_step (env := s9.env) (s := s9) (j := k + 1) (xj := xj)
      hs9pc hs9pre hinc9 hxj9 (by omega)
  have hstepC : step flatValidateCalls flatValidateBodyBody s9 =
      .ret (some (.int 32 0)) s10 := by
    simpa only [n8uStateAt_self] using hstepC'
  let M' : Mem := writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off
    (natToBytes q 8)) xj (wordBytes 8 (k + 1))
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := rfl
  have hs10memM : s10.mem = M' := by
    rw [hM']
    rw [hs10mem, hs9mem, hs5mem, hs4mem, hmem]
    simp only [show (0x00000008#32).toNat = 8 from by decide]
  have hN : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s5
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e5 s5L) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepN j]
  have hL : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e5 s5L)
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e6 s5I) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepL j]
  have hI : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e6 s5I)
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e7 s5S) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepI j]
  have hS : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e7 s5S)
      = runFuel flatValidateCalls j flatValidateBodyBody s9 := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepS j]
  have hmain := n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans
    (n8u_prefix_trans (n8u_prefix_trans hrun4 hrun5) hN) hL) hI) hS
  have hrun : runFuel flatValidateCalls (11 + n4 + 5) flatValidateBodyBody s =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 11 + n4 + 5 = (11 + n4 + 1 + 1 + 1 + 1) + 1 from by omega]
    rw [hmain 1]
    simpa only [hs10memM] using hex_runFuel_ret_one hstepC
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb; omega
  have hse75 : simpleEscape (0x75 : UInt8) = none := by simp [simpleEscape]
  have htail : surrogateTail bs (q - pos0) hi = none := by
    unfold surrogateTail
    rw [if_neg]
    rintro ⟨-, -, hge, -, -⟩
    omega
  have hesc : escapeAtCp bs (q - pos0) = some (hi, 6) := by
    simp [escapeAtCp, hc1, hse75, hhex, htail]
  have hsur : IsSurrogateCp hi = true := (isSurrogateCp_iff hi).2 ⟨hhi.1, by omega⟩
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.unpairedSurrogate (q - pos0)) := by
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc, hsur]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc, hsur]
  have hbound : 11 + n4 + 5 ≤ 256 := by
    have := hn4; unfold flatValidateBodyArmBound at this; omega
  refine ⟨11 + n4 + 5, M', hbound, hrun, ?_⟩
  refine FlatValidateBodyExit.unpairedSurrogate M' (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    rw [hM']
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 8 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreo with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 8 4) (addr := reason)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 8 4))
        (natToBytes q 8) (addr := off)
  · rw [hM']
    rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 8 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_surrogate_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_surrogate_high

/-- A low surrogate whose four hex digits read a code point between `0xDC00` and
`0xDFFF`. -/
theorem flatValidateBody_exec_surrogate_low
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    {cp : Nat} (hhex : hex4 bs (q - pos0 + 2) = some cp)
    (hlo : 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hge6 : q - pos0 + 6 ≤ bs.length := by
    have := n8v_hex4_length (k := q - pos0 + 2) hhex
    omega
  obtain ⟨s4, hrun4, hs4pc, hs4mem, hs4next, ha3_4, hsub4, hconv4, hinc4, hlen4,
    hxj4, hreason4, hoff4, hbytes4⟩ :=
    n8v_prefix_to_ifend52 hhead hhyps hq hb hctl hc1 hge6
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hbs64 : bs.length < 2 ^ 64 := by
    have := hpos0len; omega
  have hi0 : q - pos0 + 2 < bs.length := by omega
  have hi1 : q - pos0 + 3 < bs.length := by omega
  have hi2 : q - pos0 + 4 < bs.length := by omega
  have hi3 : q - pos0 + 5 < bs.length := by omega
  obtain ⟨d0, hd0⟩ : ∃ d, bs[q - pos0 + 2]? = some d := by
    rw [List.getElem?_eq_getElem hi0]; exact ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, bs[q - pos0 + 3]? = some d := by
    rw [List.getElem?_eq_getElem hi1]; exact ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, bs[q - pos0 + 4]? = some d := by
    rw [List.getElem?_eq_getElem hi2]; exact ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, bs[q - pos0 + 5]? = some d := by
    rw [List.getElem?_eq_getElem hi3]; exact ⟨_, rfl⟩
  have hhex4 : hex4 bs (q - pos0 + 2) = hex4 [d0, d1, d2, d3] 0 := by
    simp [hex4, hd0, hd1, hd2, hd3]
  have hsome4 : hex4 [d0, d1, d2, d3] 0 = some cp := by
    rw [← hhex4]; exact hhex
  obtain ⟨v0, v1, v2, v3, h0, h1, h2, h3, hV⟩ := n8v_hex4_some_digits hsome4
  have hr0 : readBytes s4.mem ((p + (q - pos0)) + 2) 1 = some [d0] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd0
  have hr1 : readBytes s4.mem ((p + (q - pos0)) + 3) 1 = some [d1] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd1
  have hr2 : readBytes s4.mem ((p + (q - pos0)) + 4) 1 = some [d2] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd2
  have hr3 : readBytes s4.mem ((p + (q - pos0)) + 5) 1 = some [d3] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd3
  obtain ⟨n4, s5, hn4, hrun5', hs5pc, hs5pre, hs5mem, hs5next, hor5, h22, hi5,
    hcv5, hsub5, hlen5, hxj5, hreason5, hoff5, hhex5⟩ :=
    n8v_hex4_chain_some_keep (env := s4.env) (s := s4) (a := p + (q - pos0)) (k := k)
      (q := q) (pos0 := pos0) (lx := bs.length) (xj := xj) (reason := reason)
      (off := off) (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3)
      hs4pc ha3_4 hr0 hr1 hr2 hr3 hinc4 hconv4 hsub4 hlen4 hxj4 hreason4 hoff4
      h0 h1 h2 h3
  have hrun5 : ∀ j, runFuel flatValidateCalls (n4 + j) flatValidateBodyBody s4
      = runFuel flatValidateCalls j flatValidateBodyBody s5 := by
    intro j
    rw [← n8uStateAt_self s4]
    exact hrun5' j
  have hV' : v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 = cp := hV.symm
  have h22' : lookupName s5.env "%22" = some (.int 32 (0x0000dc00#32)) := by
    rw [hV'] at h22
    rw [n8u_mask_low hlo.1 hlo.2] at h22
    exact h22
  let e5 : Env := n8uCells
    [("%Pivot34", .int 1 (evalICmp .slt (0x0000dc00#32) (0x0000dc00#32)))] s5.env
  have hslt5 : BitVec.slt (0x0000dc00#32) (0x0000dc00#32) = false := by decide
  have h22e5 : lookupName e5 "%22" = some (.int 32 (0x0000dc00#32)) := by
    dsimp only [e5]; n8u_lk
  have hstepN' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s5.env s5) =
      .jump (n8uStateAt e5 { s5 with pc := "LeafBlock31", pre := some "NodeBlock33" }) := by
    rw [n8u_nodeBlock33_step s5.env s5 (0x0000dc00#32) hs5pc h22']
    dsimp only
    rw [if_neg (by rw [hslt5]; decide)]
    rfl
  let s5L : State := { s5 with pc := "LeafBlock31", pre := some "NodeBlock33" }
  have hstepN : step flatValidateCalls flatValidateBodyBody s5 = .jump (n8uStateAt e5 s5L) := by
    simpa only [n8uStateAt_self, s5L] using hstepN'
  let e6 : Env := n8uCells
    [("%SwitchLeaf32", .int 1 (evalICmp .eq (0x0000dc00#32) (0x0000dc00#32)))] e5
  have hslt6 : (0x0000dc00#32 : BitVec 32) = 0x0000dc00#32 := by decide
  have hstepL' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
      .jump (n8uStateAt e6 { s5 with pc := "cleanup134.sink.split", pre := some "LeafBlock31" }) := by
    rw [n8u_leafBlock31_step e5 s5L (0x0000dc00#32) rfl h22e5]
    dsimp only
    rw [if_pos hslt6]
    rfl
  let s5S : State := { s5 with pc := "cleanup134.sink.split", pre := some "LeafBlock31" }
  have hstepL : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
      .jump (n8uStateAt e6 s5S) := hstepL'
  have hconvS : lookupName e6 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    dsimp only [e6, e5]; n8u_lk
  have hreasonS : lookupName e6 "%reason" = some (.ptr reason) := by
    dsimp only [e6, e5]; n8u_lk
  have hoffS : lookupName e6 "%off" = some (.ptr off) := by
    dsimp only [e6, e5]; n8u_lk
  have hincS : lookupName e6 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    dsimp only [e6, e5]; n8u_lk
  have hincR : phiIncoming "LeafBlock31"
      [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
       ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
       ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
       ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
       ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))]
      = some (.imm (.int 32 (0x00000008#32))) := by decide
  have hincC : phiIncoming "LeafBlock31"
      [("if.end95.thread232", (Operand.reg "%inc")),
       ("if.end", (Operand.reg "%inc")),
       ("lor.lhs.false", (Operand.reg "%inc")),
       ("if.end8", (Operand.reg "%inc")),
       ("lor.lhs.false47", (Operand.reg "%inc")),
       ("if.else17.3.i", (Operand.reg "%inc")),
       ("if.else17.2.i", (Operand.reg "%inc")),
       ("if.else17.1.i", (Operand.reg "%inc")),
       ("if.else17.i", (Operand.reg "%inc")),
       ("if.then61", (Operand.reg "%inc")),
       ("land.lhs.true65", (Operand.reg "%inc")),
       ("land.lhs.true71", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc")),
       ("if.end106", (Operand.reg "%k.3")),
       ("LeafBlock", (Operand.reg "%inc")),
       ("LeafBlock1", (Operand.reg "%inc")),
       ("LeafBlock3", (Operand.reg "%inc")),
       ("LeafBlock5", (Operand.reg "%inc")),
       ("LeafBlock11", (Operand.reg "%inc")),
       ("LeafBlock13", (Operand.reg "%inc")),
       ("LeafBlock17", (Operand.reg "%inc")),
       ("LeafBlock19", (Operand.reg "%inc"))]
      = some (.reg "%inc") := by decide
  have hopS : evalOperand (n8uStateAt e6 s5S) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of e6 s5S "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hincS
  obtain ⟨s9, hstepS', hs9pc, hs9pre, hs9mem, hs9next, hs9env⟩ :=
    n8u_sink_split_step (env := e6) (s := s5S) (P := "LeafBlock31")
      (rw := (0x00000008#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      rfl rfl hincR hincC hopS hq64 hconvS hreasonS hoffS
  have hstepS : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 s5S) =
      .jump s9 := hstepS'
  have hxj9 : lookupName s9.env "%xj" = some (.ptr xj) := by
    rw [hs9env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    dsimp only [e6, e5]; n8u_lk
  have hinc9 : lookupName s9.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs9env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s10, hstepC', hs10mem⟩ :=
    n8u_cleanup134_step (env := s9.env) (s := s9) (j := k + 1) (xj := xj)
      hs9pc hs9pre hinc9 hxj9 (by omega)
  have hstepC : step flatValidateCalls flatValidateBodyBody s9 =
      .ret (some (.int 32 0)) s10 := by
    simpa only [n8uStateAt_self] using hstepC'
  let M' : Mem := writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off
    (natToBytes q 8)) xj (wordBytes 8 (k + 1))
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := rfl
  have hs5Smem : s5S.mem = s5.mem := rfl
  have hs10memM : s10.mem = M' := by
    rw [hM']
    rw [hs10mem, hs9mem, hs5Smem, hs5mem, hs4mem, hmem]
    simp only [show (0x00000008#32).toNat = 8 from by decide]
  have hN : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s5
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e5 s5L) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepN j]
  have hL : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e5 s5L)
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e6 s5S) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepL j]
  have hS : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e6 s5S)
      = runFuel flatValidateCalls j flatValidateBodyBody s9 := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepS j]
  have hmain := n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans
    (n8u_prefix_trans hrun4 hrun5) hN) hL) hS
  have hrun : runFuel flatValidateCalls (11 + n4 + 4) flatValidateBodyBody s =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 11 + n4 + 4 = (11 + n4 + 1 + 1 + 1) + 1 from by omega]
    rw [hmain 1]
    simpa only [hs10memM] using hex_runFuel_ret_one hstepC
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb; omega
  have hse75 : simpleEscape (0x75 : UInt8) = none := by simp [simpleEscape]
  have htail : surrogateTail bs (q - pos0) cp = none := by
    unfold surrogateTail
    rw [if_neg]
    rintro ⟨-, hle, -⟩
    omega
  have hesc : escapeAtCp bs (q - pos0) = some (cp, 6) := by
    simp [escapeAtCp, hc1, hse75, hhex, htail]
  have hsur : IsSurrogateCp cp = true := (isSurrogateCp_iff cp).2 ⟨by omega, hlo.2⟩
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.unpairedSurrogate (q - pos0)) := by
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc, hsur]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc, hsur]
  have hbound : 11 + n4 + 4 ≤ 256 := by
    have := hn4; unfold flatValidateBodyArmBound at this; omega
  refine ⟨11 + n4 + 4, M', hbound, hrun, ?_⟩
  refine FlatValidateBodyExit.unpairedSurrogate M' (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    rw [hM']
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 8 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreo with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 8 4) (addr := reason)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 8 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 8 4))
        (natToBytes q 8) (addr := off)
  · rw [hM']
    rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 8 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_surrogate_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_surrogate_low

/-- `a ||| b = 1` for one-bit vectors. -/
private theorem n8u_or_one_iff {a b : BitVec 1} : (a ||| b = 1) ↔ (a = 1 ∨ b = 1) := by
  have hcases : ∀ c : BitVec 1, c = 0 ∨ c = 1 := by
    intro c
    have hb : c = BitVec.ofNat 1 c.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hb]
    have hc : c.toNat < 2 := by simpa using c.isLt
    have hlt : c.toNat = 0 ∨ c.toNat = 1 := by omega
    rcases hlt with h | h <;> rw [h] <;> decide
  rcases hcases a with ha | ha <;> rcases hcases b with hb | hb <;>
    subst ha <;> subst hb <;> decide

/-- `ofBool b = 1` is `b = true`. -/
private theorem n8u_ofBool_eq_one {b : Bool} :
    (BitVec.ofBool b = (1 : BitVec 1)) ↔ b = true := by
  rw [← BitVec.ofBool_true, BitVec.ofBool_eq_iff_eq]

/-- The emitted noncharacter `if.end106` predicate, first disjunct. -/
private theorem n8u_nonchar_first (cp : BitVec 32) :
    (evalICmp .ult (cp + 0xffff0230#32) 0x00000020#32 = 1) ↔
      (0xFDD0 ≤ cp.toNat ∧ cp.toNat ≤ 0xFDEF) := by
  rw [show evalICmp .ult (cp + 0xffff0230#32) 0x00000020#32 =
      BitVec.ofBool (BitVec.ult (cp + 0xffff0230#32) 0x00000020#32) from rfl]
  rw [n8u_ofBool_eq_one, BitVec.ult_eq_decide, decide_eq_true_eq]
  have hadd : (cp + 0xffff0230#32).toNat = (cp.toNat + 0xFFFF0230) % 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb : (0x00000020#32).toNat = 0x20 := by decide
  rw [hadd, hb]
  by_cases h : cp.toNat < 0xFDD0
  · have hm : (cp.toNat + 0xFFFF0230) % 2 ^ 32 = cp.toNat + 0xFFFF0230 := by
      rw [show (2 : Nat) ^ 32 = 4294967296 from by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · have hn : 0xFDD0 ≤ cp.toNat := by omega
    have hm : (cp.toNat + 0xFFFF0230) % 2 ^ 32 = cp.toNat - 0xFDD0 := by
      have he : cp.toNat + 0xFFFF0230 = (cp.toNat - 0xFDD0) + 2 ^ 32 := by
        rw [show (2 : Nat) ^ 32 = 4294967296 from by decide]
        omega
      rw [he, Nat.add_mod_right]
      rw [show (2 : Nat) ^ 32 = 4294967296 from by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega

/-- Clearing bit 0 of `m < 0x10000`. -/
private theorem n8u_clear_bit0 (m : Nat) (hm : m < 0x10000) :
    m &&& 0xFFFE = m - m % 2 := by
  have hx' : m - m % 2 = 2 * (m / 2) := by
    have h := Nat.div_add_mod m 2
    omega
  have hdiv : (m &&& 0xFFFE) / 2 = m / 2 := by
    change (m &&& 0xFFFE) / 2 ^ 1 = m / 2 ^ 1
    rw [Nat.and_div_two_pow]
    have hm2 : 0xFFFE / 2 ^ 1 = 32767 := by decide
    rw [hm2, show (32767 : Nat) = 2 ^ 15 - 1 from by decide]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt]
    rw [show (2 : Nat) ^ 1 = 2 from by decide,
      show (2 : Nat) ^ 15 = 32768 from by decide]
    have h1 : m / 2 ≤ m := Nat.div_le_self m 2
    omega
  have hmod : (m &&& 0xFFFE) % 2 = 0 := by
    change (m &&& 0xFFFE) % 2 ^ 1 = 0
    rw [Nat.and_mod_two_pow]
    have hm2 : 0xFFFE % 2 ^ 1 = 0 := by decide
    rw [hm2, Nat.and_zero]
  calc m &&& 0xFFFE = 2 * ((m &&& 0xFFFE) / 2) + (m &&& 0xFFFE) % 2 :=
        (Nat.div_add_mod _ 2).symm
    _ = 2 * (m / 2) + 0 := by rw [hdiv, hmod]
    _ = m - m % 2 := by rw [← hx']; omega

/-- The emitted noncharacter `if.end106` predicate, second disjunct. -/
private theorem n8u_nonchar_second (cp : BitVec 32) :
    (evalICmp .eq (cp &&& 0x0000fffe#32) 0x0000fffe#32 = 1) ↔
      (cp.toNat % 0x10000 = 0xFFFE ∨ cp.toNat % 0x10000 = 0xFFFF) := by
  rw [show evalICmp .eq (cp &&& 0x0000fffe#32) 0x0000fffe#32 =
      BitVec.ofBool (cp &&& 0x0000fffe#32 = 0x0000fffe#32) from rfl]
  rw [n8u_ofBool_eq_one, decide_eq_true_eq]
  rw [BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (0xFFFE : Nat) % 2 ^ 32 = 0xFFFE from by decide]
  have hlt : cp.toNat &&& 0xFFFE < 2 ^ 16 := Nat.and_lt_two_pow _ (by decide)
  have hred : cp.toNat &&& 0xFFFE = (cp.toNat % 2 ^ 16) &&& 0xFFFE := by
    rw [← Nat.mod_eq_of_lt hlt, Nat.and_mod_two_pow,
      show (0xFFFE : Nat) % 2 ^ 16 = 0xFFFE from by decide]
  rw [hred]
  rw [show (2 : Nat) ^ 16 = 0x10000 from by decide]
  have hclear := n8u_clear_bit0 (cp.toNat % 0x10000) (Nat.mod_lt _ (by decide))
  rw [hclear]
  constructor
  · intro h
    have hm2 : cp.toNat % 0x10000 % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  · intro h
    rcases h with h | h <;> rw [h] <;> decide

/-- The emitted `if.end106` predicate is exactly `IsNoncharacter`. -/
private theorem n8u_noncharacter_test (cp : BitVec 32) (hcp : cp.toNat < 0x110000) :
    (((evalICmp .ult (cp + 0xffff0230#32) 0x00000020#32) |||
       (evalICmp .eq (cp &&& 0x0000fffe#32) 0x0000fffe#32)) = 1)
      ↔ IsNoncharacter cp.toNat = true := by
  have _ := hcp
  rw [n8u_or_one_iff, n8u_nonchar_first, n8u_nonchar_second]
  unfold IsNoncharacter
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- `if.end95`'s `%add92` arithmetic is the pair code point. -/
private theorem n8u_pair_cp {hi lo : Nat} (hhi : 0xD800 ≤ hi) (hhi2 : hi ≤ 0xDBFF)
    (hlo : 0xDC00 ≤ lo) (hlo2 : lo ≤ 0xDFFF) :
    (BitVec.ofNat 32 hi <<< 10) + 0xfca02400#32 + BitVec.ofNat 32 lo =
      BitVec.ofNat 32 (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) := by
  bv_omega

/-! ### `hex4` decomposition and four-byte reads -/

/-- A successful `hex4` exposes its four bytes and digit values. -/
private theorem tp_hex4_decomp {bs : List UInt8} {k hi : Nat} (h : hex4 bs k = some hi) :
    ∃ d0 d1 d2 d3 v0 v1 v2 v3,
      bs[k]? = some d0 ∧ bs[k + 1]? = some d1 ∧ bs[k + 2]? = some d2 ∧
      bs[k + 3]? = some d3 ∧ hexDigit d0 = some v0 ∧ hexDigit d1 = some v1 ∧
      hexDigit d2 = some v2 ∧ hexDigit d3 = some v3 ∧
      v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 = hi := by
  cases h0 : bs[k]? with
  | none => simp [hex4, h0] at h
  | some d0 =>
    cases h1 : bs[k + 1]? with
    | none => simp [hex4, h0, h1] at h
    | some d1 =>
      cases h2 : bs[k + 2]? with
      | none => simp [hex4, h0, h1, h2] at h
      | some d2 =>
        cases h3 : bs[k + 3]? with
        | none => simp [hex4, h0, h1, h2, h3] at h
        | some d3 =>
          cases hd0 : hexDigit d0 with
          | none => simp [hex4, h0, h1, h2, h3, hd0] at h
          | some v0 =>
            cases hd1 : hexDigit d1 with
            | none => simp [hex4, h0, h1, h2, h3, hd0, hd1] at h
            | some v1 =>
              cases hd2 : hexDigit d2 with
              | none => simp [hex4, h0, h1, h2, h3, hd0, hd1, hd2] at h
              | some v2 =>
                cases hd3 : hexDigit d3 with
                | none => simp [hex4, h0, h1, h2, h3, hd0, hd1, hd2, hd3] at h
                | some v3 =>
                  simp only [hex4, h0, h1, h2, h3, hd0, hd1, hd2, hd3,
                    Option.some.injEq] at h
                  exact ⟨d0, d1, d2, d3, v0, v1, v2, v3,
                    rfl, rfl, rfl, rfl, hd0, hd1, hd2, hd3, h⟩

/-- Four bytes present in `bs` read back as the four-byte list. -/
private theorem tp_readBytes_four {m : Mem} {bs : List UInt8} {p i : Nat}
    {d0 d1 d2 d3 : UInt8}
    (h : readBytes m p bs.length = some bs)
    (h0 : bs[i]? = some d0) (h1 : bs[i + 1]? = some d1)
    (h2 : bs[i + 2]? = some d2) (h3 : bs[i + 3]? = some d3) :
    readBytes m (p + i) 4 = some [d0, d1, d2, d3] := by
  have hi0 : i < bs.length := lt_length_of_getElem?_eq_some h0
  have hi1 : i + 1 < bs.length := lt_length_of_getElem?_eq_some h1
  have hi2 : i + 2 < bs.length := lt_length_of_getElem?_eq_some h2
  have hi3 : i + 3 < bs.length := lt_length_of_getElem?_eq_some h3
  have e0 : bs[i]'hi0 = d0 := by
    have h' := h0
    rw [List.getElem?_eq_getElem hi0] at h'
    exact Option.some.inj h'
  have e1 : bs[i + 1]'hi1 = d1 := by
    have h' := h1
    rw [List.getElem?_eq_getElem hi1] at h'
    exact Option.some.inj h'
  have e2 : bs[i + 2]'hi2 = d2 := by
    have h' := h2
    rw [List.getElem?_eq_getElem hi2] at h'
    exact Option.some.inj h'
  have e3 : bs[i + 3]'hi3 = d3 := by
    have h' := h3
    rw [List.getElem?_eq_getElem hi3] at h'
    exact Option.some.inj h'
  have d1' : bs.drop i = d0 :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi0, e0]
  have d2' : bs.drop (i + 1) = d1 :: bs.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons hi1, e1]
  have d3' : bs.drop (i + 2) = d2 :: bs.drop (i + 3) := by
    rw [List.drop_eq_getElem_cons hi2, e2]
  have d4' : bs.drop (i + 3) = d3 :: bs.drop (i + 4) := by
    rw [List.drop_eq_getElem_cons hi3, e3]
  have hds : (bs.drop i).take 4 = [d0, d1, d2, d3] := by
    rw [d1', d2', d3', d4']
    rfl
  exact n8_readBytes_four_at h (by omega) hds

/-- The lone-`\u` shape of `escapeAtCp`. -/
private theorem tp_escapeAtCp_lone {bs : List UInt8} {q hi : Nat}
    (hc1 : bs[q + 1]? = some 0x75) (hhex : hex4 bs (q + 2) = some hi)
    (htail : surrogateTail bs q hi = none) :
    escapeAtCp bs q = some (hi, 6) := by
  unfold escapeAtCp
  rw [hc1]
  have hse : simpleEscape (0x75 : UInt8) = none := by decide
  simp [hse, hhex, htail]

/-- The joined-pair shape of `escapeAtCp`. -/
private theorem tp_escapeAtCp_pair {bs : List UInt8} {q hi lo : Nat}
    (hc1 : bs[q + 1]? = some 0x75) (hhex : hex4 bs (q + 2) = some hi)
    (hhi1 : 0xD800 ≤ hi) (hhi2 : hi ≤ 0xDBFF)
    (hbs6 : bs[q + 6]? = some 0x5C) (hbs7 : bs[q + 7]? = some 0x75)
    (hlohex : hex4 bs (q + 8) = some lo) (hlo1 : 0xDC00 ≤ lo) (hlo2 : lo ≤ 0xDFFF) :
    escapeAtCp bs q = some (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00), 12) := by
  obtain ⟨a0, a1, a2, a3, w0, w1, w2, w3, g0, g1, g2, g3, -, -, -, -, -⟩ :=
    tp_hex4_decomp hlohex
  have h11 : bs[q + 11]? = some a3 := by
    have h' : bs[(q + 8) + 3]? = some a3 := g3
    rwa [show (q + 8) + 3 = q + 11 from by omega] at h'
  have hlt : q + 11 < bs.length := lt_length_of_getElem?_eq_some h11
  have hge : q + 12 ≤ bs.length := by omega
  unfold escapeAtCp
  rw [hc1]
  have hse : simpleEscape (0x75 : UInt8) = none := by decide
  simp [hse, hhex, surrogateTail, hhi1, hhi2, hge, hbs6, hbs7, hlohex, hlo1, hlo2]

/-- The four ways a high surrogate's second half can fail all give `surrogateTail = none`. -/
private theorem tp_surrogateTail_none {bs : List UInt8} {q hi : Nat}
    (hbad : bs[q + 6]? ≠ some 0x5C ∨ bs[q + 7]? ≠ some 0x75 ∨
      hex4 bs (q + 8) = none ∨
      ∃ lo, hex4 bs (q + 8) = some lo ∧ (lo < 0xDC00 ∨ 0xDFFF < lo))
    (hhi1 : 0xD800 ≤ hi) (hhi2 : hi ≤ 0xDBFF) :
    surrogateTail bs q hi = none := by
  unfold surrogateTail
  by_cases hcond : (0xD800 ≤ hi ∧ hi ≤ 0xDBFF ∧ q + 12 ≤ bs.length ∧
      bs[q + 6]? = some 0x5C ∧ bs[q + 7]? = some 0x75)
  · rw [if_pos hcond]
    obtain ⟨-, -, -, h6, h7⟩ := hcond
    rcases hbad with h | h | h | ⟨lo, hlo, hout⟩
    · exact absurd h6 h
    · exact absurd h7 h
    · simp [h]
    · simp only [hlo]
      by_cases hin : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
      · exfalso
        rcases hout with h | h <;> omega
      · simp [hin]
  · rw [if_neg hcond]

/-! ### Environment-prefix helpers -/

private theorem tp_n8uCells_append (C D : List (String × Value)) (env : Env) :
    n8uCells C (n8uCells D env) = n8uCells (C ++ D) env := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
      obtain ⟨k, v⟩ := c
      simp only [List.cons_append, n8uCells, ih]

private theorem tp_n8uCells_eq_append (C : List (String × Value)) (env : Env) :
    n8uCells C env = C ++ env := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
      obtain ⟨k, v⟩ := c
      simp only [List.cons_append, n8uCells, ih]

private theorem tp_not_mem_map {C : List (String × Value)} {W : List String} {n : String}
    (hC : ∀ x ∈ C, x.1 ∈ W) (hn : n ∉ W) : n ∉ C.map (·.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨x, hx, hx'⟩ := hm
  exact hn (hx' ▸ hC x hx)

/-- A lookup misses a `n8uCells` prefix that avoids its name in `W`. -/
private theorem tp_lookupName_cells {C : List (String × Value)} {env : Env} {n : String}
    {v : Value} {W : List String}
    (hC : ∀ x ∈ C, x.1 ∈ W) (hn : n ∉ W) (hv : lookupName env n = some v) :
    lookupName (n8uCells C env) n = some v := by
  rw [tp_n8uCells_eq_append,
    n8_lookupName_append_of_not_mem C env n (tp_not_mem_map hC hn)]
  exact hv

/-! ### Cells preserved across the `\u` digit chain -/

private def tpKeep (k q pos0 p xp xj reason off next bsLen psLen : Nat) :
    List (String × Value) :=
  [("%sub", .int 64 (BitVec.ofNat 64 (q - pos0))),
   ("%len", .int 64 (BitVec.ofNat 64 bsLen)),
   ("%inc", .int 64 (BitVec.ofNat 64 (k + 1))),
   ("%conv", .int 64 (BitVec.ofNat 64 q)),
   ("%arrayidx3", .ptr (p + (q - pos0))),
   ("%add48", .int 64 (BitVec.ofNat 64 (q - pos0 + 6))),
   ("%p", .ptr p),
   ("%xp", .ptr xp),
   ("%xj", .ptr xj),
   ("%reason", .ptr reason),
   ("%off", .ptr off),
   ("%lo", .ptr next),
   ("%pos0", .int 64 (BitVec.ofNat 64 pos0)),
   ("%add", .int 64 (BitVec.ofNat 64 (pos0 + bsLen))),
   ("%nxp", .int 64 (BitVec.ofNat 64 psLen)),
   ("%k.0267", .int 64 (BitVec.ofNat 64 k))]

private def tpChainNames : List String :=
  ["%or.cond.i", "%5", "%conv.i", "%4", "%add.ptr53",
   "%or.cond37.i", "%6", "%or.cond38.i", "%7",
   "%or.cond.1.i", "%9", "%conv.1.i", "%8", "%arrayidx.1.i", "%sub.i", "%.sink.i",
   "%or.cond37.1.i", "%10", "%or.cond38.1.i", "%11",
   "%or.cond.2.i", "%13", "%conv.2.i", "%12", "%arrayidx.2.i", "%sub.1.i",
   "%.sink60.i",
   "%or.cond37.2.i", "%14", "%or.cond38.2.i", "%15",
   "%or.cond.3.i", "%19", "%conv.3.i", "%18", "%arrayidx.3.i", "%or.2.i",
   "%shl.2.i", "%17", "%16", "%sub.2.i", "%.sink61.i",
   "%or.cond37.3.i", "%20", "%or.cond38.3.i", "%21",
   "%22", "%or.3.i", "%shl.3.i", "%sub.3.i", "%.sink62.i"]

private def tpClassNames : List String :=
  ["%or.cond37.i", "%6", "%or.cond38.i", "%7",
   "%or.cond37.1.i", "%10", "%or.cond38.1.i", "%11",
   "%or.cond37.2.i", "%14", "%or.cond38.2.i", "%15",
   "%or.cond37.3.i", "%20", "%or.cond38.3.i", "%21"]

private theorem tpKeep_avoid (k q pos0 p xp xj reason off next bsLen psLen : Nat) :
    ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bsLen psLen, y.1 ∉ tpChainNames := by
  intro y hy
  simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [tpChainNames]

private theorem tp_keep_state {s' : State} {pre : List (String × Value)} {base : Env}
    {keep : List (String × Value)}
    (he : s'.env = n8uCells pre base)
    (hpreW : ∀ z ∈ pre, z.1 ∈ tpChainNames)
    (havoid : ∀ y ∈ keep, y.1 ∉ tpChainNames)
    (hkeep : ∀ y ∈ keep, lookupName base y.1 = some y.2) :
    ∀ y ∈ keep, lookupName s'.env y.1 = some y.2 := by
  intro y hy
  have hmem : y.1 ∉ pre.map (·.1) := by
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨z, hz, hz'⟩ := hm
    exact havoid y hy (by rw [← hz']; exact hpreW z hz)
  rw [he, tp_n8uCells_eq_append, n8_lookupName_append_of_not_mem pre base y.1 hmem]
  exact hkeep y hy

private theorem tp_vals_state {s' : State} {pre : List (String × Value)} {base : Env}
    {n : String} {v : Value}
    (he : s'.env = n8uCells pre base) (hn : n ∉ pre.map (·.1))
    (h : lookupName base n = some v) : lookupName s'.env n = some v := by
  rw [he, tp_n8uCells_eq_append, n8_lookupName_append_of_not_mem pre base n hn]
  exact h

private theorem tp_classW {cls : List (String × Value)}
    (h : ∀ z ∈ cls, z.1 ∈ tpClassNames) : ∀ z ∈ cls, z.1 ∈ tpChainNames := by
  intro z hz
  have h1 := h z hz
  have h2 : ∀ n ∈ tpClassNames, n ∈ tpChainNames := by
    intro n hn
    simp only [tpClassNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp [tpChainNames]
  exact h2 z.1 h1

/-! ### The prefix to `if.end52` with all preserved cells -/

private theorem tp_prefix
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    {hi : Nat} (hhex : hex4 bs (q - pos0 + 2) = some hi) :
    ∃ (f : Nat) (t : State), f ≤ 32 ∧
      (∀ j, runFuel flatValidateCalls (f + j) flatValidateBodyBody s
        = runFuel flatValidateCalls j flatValidateBodyBody t) ∧
      t.pc = "if.end52" ∧ t.pre = some "lor.lhs.false47" ∧
      t.mem = s.mem ∧ t.next = s.next ∧
      readBytes t.mem p bs.length = some bs ∧
      lookupName t.env "%add48" = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 6))) ∧
      (∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName t.env y.1 = some y.2) := by
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hqle : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbs_s : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (ws := wordBytes 4 sl) (n := bs.length)
      (by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  have hxp_s : readBytes s.mem xp (4 * ps.length) = some (positionsBytes 4 ps) := by
    rw [hmem, n8_readBytes_writeBytes_apart (ws := wordBytes 4 sl) (n := 4 * ps.length)
      (by simpa [wordBytes, natToBytes_length] using hnxp2)]
    exact hxp0
  obtain ⟨s1, hstep1, h1pc, h1pre, h1mem, h1next, h1env⟩ :=
    n8_whileBody_step s hpc hpre hadd hxpv hxp_s hlist hq hqle hklt hpslt hpos0len
  have s1k : lookupName s1.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s1conv : lookupName s1.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s1add : lookupName s1.env "%add"
      = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hadd
  have s1p : lookupName s1.env "%p" = some (.ptr p) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have s1pos0 : lookupName s1.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have s1len : lookupName s1.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h1env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlenv
  obtain ⟨s2, hstep2, h2pc, h2pre, h2mem, h2next, h2env⟩ :=
    n8_ifEnd_step (bs := bs) (p := p) (q := q) (b := b) s1 h1pc s1k s1conv s1pos0 s1p
      (by rw [h1mem]; exact hbs_s) hb hpos0q hqle hctl
  have s2inc : lookupName s2.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s2sub : lookupName s2.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s2two : lookupName s2.env "%2" = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s2len : lookupName s2.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s1len
  have s2p : lookupName s2.env "%p" = some (.ptr p) := by
    rw [h2env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s1p
  have hb5 : b = 0x5C :=
    flatValidateBody_not_backslash_dead (List.mem_of_getElem? hq) hlist hb hctl
  obtain ⟨s3, hstep3, h3pc, h3pre, h3mem, h3next, h3env⟩ :=
    n8_ifEnd8_step (b := b) s2 h2pc s2two hb5
  have s3sub : lookupName s3.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2sub
  have s3len : lookupName s3.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2len
  have s3p : lookupName s3.env "%p" = some (.ptr p) := by
    rw [h3env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2p
  have hbs64 : bs.length < 2 ^ 64 := by omega
  obtain ⟨s4, hstep4, h4pc, h4pre, h4mem, h4next, h4env⟩ :=
    n8_lorLhsFalse_step (bs := bs) (pos0 := pos0) (q := q) s3 h3pc s3sub s3len hqle hbs64 hc1
  have s4p : lookupName s4.env "%p" = some (.ptr p) := by
    rw [h4env, h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s1p
  have s4add13 : lookupName s4.env "%add13"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
    rw [h4env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbsmem : readBytes s4.mem p bs.length = some bs := by
    rw [h4mem, h3mem, h2mem, h1mem]; exact hbs_s
  obtain ⟨s5, hstep5, h5pc, h5pre, h5mem, h5next, h5env⟩ :=
    n8_ifEnd17_step (bs := bs) (p := p) (pos0 := pos0) (q := q) s4 h4pc s4p s4add13
      hbsmem hqle hc1
  have s5three : lookupName s5.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    rw [h5env]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_self]
  have s5k : lookupName s5.env "%k.0267" = some (.int 64 (BitVec.ofNat 64 k)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s5inc : lookupName s5.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [h5env, h4env, h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s5conv : lookupName s5.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s5sub : lookupName s5.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h5env, h4env, h3env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact s2sub
  have s5a3 : lookupName s5.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [h5env, h4env, h3env, h2env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have s5xj : lookupName s5.env "%xj" = some (.ptr xj) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxjv
  have s5nxp : lookupName s5.env "%nxp" = some (.int 64 (BitVec.ofNat 64 ps.length)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hnxpv
  have s5p : lookupName s5.env "%p" = some (.ptr p) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpv
  have s5xp : lookupName s5.env "%xp" = some (.ptr xp) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxpv
  have s5reason : lookupName s5.env "%reason" = some (.ptr reason) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hreasonv
  have s5off : lookupName s5.env "%off" = some (.ptr off) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hoffv
  have s5lo : lookupName s5.env "%lo" = some (.ptr next) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlov
  have s5pos0 : lookupName s5.env "%pos0" = some (.int 64 (BitVec.ofNat 64 pos0)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hpos0v
  have s5len : lookupName s5.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hlenv
  have s5add : lookupName s5.env "%add"
      = some (.int 64 (BitVec.ofNat 64 (pos0 + bs.length))) := by
    rw [h5env, h4env, h3env, h2env, h1env]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hadd
  obtain ⟨s6, ds6, hrun6, h6pc, h6pre, h6mem, h6next, h6env, h6cells, h6three,
    h6sub, h6len, h6conv, h6inc, h6a3, h6p, h6xp, h6xj, h6reason, h6off, h6lo,
    h6pos0, h6add, h6nxp⟩ := n8_chain_to_lor47 s5 h5pc s5three
  have s6sub : lookupName s6.env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [h6sub]; exact s5sub
  have s6len : lookupName s6.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [h6len]; exact s5len
  obtain ⟨s7, hstep7, h7pre, h7mem, h7next, h7env, h7disj⟩ :=
    n8_lorLhsFalse47_step (bs := bs) (pos0 := pos0) (q := q) s6 h6pc s6sub s6len hqle hbs64
  have hge6 : q - pos0 + 6 ≤ bs.length := by
    obtain ⟨a0, a1, a2, a3, w0, w1, w2, w3, g0, g1, g2, g3, -, -, -, -, -⟩ :=
      tp_hex4_decomp hhex
    have hlt : q - pos0 + 5 < bs.length := lt_length_of_getElem?_eq_some g3
    omega
  have h7pc : s7.pc = "if.end52" := by
    rcases h7disj with ⟨hbad, -⟩ | ⟨-, hpc⟩
    · exfalso; omega
    · exact hpc
  have s7add48 : lookupName s7.env "%add48"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 6))) := by
    rw [h7env]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_self]
  have hkeep7 : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
      lookupName s7.env y.1 = some y.2 := by
    intro y hy
    simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6sub]; exact s5sub
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6len]; exact s5len
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6inc]; exact s5inc
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6conv]; exact s5conv
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6a3]; exact s5a3
    · exact s7add48
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6p]; exact s5p
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6xp]; exact s5xp
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6xj]; exact s5xj
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6reason]; exact s5reason
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6off]; exact s5off
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6lo]; exact s5lo
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6pos0]; exact s5pos0
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6add]; exact s5add
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6nxp]; exact s5nxp
    · rw [h7env, n8_lookupName_append_of_not_mem _ _ _ (by simp), h6env]
      rw [n8_lookupName_append_of_not_mem ds6 s5.env "%k.0267" (by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨z, hz, hz'⟩ := hm
        have hzW := h6cells z hz
        rw [hz'] at hzW
        simp [n8_chainCells] at hzW)]
      exact s5k
  have hs7 : readBytes s7.mem p bs.length = some bs := by
    rw [h7mem, h6mem, h5mem, h4mem, h3mem, h2mem, h1mem]; exact hbs_s
  have hrun5 : ∀ j, runFuel flatValidateCalls (5 + j) flatValidateBodyBody s
      = runFuel flatValidateCalls j flatValidateBodyBody s5 := by
    intro j
    rw [show 5 + j = (4 + j) + 1 from by omega, n8_runFuel_jump_succ hstep1]
    rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hstep2]
    rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hstep3]
    rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hstep4]
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep5]
  have hrun7 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s6
      = runFuel flatValidateCalls j flatValidateBodyBody s7 := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep7]
  refine ⟨11, s7, by omega, ?_, h7pc, h7pre,
    by rw [h7mem, h6mem, h5mem, h4mem, h3mem, h2mem, h1mem],
    by rw [h7next, h6next, h5next, h4next, h3next, h2next, h1next], hs7, s7add48, hkeep7⟩
  intro j
  rw [show 11 + j = 5 + (5 + 1) + j from by omega]
  exact n8u_prefix_trans hrun5 (n8u_prefix_trans hrun6 hrun7) j

private theorem tp_keep_state2 {s' : State} {pre : List (String × Value)} {base : Env}
    {keep : List (String × Value)}
    (he : s'.env = n8uCells pre base)
    (havoid : ∀ y ∈ keep, y.1 ∉ pre.map (·.1))
    (hkeep : ∀ y ∈ keep, lookupName base y.1 = some y.2) :
    ∀ y ∈ keep, lookupName s'.env y.1 = some y.2 := by
  intro y hy
  rw [he, tp_n8uCells_eq_append, n8_lookupName_append_of_not_mem pre base y.1 (havoid y hy)]
  exact hkeep y hy

private theorem tp_avoid_of_class {cls vals : List (String × Value)}
    (hcls : ∀ z ∈ cls, z.1 ∈ tpClassNames) (hvals : ∀ y ∈ vals, y.1 ∉ tpClassNames) :
    ∀ y ∈ vals, y.1 ∉ cls.map (·.1) := by
  intro y hy hm
  rw [List.mem_map] at hm
  obtain ⟨z, hz, hz'⟩ := hm
  exact hvals y hy (by rw [← hz']; exact hcls z hz)

/-- One digit of the `\u` chain: a digit block, its class test, and the preserved cells. -/
private theorem tp_digit
    (env : Env) (s : State) (x : BitVec 8) (d : UInt8) (v : Nat)
    (hxd : UInt8.ofBitVec x = d) (hhexd : hexDigit d = some v)
    (cells : List (String × Value))
    (nameD next nameE1 nameE2 sink : String)
    (d1r a1r c1r d2r a2r c2r : String)
    (is1 : List Instr) (term1 : Term) (is2 : List Instr) (term2 : Term)
    (hstep : step flatValidateCalls flatValidateBodyBody (n8uStateAt env s) =
      (if BitVec.ult (x + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells cells env) s next nameD)
       else .jump (n8uJ (n8uCells cells env) s nameE1 nameD)))
    (hfind1 : flatValidateBodyBody.findBlock nameE1 = some ⟨nameE1, is1, term1⟩)
    (his1 : is1 = [Instr.binop a1r (BinOp.add) 8 (.reg d1r) (.imm (.int 8 0x9f#8)),
                   Instr.icmp c1r (IPred.ult) 8 (.reg a1r) (.imm (.int 8 0x06#8))])
    (hterm1 : term1 = Term.condbr (.reg c1r) next nameE2)
    (hfind2 : flatValidateBodyBody.findBlock nameE2 = some ⟨nameE2, is2, term2⟩)
    (his2 : is2 = [Instr.binop a2r (BinOp.add) 8 (.reg d2r) (.imm (.int 8 0xbf#8)),
                   Instr.icmp c2r (IPred.ult) 8 (.reg a2r) (.imm (.int 8 0x06#8))])
    (hterm2 : term2 = Term.condbr (.reg c2r) next sink)
    (hd1 : lookupName (n8uCells cells env) d1r = some (.int 8 x))
    (hd2 : lookupName (n8uCells
        [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
         (a1r, .int 8 (x + 0x9f#8))] (n8uCells cells env)) d2r = some (.int 8 x))
    (phil : List (String × Operand)) (cD cE1 cE2 : BitVec 32)
    (hpD : phiIncoming nameD phil = some (.imm (.int 32 cD)))
    (hpE1 : phiIncoming nameE1 phil = some (.imm (.int 32 cE1)))
    (hpE2 : phiIncoming nameE2 phil = some (.imm (.int 32 cE2)))
    (hWcells : ∀ z ∈ cells, z.1 ∈ tpChainNames)
    (hclsB : ∀ z ∈ ([(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
        (a1r, .int 8 (x + 0x9f#8))] : List (String × Value)), z.1 ∈ tpClassNames)
    (hclsC : ∀ z ∈ ([(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
        (a2r, .int 8 (x + 0xbf#8))] : List (String × Value)), z.1 ∈ tpClassNames)
    (keep : List (String × Value))
    (hkeep : ∀ y ∈ keep, lookupName env y.1 = some y.2)
    (havoid : ∀ y ∈ keep, y.1 ∉ tpChainNames)
    (vals : List (String × Value))
    (hvals : ∀ y ∈ vals, lookupName (n8uCells cells env) y.1 = some y.2)
    (havoidV : ∀ y ∈ vals, y.1 ∉ tpClassNames)
    (hcD : BitVec.ult (x + 0xd0#8) 0x0a#8 = true →
      cD + BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 v)
    (hcE1 : BitVec.ult (x + 0xd0#8) 0x0a#8 = false →
      BitVec.ult (x + 0x9f#8) 0x06#8 = true →
      cE1 + BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 v)
    (hcE2 : BitVec.ult (x + 0xd0#8) 0x0a#8 = false →
      BitVec.ult (x + 0x9f#8) 0x06#8 = false →
      BitVec.ult (x + 0xbf#8) 0x06#8 = true →
      cE2 + BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 v) :
    ∃ (n : Nat) (P : String) (cx : BitVec 32) (s' : State),
      n ≤ 3 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = next ∧ s'.pre = some P ∧
      phiIncoming P phil = some (.imm (.int 32 cx)) ∧
      cx + BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 v ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      (∀ y ∈ keep, lookupName s'.env y.1 = some y.2) ∧
      (∀ y ∈ vals, lookupName s'.env y.1 = some y.2) := by
  have hcontr := n8u_hex_digit_contrib x v (by rw [hxd]; exact hhexd)
  have hclass : BitVec.ult (x + 0xd0#8) 0x0a#8 = true ∨
      (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (x + 0x9f#8) 0x06#8 = true) ∨
      (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (x + 0xbf#8) 0x06#8 = true) ∨
      (BitVec.ult (x + 0xd0#8) 0x0a#8 = false ∧
       BitVec.ult (x + 0x9f#8) 0x06#8 = false ∧
       BitVec.ult (x + 0xbf#8) 0x06#8 = false) := by
    rcases n8u_hexDigit_class x d hxd hhexd with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))
  rcases n8u_digit_route env s x cells nameD next nameE1 nameE2 sink d1r a1r c1r d2r a2r
      c2r is1 term1 is2 term2 hstep hfind1 his1 hterm1 hfind2 his2 hterm2 hd1 hd2 hclass with
    ⟨e, s', hrun, hs', he, hA⟩
    | ⟨e, s', hrun, hs', he, hB0, hB1⟩
    | ⟨e, s', hrun, hs', he, hC0, hC1, hC2⟩
    | ⟨e, s', hrun, hs', he, hD0, hD1, hD2⟩
  · subst s'
    refine ⟨1, nameD, cD, n8uJ e s next nameD, by omega, hrun, rfl, rfl, ?_, ?_, rfl,
      rfl, ?_, ?_⟩
    · rw [hpD]
    · exact hcD hA
    · intro y hy
      exact tp_keep_state (pre := cells) (s' := n8uJ e s next nameD) he hWcells havoid
        hkeep y hy
    · intro y hy
      rw [show (n8uJ e s next nameD).env = n8uCells cells env from he]
      exact hvals y hy
  · subst s'
    refine ⟨2, nameE1, cE1, n8uJ e s next nameE1, by omega, hrun, rfl, rfl, ?_, ?_, rfl,
      rfl, ?_, ?_⟩
    · rw [hpE1]
    · exact hcE1 hB0 hB1
    · intro y hy
      have he' : (n8uJ e s next nameE1).env
          = n8uCells ([(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
              (a1r, .int 8 (x + 0x9f#8))] ++ cells) env := by
        rw [show (n8uJ e s next nameE1).env = e from rfl, he, tp_n8uCells_append]
      exact tp_keep_state (pre := [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
          (a1r, .int 8 (x + 0x9f#8))] ++ cells) (s' := n8uJ e s next nameE1) he' (by
        intro z hz
        rcases List.mem_append.1 hz with h | h
        · exact tp_classW hclsB z h
        · exact hWcells z h) havoid hkeep y hy
    · intro y hy
      exact tp_keep_state2 (pre := [(c1r, .int 1 (evalICmp .ult (x + 0x9f#8) 0x06#8)),
          (a1r, .int 8 (x + 0x9f#8))]) (base := n8uCells cells env)
        (s' := n8uJ e s next nameE1) he
        (tp_avoid_of_class hclsB havoidV) hvals y hy
  · subst s'
    refine ⟨3, nameE2, cE2, n8uJ e s next nameE2, by omega, hrun, rfl, rfl, ?_, ?_, rfl,
      rfl, ?_, ?_⟩
    · rw [hpE2]
    · exact hcE2 hC0 hC1 hC2
    · intro y hy
      have he' : (n8uJ e s next nameE2).env
          = n8uCells ([(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
              (a2r, .int 8 (x + 0xbf#8))] ++ [(c1r, .int 1 (evalICmp .ult
                (x + 0x9f#8) 0x06#8)), (a1r, .int 8 (x + 0x9f#8))] ++ cells) env := by
        rw [show (n8uJ e s next nameE2).env = e from rfl, he, tp_n8uCells_append,
          tp_n8uCells_append]
      exact tp_keep_state (pre := [(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
          (a2r, .int 8 (x + 0xbf#8))] ++ [(c1r, .int 1 (evalICmp .ult
            (x + 0x9f#8) 0x06#8)), (a1r, .int 8 (x + 0x9f#8))] ++ cells)
        (s' := n8uJ e s next nameE2) he' (by
          intro z hz
          rcases List.mem_append.1 hz with h | h
          · rcases List.mem_append.1 h with h | h
            · exact tp_classW hclsC z h
            · exact tp_classW hclsB z h
          · exact hWcells z h) havoid hkeep y hy
    · intro y hy
      have he2 : (n8uJ e s next nameE2).env
          = n8uCells ([(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
              (a2r, .int 8 (x + 0xbf#8))] ++ [(c1r, .int 1 (evalICmp .ult
                (x + 0x9f#8) 0x06#8)), (a1r, .int 8 (x + 0x9f#8))])
              (n8uCells cells env) := by
        rw [show (n8uJ e s next nameE2).env = e from rfl, he, tp_n8uCells_append]
      have hcl : y.1 ∉ (([(c2r, .int 1 (evalICmp .ult (x + 0xbf#8) 0x06#8)),
          (a2r, .int 8 (x + 0xbf#8))] ++ [(c1r, .int 1 (evalICmp .ult
            (x + 0x9f#8) 0x06#8)), (a1r, .int 8 (x + 0x9f#8))]) :
            List (String × Value)).map (·.1) := by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨z, hz, hz'⟩ := hm
        rcases List.mem_append.1 hz with h | h
        · exact havoidV y hy (by rw [← hz']; exact hclsC z h)
        · exact havoidV y hy (by rw [← hz']; exact hclsB z h)
      rw [he2, tp_n8uCells_eq_append,
        n8_lookupName_append_of_not_mem _ (n8uCells cells env) y.1 hcl]
      exact hvals y hy
  · exact False.elim (n8u_hexDigit_ne_none x d hxd hhexd hD0 hD1 hD2)
private theorem n8u_not_surrogate {cp : Nat} (h : IsSurrogateCp cp = false) :
    ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by
  intro hc
  have ht := (isSurrogateCp_iff cp).2 hc
  rw [ht] at h
  exact Bool.noConfusion h
private theorem n8u_mask_nonsurrogate {cp : Nat} (hlt : cp < 0x10000)
    (hsur : IsSurrogateCp cp = false) :
    (BitVec.slt (BitVec.ofNat 32 cp &&& 0xfffffc00#32) 0x0000dc00#32 = true
      ↔ cp < 0xD800) ∧
      (BitVec.ofNat 32 cp &&& 0xfffffc00#32 ≠ 0x0000d800#32) ∧
      (BitVec.ofNat 32 cp &&& 0xfffffc00#32 ≠ 0x0000dc00#32) := by
  have hval : (BitVec.ofNat 32 cp &&& 0xfffffc00#32).toNat = cp - cp % 0x400 :=
    n8u_mask_toNat cp hlt
  have hns := n8u_not_surrogate hsur
  have hsp : cp % 0x400 < 0x400 := Nat.mod_lt cp (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have hm_lt : 2 * (BitVec.ofNat 32 cp &&& 0xfffffc00#32).toNat < 2 ^ 32 := by
      rw [hval]; omega
    have hcval : (0x0000dc00#32).toNat = 0xDC00 := by decide
    have hc_lt : 2 * (0x0000dc00#32).toNat < 2 ^ 32 := by rw [hcval]; decide
    have hsl : (BitVec.slt (BitVec.ofNat 32 cp &&& 0xfffffc00#32) 0x0000dc00#32 = true)
        ↔ ((BitVec.ofNat 32 cp &&& 0xfffffc00#32).toNat < 0xDC00) := by
      rw [BitVec.slt_eq_decide, decide_eq_true_eq,
        BitVec.toInt_eq_toNat_of_lt hm_lt, BitVec.toInt_eq_toNat_of_lt hc_lt]
      simp only [hcval, Int.ofNat_lt]
    rw [hsl]
    constructor
    · intro h
      apply Decidable.by_contra
      intro hge
      have hD : 0xD800 ≤ cp := by omega
      have hE : 0xE000 ≤ cp := by
        have : ¬ cp ≤ 0xDFFF := fun hle => hns ⟨hD, hle⟩
        omega
      have hmval : (BitVec.ofNat 32 cp &&& 0xfffffc00#32).toNat = 0x400 * (cp / 0x400) := by
        rw [hval]
        have hstep := congrArg (fun t => t - cp % 0x400) (Nat.div_add_mod cp 0x400)
        rw [← hstep, Nat.add_sub_cancel]
      rw [hmval] at h
      have hq : 0x38 ≤ cp / 0x400 := by omega
      omega
    · intro h
      have hle : cp - cp % 0x400 ≤ cp := Nat.sub_le _ _
      omega
  · intro heq
    have hval' : cp - cp % 0x400 = 0xD800 := by
      have h := congrArg BitVec.toNat heq
      simpa [hval, show (0x0000d800#32).toNat = 0xD800 from by decide] using h
    have hs : 0xD800 ≤ cp ∧ cp ≤ 0xDFFF := by omega
    exact hns hs
  · intro heq
    have hval' : cp - cp % 0x400 = 0xDC00 := by
      have h := congrArg BitVec.toNat heq
      simpa [hval, show (0x0000dc00#32).toNat = 0xDC00 from by decide] using h
    have hs : 0xD800 ≤ cp ∧ cp ≤ 0xDFFF := by omega
    exact hns hs


/-! ### The accepting lone-`\u` route -/

/-- The shared `\u` digit chain followed by the non-surrogate dispatch, the leaf's
false equality, and `if.end106`'s false edge: the run reaches `cleanup131` with the
cursor at `k + 1` and the slot untouched. -/
private theorem n8v_chain_cleanup
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    {hi : Nat} (hhex : hex4 bs (q - pos0 + 2) = some hi)
    (hsur : IsSurrogateCp hi = false) (hnc : IsNoncharacter hi = false) :
    ∃ (f : Nat) (s' : State), f + 1 ≤ 256 ∧
      (∀ n, runFuel flatValidateCalls (f + n) flatValidateBodyBody s
        = runFuel flatValidateCalls n flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl (k + 1) s' := by
  obtain ⟨d0, d1, d2, d3, v0, v1, v2, v3, hb0, hb1, hb2, hb3, hd0, hd1, hd2, hd3,
    hvsum⟩ := tp_hex4_decomp hhex
  obtain ⟨f0, s7, hf0, hrun0, h7pc, h7pre, h7mem, h7next, hs7, h7add48, h7keep⟩ :=
    tp_prefix hhead hhyps hq hb hctl hc1 hhex
  have hkA3 : lookupName s7.env "%arrayidx3" = some (.ptr (p + (q - pos0))) :=
    h7keep ("%arrayidx3", .ptr (p + (q - pos0))) (by simp [tpKeep])
  have hkLen : lookupName s7.env "%len" = some (.int 64 (BitVec.ofNat 64 bs.length)) :=
    h7keep ("%len", .int 64 (BitVec.ofNat 64 bs.length)) (by simp [tpKeep])
  have hra0 : readBytes s7.mem (p + (q - pos0) + 2) 1 = some [d0] := by
    have h := n8_readBytes_byte_of hs7 hb0
    rwa [show p + (q - pos0 + 2) = p + (q - pos0) + 2 from by omega] at h
  have hra1 : readBytes s7.mem (p + (q - pos0) + 3) 1 = some [d1] := by
    have h := n8_readBytes_byte_of hs7 hb1
    rwa [show p + (q - pos0 + 3) = p + (q - pos0) + 3 from by omega] at h
  have hra2 : readBytes s7.mem (p + (q - pos0) + 4) 1 = some [d2] := by
    have h := n8_readBytes_byte_of hs7 hb2
    rwa [show p + (q - pos0 + 4) = p + (q - pos0) + 4 from by omega] at h
  have hra3 : readBytes s7.mem (p + (q - pos0) + 5) 1 = some [d3] := by
    have h := n8_readBytes_byte_of hs7 hb3
    rwa [show p + (q - pos0 + 5) = p + (q - pos0) + 5 from by omega] at h
  have hx0 : UInt8.ofBitVec (BitVec.ofNat 8 d0.toNat) = d0 := n8u_ofBitVec_ofNat d0
  have hx1 : UInt8.ofBitVec (BitVec.ofNat 8 d1.toNat) = d1 := n8u_ofBitVec_ofNat d1
  have hx2 : UInt8.ofBitVec (BitVec.ofNat 8 d2.toNat) = d2 := n8u_ofBitVec_ofNat d2
  have hx3 : UInt8.ofBitVec (BitVec.ofNat 8 d3.toNat) = d3 := n8u_ofBitVec_ofNat d3
  have hn0 : (BitVec.ofNat 8 d0.toNat).toNat = d0.toNat := n8u_ofNat8_toNat d0
  have hn1 : (BitVec.ofNat 8 d1.toNat).toNat = d1.toNat := n8u_ofNat8_toNat d1
  have hn2 : (BitVec.ofNat 8 d2.toNat).toNat = d2.toNat := n8u_ofNat8_toNat d2
  have hn3 : (BitVec.ofNat 8 d3.toNat).toNat = d3.toNat := n8u_ofNat8_toNat d3
  have hc0 := n8u_hex_digit_contrib (BitVec.ofNat 8 d0.toNat) v0 (by rw [hx0]; exact hd0)
  have hc1' := n8u_hex_digit_contrib (BitVec.ofNat 8 d1.toNat) v1 (by rw [hx1]; exact hd1)
  have hc2' := n8u_hex_digit_contrib (BitVec.ofNat 8 d2.toNat) v2 (by rw [hx2]; exact hd2)
  have hc3' := n8u_hex_digit_contrib (BitVec.ofNat 8 d3.toNat) v3 (by rw [hx3]; exact hd3)
  -- digit 0
  have hstep0 : step flatValidateCalls flatValidateBodyBody (n8uStateAt s7.env s7) =
      (if BitVec.ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (p + (q - pos0) + 2))] s7.env) s7 "for.inc.i" "if.end52")
       else .jump (n8uJ (n8uCells
           [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
            ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
            ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
            ("%add.ptr53", .ptr (p + (q - pos0) + 2))] s7.env) s7 "if.else.i" "if.end52")) := by
    rw [← n8uStateAt_self s7]
    exact n8u_ifEnd52_step s7.env s7 (p + (q - pos0)) d0 h7pc hkA3 hra0
  obtain ⟨n0, P0, cx0, s0, hn0', hrun0', hs0pc, hs0pre, hphi0, hcontr0, hs0mem, hs0next,
    hkeep0, hvals0⟩ :=
    tp_digit s7.env s7 (BitVec.ofNat 8 d0.toNat) d0 v0 hx0 hd0
      [("%or.cond.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d0.toNat + 0xd0#8) 0x0a#8)),
       ("%5", .int 8 (BitVec.ofNat 8 d0.toNat + 0xd0#8)),
       ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
       ("%4", .int 8 (BitVec.ofNat 8 d0.toNat)),
       ("%add.ptr53", .ptr (p + (q - pos0) + 2))]
      "if.end52" "for.inc.i" "if.else.i" "if.else17.i" "cleanup134.sink.split"
      "%4" "%6" "%or.cond37.i" "%4" "%7" "%or.cond38.i" _ _ _ _ hstep0
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else_i) (by rfl) (by rfl)
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_i) (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk)
      [("if.end52", .imm (.int 32 0xffffffd0#32)),
       ("if.else.i", .imm (.int 32 0xffffffa9#32)),
       ("if.else17.i", .imm (.int 32 0xffffffc9#32))]
      0xffffffd0#32 0xffffffa9#32 0xffffffc9#32 (by decide) (by decide) (by decide)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [tpChainNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (tpKeep k q pos0 p xp xj reason off next bs.length ps.length) h7keep
      (tpKeep_avoid k q pos0 p xp xj reason off next bs.length ps.length)
      [("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat))]
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        n8u_lk)
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl
        simp [tpClassNames])
      (fun h => by rw [if_pos h] at hc0; exact hc0)
      (fun h1 h2 => by rw [if_neg (by rw [h1]; decide), if_pos h2] at hc0; exact hc0)
      (fun h1 h2 h3 => by
        rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)] at hc0; exact hc0)
  have hv0 : lookupName s0.env "%conv.i"
      = some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)) :=
      hvals0 ("%conv.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)) (by simp)
  have hs0v : cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat
      = BitVec.ofNat 32 v0 := hcontr0
  -- digit 1
  have hstep1 : step flatValidateCalls flatValidateBodyBody (n8uStateAt s0.env s0) =
      (if BitVec.ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
            ("%arrayidx.1.i", .ptr (p + (q - pos0) + 3)),
            ("%sub.i", .int 32 (cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%.sink.i", .int 32 cx0)] s0.env) s0 "for.inc.1.i" "for.inc.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
            ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
            ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
            ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
            ("%arrayidx.1.i", .ptr (p + (q - pos0) + 3)),
            ("%sub.i", .int 32 (cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
            ("%.sink.i", .int 32 cx0)] s0.env) s0 "if.else.1.i" "for.inc.i")) := by
    rw [← n8uStateAt_self s0]
    exact n8u_forIncI_step s0.env s0 P0 cx0
      (BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat) d1 (p + (q - pos0))
      hs0pc hs0pre hphi0 hv0 (hkeep0 ("%arrayidx3", .ptr (p + (q - pos0))) (by simp [tpKeep])) (by rw [hs0mem]; exact hra1)
  obtain ⟨n1, P1, cx1, s1, hn1', hrun1', hs1pc, hs1pre, hphi1, hcontr1, hs1mem, hs1next,
    hkeep1, hvals1⟩ :=
    tp_digit s0.env s0 (BitVec.ofNat 8 d1.toNat) d1 v1 hx1 hd1
      [("%or.cond.1.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d1.toNat + 0xd0#8) 0x0a#8)),
       ("%9", .int 8 (BitVec.ofNat 8 d1.toNat + 0xd0#8)),
       ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%8", .int 8 (BitVec.ofNat 8 d1.toNat)),
       ("%arrayidx.1.i", .ptr (p + (q - pos0) + 3)),
       ("%sub.i", .int 32 (cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
       ("%.sink.i", .int 32 cx0)]
      "for.inc.i" "for.inc.1.i" "if.else.1.i" "if.else17.1.i" "cleanup134.sink.split"
      "%8" "%10" "%or.cond37.1.i" "%8" "%11" "%or.cond38.1.i" _ _ _ _ hstep1
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else_1_i) (by rfl) (by rfl)
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_1_i) (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk)
      [("if.else17.1.i", .imm (.int 32 0xffffffc9#32)),
       ("if.else.1.i", .imm (.int 32 0xffffffa9#32)),
       ("for.inc.i", .imm (.int 32 0xffffffd0#32))]
      0xffffffd0#32 0xffffffa9#32 0xffffffc9#32 (by decide) (by decide) (by decide)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tpChainNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (tpKeep k q pos0 p xp xj reason off next bs.length ps.length) hkeep0
      (tpKeep_avoid k q pos0 p xp xj reason off next bs.length ps.length)
      [("%sub.i", .int 32 (cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
       ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat))]
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> n8u_lk)
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [tpClassNames])
      (fun h => by rw [if_pos h] at hc1'; exact hc1')
      (fun h1 h2 => by rw [if_neg (by rw [h1]; decide), if_pos h2] at hc1'; exact hc1')
      (fun h1 h2 h3 => by
        rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)] at hc1'; exact hc1')
  have hv1 : lookupName s1.env "%conv.1.i"
      = some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)) :=
      hvals1 ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)) (by simp)
  have hsub1 : lookupName s1.env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)) := by
    have h := hvals1 _ (by simp : (("%sub.i", .int 32 (cx0 + BitVec.ofNat 32
      (BitVec.ofNat 8 d0.toNat).toNat)) : String × Value) ∈
        [("%sub.i", .int 32 (cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)),
         ("%conv.1.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat))])
    rw [show (cx0 + BitVec.ofNat 32 (BitVec.ofNat 8 d0.toNat).toNat)
      = BitVec.ofNat 32 v0 from hs0v] at h
    exact h
  -- digit 2
  have hstep2 : step flatValidateCalls flatValidateBodyBody (n8uStateAt s1.env s1) =
      (if BitVec.ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d2.toNat)),
            ("%arrayidx.2.i", .ptr (p + (q - pos0) + 4)),
            ("%sub.1.i", .int 32 (cx1 + BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
            ("%.sink60.i", .int 32 cx1)] s1.env) s1 "for.inc.2.i" "for.inc.1.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
            ("%13", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
            ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
            ("%12", .int 8 (BitVec.ofNat 8 d2.toNat)),
            ("%arrayidx.2.i", .ptr (p + (q - pos0) + 4)),
            ("%sub.1.i", .int 32 (cx1 + BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
            ("%.sink60.i", .int 32 cx1)] s1.env) s1 "if.else.2.i" "for.inc.1.i")) := by
    rw [← n8uStateAt_self s1]
    exact n8u_forInc1I_step s1.env s1 P1 cx1
      (BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat) d2 (p + (q - pos0))
      hs1pc hs1pre hphi1 hv1 (hkeep1 ("%arrayidx3", .ptr (p + (q - pos0))) (by simp [tpKeep]))
      (by rw [hs1mem, hs0mem]; exact hra2)
  obtain ⟨n2, P2, cx2, s2, hn2', hrun2', hs2pc, hs2pre, hphi2, hcontr2, hs2mem, hs2next,
    hkeep2, hvals2⟩ :=
    tp_digit s1.env s1 (BitVec.ofNat 8 d2.toNat) d2 v2 hx2 hd2
      [("%or.cond.2.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d2.toNat + 0xd0#8) 0x0a#8)),
       ("%13", .int 8 (BitVec.ofNat 8 d2.toNat + 0xd0#8)),
       ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
       ("%12", .int 8 (BitVec.ofNat 8 d2.toNat)),
       ("%arrayidx.2.i", .ptr (p + (q - pos0) + 4)),
       ("%sub.1.i", .int 32 (cx1 + BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%.sink60.i", .int 32 cx1)]
      "for.inc.1.i" "for.inc.2.i" "if.else.2.i" "if.else17.2.i" "cleanup134.sink.split"
      "%12" "%14" "%or.cond37.2.i" "%12" "%15" "%or.cond38.2.i" _ _ _ _ hstep2
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else_2_i) (by rfl) (by rfl)
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_2_i) (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk)
      [("if.else17.2.i", .imm (.int 32 0xffffffc9#32)),
       ("if.else.2.i", .imm (.int 32 0xffffffa9#32)),
       ("for.inc.1.i", .imm (.int 32 0xffffffd0#32))]
      0xffffffd0#32 0xffffffa9#32 0xffffffc9#32 (by decide) (by decide) (by decide)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tpChainNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (tpKeep k q pos0 p xp xj reason off next bs.length ps.length) hkeep1
      (tpKeep_avoid k q pos0 p xp xj reason off next bs.length ps.length)
      [("%sub.i", .int 32 (BitVec.ofNat 32 v0)),
       ("%sub.1.i", .int 32 (cx1 + BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)),
       ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))]
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · rw [tp_n8uCells_eq_append, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
          exact hsub1
        · n8u_lk
        · n8u_lk)
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [tpClassNames])
      (fun h => by rw [if_pos h] at hc2'; exact hc2')
      (fun h1 h2 => by rw [if_neg (by rw [h1]; decide), if_pos h2] at hc2'; exact hc2')
      (fun h1 h2 h3 => by
        rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)] at hc2'; exact hc2')
  have hv2 : lookupName s2.env "%conv.2.i"
      = some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) :=
      hvals2 ("%conv.2.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) (by simp)
  have hsub2 : lookupName s2.env "%sub.1.i" = some (.int 32 (BitVec.ofNat 32 v1)) := by
    have h := hvals2 ("%sub.1.i", .int 32 (cx1 + BitVec.ofNat 32
      (BitVec.ofNat 8 d1.toNat).toNat)) (by simp)
    rw [show (cx1 + BitVec.ofNat 32 (BitVec.ofNat 8 d1.toNat).toNat)
      = BitVec.ofNat 32 v1 from hcontr1] at h
    exact h
  have hsub1s2 : lookupName s2.env "%sub.i" = some (.int 32 (BitVec.ofNat 32 v0)) :=
    hvals2 ("%sub.i", .int 32 (BitVec.ofNat 32 v0)) (by simp)
  -- digit 3
  have hstep3 : step flatValidateCalls flatValidateBodyBody (n8uStateAt s2.env s2) =
      (if BitVec.ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8 then
         .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (p + (q - pos0) + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
            ("%.sink61.i", .int 32 cx2)] s2.env) s2 "if.end56" "for.inc.2.i")
       else .jump (n8uJ (n8uCells
           [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
            ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
            ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
            ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
            ("%arrayidx.3.i", .ptr (p + (q - pos0) + 5)),
            ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))),
            ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
            ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
            ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
            ("%sub.2.i", .int 32 (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
            ("%.sink61.i", .int 32 cx2)] s2.env) s2 "if.else.3.i" "for.inc.2.i")) := by
    rw [← n8uStateAt_self s2]
    exact n8u_forInc2I_step s2.env s2 P2 cx2
      (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat) (BitVec.ofNat 32 v0)
      (BitVec.ofNat 32 v1) d3 (p + (q - pos0))
      hs2pc hs2pre hphi2 hv2 hsub1s2 hsub2 (hkeep2 ("%arrayidx3", .ptr (p + (q - pos0))) (by simp [tpKeep]))
      (by rw [hs2mem, hs1mem, hs0mem]; exact hra3)
  obtain ⟨n3, P3, cx3, s3, hn3', hrun3', hs3pc, hs3pre, hphi3, hcontr3, hs3mem, hs3next,
    hkeep3, hvals3⟩ :=
    tp_digit s2.env s2 (BitVec.ofNat 8 d3.toNat) d3 v3 hx3 hd3
      [("%or.cond.3.i", .int 1 (evalICmp .ult (BitVec.ofNat 8 d3.toNat + 0xd0#8) 0x0a#8)),
       ("%19", .int 8 (BitVec.ofNat 8 d3.toNat + 0xd0#8)),
       ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)),
       ("%18", .int 8 (BitVec.ofNat 8 d3.toNat)),
       ("%arrayidx.3.i", .ptr (p + (q - pos0) + 5)),
       ("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
         (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))),
       ("%shl.2.i", .int 32 ((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8))),
       ("%17", .int 32 (BitVec.ofNat 32 v1 <<< 4)),
       ("%16", .int 32 (BitVec.ofNat 32 v0 <<< 8)),
       ("%sub.2.i", .int 32 (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)),
       ("%.sink61.i", .int 32 cx2)]
      "for.inc.2.i" "if.end56" "if.else.3.i" "if.else17.3.i" "cleanup134.sink.split"
      "%18" "%20" "%or.cond37.3.i" "%18" "%21" "%or.cond38.3.i" _ _ _ _ hstep3
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else_3_i) (by rfl) (by rfl)
      (JsonTapeValidateIR.flatValidateBody_findBlock_if_else17_3_i) (by rfl) (by rfl)
      (by n8u_lk) (by n8u_lk)
      [("if.else17.3.i", .imm (.int 32 0xffffffc9#32)),
       ("if.else.3.i", .imm (.int 32 0xffffffa9#32)),
       ("for.inc.2.i", .imm (.int 32 0xffffffd0#32))]
      0xffffffd0#32 0xffffffa9#32 0xffffffc9#32 (by decide) (by decide) (by decide)
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp [tpChainNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [tpClassNames])
      (tpKeep k q pos0 p xp xj reason off next bs.length ps.length) hkeep2
      (tpKeep_avoid k q pos0 p xp xj reason off next bs.length ps.length)
      [("%or.2.i", .int 32 (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))),
       ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))]
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> n8u_lk)
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [tpClassNames])
      (fun h => by rw [if_pos h] at hc3'; exact hc3')
      (fun h1 h2 => by rw [if_neg (by rw [h1]; decide), if_pos h2] at hc3'; exact hc3')
      (fun h1 h2 h3 => by
        rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)] at hc3'; exact hc3')
  have hconv3 : lookupName s3.env "%conv.3.i"
      = some (.int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) :=
      hvals3 ("%conv.3.i", .int 32 (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) (by simp)
  have hor2v : lookupName s3.env "%or.2.i" = some (.int 32
      (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
        (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))) :=
      hvals3 ("%or.2.i", .int 32
        (((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))) (by simp)
  -- if.end56
  have hstep4 : step flatValidateCalls flatValidateBodyBody (n8uStateAt s3.env s3) =
      (let e : Env := n8uCells
        [("%22", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&&
            0xfffffc00#32)),
         ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
         ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
         ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
         ("%.sink62.i", .int 32 cx3)] s3.env
       let st : State := n8uStateAt e s3
       .jump { st with pc := "NodeBlock33", pre := some "if.end56" }) := by
    rw [← n8uStateAt_self s3]
    exact n8u_ifEnd56_step s3.env s3 P3 cx3
      (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)
      ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
        (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)))
      hs3pc hs3pre hphi3 hconv3 hor2v
  have hc3W : ∀ z ∈ ([("%22", .int 32 (((cx3 + BitVec.ofNat 32
        (BitVec.ofNat 8 d3.toNat).toNat) ||| ((((BitVec.ofNat 32 v1 <<< 4) |||
          (BitVec.ofNat 32 v0 <<< 8)) ||| (cx2 + BitVec.ofNat 32
            (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&& 0xfffffc00#32)),
      ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
        ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
      ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
        (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
      ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
      ("%.sink62.i", .int 32 cx3)] : List (String × Value)), z.1 ∈ tpChainNames := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [tpChainNames]
  /- have he4 : (let e : Env := n8uCells
        [("%22", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&&
            0xfffffc00#32)),
         ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
         ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
         ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
         ("%.sink62.i", .int 32 cx3)] s3.env;
       let st : State := n8uStateAt e s3;
       ({ st with pc := "NodeBlock33", pre := some "if.end56" } : State)).env
      = n8uCells [("%22", .int 32 (((cx3 + BitVec.ofNat 32
          (BitVec.ofNat 8 d3.toNat).toNat) ||| ((((BitVec.ofNat 32 v1 <<< 4) |||
            (BitVec.ofNat 32 v0 <<< 8)) ||| (cx2 + BitVec.ofNat 32
              (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&& 0xfffffc00#32)),
        ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
          ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
            (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
        ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
        ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
        ("%.sink62.i", .int 32 cx3)] s3.env := rfl -/
  let s4 : State := { n8uStateAt (n8uCells
        [("%22", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&&
            0xfffffc00#32)),
         ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
         ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
         ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
         ("%.sink62.i", .int 32 cx3)] s3.env) s3 with
      pc := "NodeBlock33", pre := some "if.end56" }
  have hkeep4 : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
      lookupName s4.env y.1 = some y.2 := by
    intro y hy
    exact tp_keep_state (pre := [("%22", .int 32 (((cx3 + BitVec.ofNat 32
        (BitVec.ofNat 8 d3.toNat).toNat) ||| ((((BitVec.ofNat 32 v1 <<< 4) |||
          (BitVec.ofNat 32 v0 <<< 8)) ||| (cx2 + BitVec.ofNat 32
            (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&& 0xfffffc00#32)),
      ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
        ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
      ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
        (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
      ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
      ("%.sink62.i", .int 32 cx3)]) (base := s3.env) (s' := s4) (by rfl) hc3W
      (tpKeep_avoid k q pos0 p xp xj reason off next bs.length ps.length) hkeep3 y hy
  have hstep4' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s3.env s3) =
      .jump s4 := hstep4
  have hval3 : ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
      (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
        (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))) <<< 4))
      = BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) :=
    n8u_or3_of_contrib v0 v1 v2 v3 cx2
      (BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat) cx3
      (BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) hcontr2 hcontr3
      (n8u_hexDigit_lt hd0) (n8u_hexDigit_lt hd1) (n8u_hexDigit_lt hd2)
      (n8u_hexDigit_lt hd3)
  have hor3 : lookupName s4.env "%or.3.i" = some (.int 32 (BitVec.ofNat 32 hi)) := by
    rw [show s4.env = n8uCells
        [("%22", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&&
            0xfffffc00#32)),
         ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
         ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
         ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
         ("%.sink62.i", .int 32 cx3)] s3.env from rfl]
    rw [show ((((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) |||
        (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))) <<< 4)))
        = BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3) from hval3]
    rw [show BitVec.ofNat 32 (v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3)
      = BitVec.ofNat 32 hi from by rw [← hvsum]]
    n8u_lk
  have h22raw : lookupName s4.env "%22" = some (.int 32
      (BitVec.ofNat 32 hi &&& 0xfffffc00#32)) := by
    rw [show s4.env = n8uCells
        [("%22", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)) &&&
            0xfffffc00#32)),
         ("%or.3.i", .int 32 (((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat) |||
            ((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4)))),
         ("%shl.3.i", .int 32 (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
              (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat)) <<< 4))),
         ("%sub.3.i", .int 32 ((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat))),
         ("%.sink62.i", .int 32 cx3)] s3.env from rfl]
    rw [show ((((cx3 + BitVec.ofNat 32 (BitVec.ofNat 8 d3.toNat).toNat)) |||
        (((((BitVec.ofNat 32 v1 <<< 4) ||| (BitVec.ofNat 32 v0 <<< 8)) |||
          (cx2 + BitVec.ofNat 32 (BitVec.ofNat 8 d2.toNat).toNat))) <<< 4)) &&&
        0xfffffc00#32)
        = BitVec.ofNat 32 hi &&& 0xfffffc00#32 from by rw [hval3, ← hvsum]]
    n8u_lk
  let cx : BitVec 32 := BitVec.ofNat 32 hi &&& 0xfffffc00#32
  have h22 : lookupName s4.env "%22" = some (.int 32 cx) := h22raw
  have hlt16 : hi < 0x10000 := by
    have h0 := n8u_hexDigit_lt hd0
    have h1 := n8u_hexDigit_lt hd1
    have h2 := n8u_hexDigit_lt hd2
    have h3 := n8u_hexDigit_lt hd3
    omega
  obtain ⟨hsltiff, hne8, hneC⟩ := n8u_mask_nonsurrogate hlt16 hsur
  have hcp32 : hi < 2 ^ 32 := by omega
  have hcpn : (BitVec.ofNat 32 hi).toNat = hi := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hcp32
  have hcpbound : (BitVec.ofNat 32 hi).toNat < 0x110000 := by
    rw [hcpn]
    omega
  have hpredF : (((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
      (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)) = 1) → False := by
    intro hp
    have h1 := (n8u_noncharacter_test (BitVec.ofNat 32 hi) hcpbound).mp hp
    rw [hcpn] at h1
    rw [hnc] at h1
    exact Bool.noConfusion h1
  have hstep4s : step flatValidateCalls flatValidateBodyBody s3 = .jump s4 := by
    simpa only [n8uStateAt_self] using hstep4'
  have hinc4 : lookupName s4.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    hkeep4 ("%inc", .int 64 (BitVec.ofNat 64 (k + 1))) (by simp [tpKeep])
  have hrunS0 : ∀ j, runFuel flatValidateCalls (n0 + j) flatValidateBodyBody s7
      = runFuel flatValidateCalls j flatValidateBodyBody s0 := by
    intro j
    rw [← n8uStateAt_self s7]
    exact hrun0' j
  have hrunS1 : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
      = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
    intro j
    rw [← n8uStateAt_self s0]
    exact hrun1' j
  have hrunS2 : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
      = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
    intro j
    rw [← n8uStateAt_self s1]
    exact hrun2' j
  have hrunS3 : ∀ j, runFuel flatValidateCalls (n3 + j) flatValidateBodyBody s2
      = runFuel flatValidateCalls j flatValidateBodyBody s3 := by
    intro j
    rw [← n8uStateAt_self s2]
    exact hrun3' j
  have hdigitRun : ∀ j, runFuel flatValidateCalls (n0 + n1 + n2 + n3 + j)
        flatValidateBodyBody s7 = runFuel flatValidateCalls j flatValidateBodyBody s3 :=
    n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans hrunS0 hrunS1) hrunS2) hrunS3
  by_cases hltD : hi < 0xD800
  · -- the masked value is below the surrogate window: `LeafBlock29`, equality false
    have hslt : BitVec.slt cx (0x0000dc00#32) = true := hsltiff.mpr hltD
    let e5 : Env := n8uCells [("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32)))] s4.env
    have hstepN' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s4.env s4) =
        .jump (n8uStateAt e5 { s4 with pc := "LeafBlock29", pre := some "NodeBlock33" }) := by
      rw [n8u_nodeBlock33_step s4.env s4 cx (by rfl) h22]
      dsimp only
      rw [if_pos hslt]
      rfl
    let s5L : State := { s4 with pc := "LeafBlock29", pre := some "NodeBlock33" }
    have hstepN : step flatValidateCalls flatValidateBodyBody s4 =
        .jump (n8uStateAt e5 s5L) := by
      simpa only [n8uStateAt_self, s5L] using hstepN'
    have haP : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        y.1 ∉ ([("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32)))] :
          List (String × Value)).map (·.1) := by
      intro y hy
      simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hkeep5 : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName (n8uStateAt e5 s5L).env y.1 = some y.2 := by
      intro y hy
      exact tp_keep_state2 (pre := [("%Pivot34", .int 1
          (evalICmp .slt cx (0x0000dc00#32)))]) (base := s4.env)
        (s' := n8uStateAt e5 s5L) (by rfl) haP hkeep4 y hy
    let e6 : Env := n8uCells [("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32)))] e5
    have h22e5 : lookupName e5 "%22" = some (.int 32 cx) := by
      dsimp only [e5]
      n8u_lk
    have hstepL' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
        .jump (n8uStateAt e6 { s4 with pc := "if.end106", pre := some "LeafBlock29" }) := by
      rw [n8u_leafBlock29_step e5 s5L cx (by rfl) h22e5]
      dsimp only
      rw [if_neg (show cx ≠ 0x0000d800#32 from hne8)]
      rfl
    let sLeaf : State := { s4 with pc := "if.end106", pre := some "LeafBlock29" }
    have hstepL : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
        .jump (n8uStateAt e6 sLeaf) := by
      simpa only [sLeaf] using hstepL'
    have haS : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        y.1 ∉ ([("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32)))] :
          List (String × Value)).map (·.1) := by
      intro y hy
      simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hkeepLeaf : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName (n8uStateAt e6 sLeaf).env y.1 = some y.2 := by
      intro y hy
      exact tp_keep_state2 (pre := [("%SwitchLeaf30", .int 1 (evalICmp .eq cx
          (0x0000d800#32)))]) (base := e5) (s' := n8uStateAt e6 sLeaf) (by rfl) haS
        hkeep5 y hy
    have hor3e5 : lookupName e5 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 hi)) := by
      dsimp only [e5]
      n8u_lk
    have hince5 : lookupName e5 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
      dsimp only [e5]
      n8u_lk
    have hor3e6 : lookupName e6 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 hi)) := by
      dsimp only [e6]
      n8u_lk
    have hince6 : lookupName e6 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
      dsimp only [e6]
      n8u_lk
    let e7 : Env := n8uCells
      [("%or.cond", .int 1
         ((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
          (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32))),
       ("%switch", .int 1
         (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)),
       ("%and", .int 32 ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32)),
       ("%or.cond148", .int 1
         (evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32)),
       ("%28", .int 32 ((BitVec.ofNat 32 hi) + 0xffff0230#32)),
       ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
       ("%cp.3", .int 32 (BitVec.ofNat 32 hi))] e6
    let sLeafS : State := { sLeaf with pc := "cleanup131", pre := some "if.end106" }
    have hstepI' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 sLeaf) =
        .jump (n8uStateAt e7 sLeafS) := by
      rw [n8u_ifEnd106_step e6 sLeaf "LeafBlock29" (BitVec.ofNat 32 hi)
        (BitVec.ofNat 64 (k + 1)) (.reg "%or.3.i") (.reg "%inc") (by rfl) (by rfl)
        (by decide)
        (n8u_evalOperand_reg_of e6 sLeaf "%or.3.i" (.int 32 (BitVec.ofNat 32 hi)) hor3e6)
        (by decide)
        (n8u_evalOperand_reg_of e6 sLeaf "%inc"
          (.int 64 (BitVec.ofNat 64 (k + 1))) hince6)]
      dsimp only
      rw [if_neg hpredF]
      rfl
    have hstepI : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 sLeaf) =
        .jump (n8uStateAt e7 sLeafS) := hstepI'
    have hk3 : lookupName (n8uStateAt e7 sLeafS).env "%k.3"
        = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
      dsimp only [e7]
      n8u_lk
    have ha7 : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        y.1 ∉ ([("%or.cond", .int 1
            ((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
             (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32))),
          ("%switch", .int 1
            (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)),
          ("%and", .int 32 ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32)),
          ("%or.cond148", .int 1
            (evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32)),
          ("%28", .int 32 ((BitVec.ofNat 32 hi) + 0xffff0230#32)),
          ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
          ("%cp.3", .int 32 (BitVec.ofNat 32 hi))] : List (String × Value)).map (·.1) := by
      intro y hy
      simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hkeepC : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName (n8uStateAt e7 sLeafS).env y.1 = some y.2 := by
      intro y hy
      exact tp_keep_state2 (pre := [("%or.cond", .int 1
          ((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
           (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32))),
        ("%switch", .int 1
          (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)),
        ("%and", .int 32 ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32)),
        ("%or.cond148", .int 1
          (evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32)),
        ("%28", .int 32 ((BitVec.ofNat 32 hi) + 0xffff0230#32)),
        ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
        ("%cp.3", .int 32 (BitVec.ofNat 32 hi))]) (base := e6)
        (s' := n8uStateAt e7 sLeafS) (by rfl) ha7 hkeepLeaf y hy
    have hmemC : (n8uStateAt e7 sLeafS).mem = writeBytes mem0 next (wordBytes 4 sl) := by
      obtain ⟨-, hm, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hhead
      rw [show (n8uStateAt e7 sLeafS).mem = s3.mem from rfl,
        hs3mem, hs2mem, hs1mem, hs0mem, h7mem]
      exact hm
    have hnextC : (n8uStateAt e7 sLeafS).next = next + 4 := by
      obtain ⟨-, -, hn, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hhead
      rw [show (n8uStateAt e7 sLeafS).next = s3.next from rfl,
        hs3next, hs2next, hs1next, hs0next, h7next]
      exact hn
    have hrunSteps : ∀ j, runFuel flatValidateCalls (1 + 1 + 1 + 1 + j)
        flatValidateBodyBody s3 = runFuel flatValidateCalls j flatValidateBodyBody
        (n8uStateAt e7 sLeafS) := by
      have h34 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s3
          = runFuel flatValidateCalls j flatValidateBodyBody s4 := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep4s j]
      have h45 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s4
          = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e5 s5L) := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepN j]
      have h5L : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody
            (n8uStateAt e5 s5L)
          = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e6 sLeaf) := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepL j]
      have hLI : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody
            (n8uStateAt e6 sLeaf)
          = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e7 sLeafS) := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepI j]
      exact n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans h34 h45) h5L) hLI
    refine ⟨f0 + (n0 + n1 + n2 + n3) + 4, n8uStateAt e7 sLeafS, by omega, ?_, ?_⟩
    · intro j
      have hall := n8u_prefix_trans hrun0 (n8u_prefix_trans hdigitRun hrunSteps)
      have h := hall j
      rw [show f0 + (n0 + n1 + n2 + n3) + 4 + j
          = f0 + ((n0 + n1 + n2 + n3) + (1 + 1 + 1 + 1)) + j from by omega]
      exact h
    · refine ⟨rfl, hmemC, hnextC, Or.inl ⟨rfl, hk3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      · exact hkeepC ("%nxp", .int 64 (BitVec.ofNat 64 ps.length)) (by simp [tpKeep])
      · exact hkeepC ("%xj", .ptr xj) (by simp [tpKeep])
      · exact hkeepC ("%p", .ptr p) (by simp [tpKeep])
      · exact hkeepC ("%xp", .ptr xp) (by simp [tpKeep])
      · exact hkeepC ("%reason", .ptr reason) (by simp [tpKeep])
      · exact hkeepC ("%off", .ptr off) (by simp [tpKeep])
      · exact hkeepC ("%lo", .ptr next) (by simp [tpKeep])
      · exact hkeepC ("%pos0", .int 64 (BitVec.ofNat 64 pos0)) (by simp [tpKeep])
      · exact hkeepC ("%len", .int 64 (BitVec.ofNat 64 bs.length)) (by simp [tpKeep])
      · exact hkeepC ("%add", .int 64 (BitVec.ofNat 64 (pos0 + bs.length)))
          (by simp [tpKeep])
  · -- the masked value is above the surrogate window: `LeafBlock31`, equality false
    have hns := n8u_not_surrogate hsur
    have hsltF : BitVec.slt cx (0x0000dc00#32) = false := by
      cases h : BitVec.slt cx (0x0000dc00#32)
      · rfl
      · exact absurd (hsltiff.mp h) hltD
    let e5 : Env := n8uCells [("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32)))] s4.env
    have hstepN' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s4.env s4) =
        .jump (n8uStateAt e5 { s4 with pc := "LeafBlock31", pre := some "NodeBlock33" }) := by
      rw [n8u_nodeBlock33_step s4.env s4 cx (by rfl) h22]
      dsimp only
      rw [if_neg (by rw [hsltF]; decide)]
      rfl
    let s5L : State := { s4 with pc := "LeafBlock31", pre := some "NodeBlock33" }
    have hstepN : step flatValidateCalls flatValidateBodyBody s4 =
        .jump (n8uStateAt e5 s5L) := by
      simpa only [n8uStateAt_self, s5L] using hstepN'
    have haP : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        y.1 ∉ ([("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32)))] :
          List (String × Value)).map (·.1) := by
      intro y hy
      simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hkeep5 : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName (n8uStateAt e5 s5L).env y.1 = some y.2 := by
      intro y hy
      exact tp_keep_state2 (pre := [("%Pivot34", .int 1
          (evalICmp .slt cx (0x0000dc00#32)))]) (base := s4.env)
        (s' := n8uStateAt e5 s5L) (by rfl) haP hkeep4 y hy
    let e6 : Env := n8uCells [("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32)))] e5
    have h22e5 : lookupName e5 "%22" = some (.int 32 cx) := by
      dsimp only [e5]
      n8u_lk
    have hstepL' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
        .jump (n8uStateAt e6 { s4 with pc := "if.end106", pre := some "LeafBlock31" }) := by
      rw [n8u_leafBlock31_step e5 s5L cx (by rfl) h22e5]
      dsimp only
      rw [if_neg (show cx ≠ 0x0000dc00#32 from hneC)]
      rfl
    let sLeaf : State := { s4 with pc := "if.end106", pre := some "LeafBlock31" }
    have hstepL : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
        .jump (n8uStateAt e6 sLeaf) := by
      simpa only [sLeaf] using hstepL'
    have haS : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        y.1 ∉ ([("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32)))] :
          List (String × Value)).map (·.1) := by
      intro y hy
      simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hkeepLeaf : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName (n8uStateAt e6 sLeaf).env y.1 = some y.2 := by
      intro y hy
      exact tp_keep_state2 (pre := [("%SwitchLeaf32", .int 1 (evalICmp .eq cx
          (0x0000dc00#32)))]) (base := e5) (s' := n8uStateAt e6 sLeaf) (by rfl) haS
        hkeep5 y hy
    have hor3e5 : lookupName e5 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 hi)) := by
      dsimp only [e5]
      n8u_lk
    have hince5 : lookupName e5 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
      dsimp only [e5]
      n8u_lk
    have hor3e6 : lookupName e6 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 hi)) := by
      dsimp only [e6]
      n8u_lk
    have hince6 : lookupName e6 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
      dsimp only [e6]
      n8u_lk
    let e7 : Env := n8uCells
      [("%or.cond", .int 1
         ((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
          (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32))),
       ("%switch", .int 1
         (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)),
       ("%and", .int 32 ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32)),
       ("%or.cond148", .int 1
         (evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32)),
       ("%28", .int 32 ((BitVec.ofNat 32 hi) + 0xffff0230#32)),
       ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
       ("%cp.3", .int 32 (BitVec.ofNat 32 hi))] e6
    let sLeafS : State := { sLeaf with pc := "cleanup131", pre := some "if.end106" }
    have hstepI' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 sLeaf) =
        .jump (n8uStateAt e7 sLeafS) := by
      rw [n8u_ifEnd106_step e6 sLeaf "LeafBlock31" (BitVec.ofNat 32 hi)
        (BitVec.ofNat 64 (k + 1)) (.reg "%or.3.i") (.reg "%inc") (by rfl) (by rfl)
        (by decide)
        (n8u_evalOperand_reg_of e6 sLeaf "%or.3.i" (.int 32 (BitVec.ofNat 32 hi)) hor3e6)
        (by decide)
        (n8u_evalOperand_reg_of e6 sLeaf "%inc"
          (.int 64 (BitVec.ofNat 64 (k + 1))) hince6)]
      dsimp only
      rw [if_neg hpredF]
      rfl
    have hstepI : step flatValidateCalls flatValidateBodyBody (n8uStateAt e6 sLeaf) =
        .jump (n8uStateAt e7 sLeafS) := hstepI'
    have hk3 : lookupName (n8uStateAt e7 sLeafS).env "%k.3"
        = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
      dsimp only [e7]
      n8u_lk
    have ha7 : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        y.1 ∉ ([("%or.cond", .int 1
            ((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
             (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32))),
          ("%switch", .int 1
            (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)),
          ("%and", .int 32 ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32)),
          ("%or.cond148", .int 1
            (evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32)),
          ("%28", .int 32 ((BitVec.ofNat 32 hi) + 0xffff0230#32)),
          ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
          ("%cp.3", .int 32 (BitVec.ofNat 32 hi))] : List (String × Value)).map (·.1) := by
      intro y hy
      simp only [tpKeep, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hkeepC : ∀ y ∈ tpKeep k q pos0 p xp xj reason off next bs.length ps.length,
        lookupName (n8uStateAt e7 sLeafS).env y.1 = some y.2 := by
      intro y hy
      exact tp_keep_state2 (pre := [("%or.cond", .int 1
          ((evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32) |||
           (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32))),
        ("%switch", .int 1
          (evalICmp .eq ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32) 0x0000fffe#32)),
        ("%and", .int 32 ((BitVec.ofNat 32 hi) &&& 0x0000fffe#32)),
        ("%or.cond148", .int 1
          (evalICmp .ult ((BitVec.ofNat 32 hi) + 0xffff0230#32) 0x00000020#32)),
        ("%28", .int 32 ((BitVec.ofNat 32 hi) + 0xffff0230#32)),
        ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
        ("%cp.3", .int 32 (BitVec.ofNat 32 hi))]) (base := e6)
        (s' := n8uStateAt e7 sLeafS) (by rfl) ha7 hkeepLeaf y hy
    have hmemC : (n8uStateAt e7 sLeafS).mem = writeBytes mem0 next (wordBytes 4 sl) := by
      obtain ⟨-, hm, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hhead
      rw [show (n8uStateAt e7 sLeafS).mem = s3.mem from rfl,
        hs3mem, hs2mem, hs1mem, hs0mem, h7mem]
      exact hm
    have hnextC : (n8uStateAt e7 sLeafS).next = next + 4 := by
      obtain ⟨-, -, hn, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hhead
      rw [show (n8uStateAt e7 sLeafS).next = s3.next from rfl,
        hs3next, hs2next, hs1next, hs0next, h7next]
      exact hn
    have hrunSteps : ∀ j, runFuel flatValidateCalls (1 + 1 + 1 + 1 + j)
        flatValidateBodyBody s3 = runFuel flatValidateCalls j flatValidateBodyBody
        (n8uStateAt e7 sLeafS) := by
      have h34 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s3
          = runFuel flatValidateCalls j flatValidateBodyBody s4 := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep4s j]
      have h45 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s4
          = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e5 s5L) := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepN j]
      have h5L : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody
            (n8uStateAt e5 s5L)
          = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e6 sLeaf) := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepL j]
      have hLI : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody
            (n8uStateAt e6 sLeaf)
          = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e7 sLeafS) := by
        intro j
        rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepI j]
      exact n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans h34 h45) h5L) hLI
    refine ⟨f0 + (n0 + n1 + n2 + n3) + 4, n8uStateAt e7 sLeafS, by omega, ?_, ?_⟩
    · intro j
      have hall := n8u_prefix_trans hrun0 (n8u_prefix_trans hdigitRun hrunSteps)
      have h := hall j
      rw [show f0 + (n0 + n1 + n2 + n3) + 4 + j
          = f0 + ((n0 + n1 + n2 + n3) + (1 + 1 + 1 + 1)) + j from by omega]
      exact h
    · refine ⟨rfl, hmemC, hnextC, Or.inl ⟨rfl, hk3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      · exact hkeepC ("%nxp", .int 64 (BitVec.ofNat 64 ps.length)) (by simp [tpKeep])
      · exact hkeepC ("%xj", .ptr xj) (by simp [tpKeep])
      · exact hkeepC ("%p", .ptr p) (by simp [tpKeep])
      · exact hkeepC ("%xp", .ptr xp) (by simp [tpKeep])
      · exact hkeepC ("%reason", .ptr reason) (by simp [tpKeep])
      · exact hkeepC ("%off", .ptr off) (by simp [tpKeep])
      · exact hkeepC ("%lo", .ptr next) (by simp [tpKeep])
      · exact hkeepC ("%pos0", .int 64 (BitVec.ofNat 64 pos0)) (by simp [tpKeep])
      · exact hkeepC ("%len", .int 64 (BitVec.ofNat 64 bs.length)) (by simp [tpKeep])
      · exact hkeepC ("%add", .int 64 (BitVec.ofNat 64 (pos0 + bs.length)))
          (by simp [tpKeep])

/-- An accepted lone `\u` reaches the `cleanup131` head with the slot unchanged. -/
theorem flatValidateBody_exec_unicode
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q cp : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    (hhex : hex4 bs (q - pos0 + 2) = some cp)
    (hsur : IsSurrogateCp cp = false) (hnc : IsNoncharacter cp = false)
    (htail : surrogateTail bs (q - pos0) cp = none) :
    ∃ (f : Nat) (s' : State),
      f + 1 ≤ 256 ∧
      (∀ n, runFuel flatValidateCalls (f + n) flatValidateBodyBody s =
        runFuel flatValidateCalls n flatValidateBodyBody s') ∧
      FlatValidateBodyCleanupHead mem0 bs ps p xp xj reason off pos0 next sl (k + 1) s' := by
  exact n8v_chain_cleanup hhead hhyps hq hb hctl hc1 hhex hsur hnc

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_unicode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_unicode

/-- The three-step tail from `if.end106` to the refusal: the predicate's true edge,
the sink with reason 16, and `cleanup134`. -/
private theorem n8v_ifend106_refuse
    (e8 : Env) (sLeaf : State) (P : String) (cp q reason off xj k : Nat)
    (hpc : sLeaf.pc = "if.end106") (hpre : sLeaf.pre = some P)
    (hP : P = "LeafBlock29" ∨ P = "LeafBlock31")
    (hor3 : lookupName e8 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 cp)))
    (hinc8 : lookupName e8 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv8 : lookupName e8 "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hreason8 : lookupName e8 "%reason" = some (.ptr reason))
    (hoff8 : lookupName e8 "%off" = some (.ptr off))
    (hxj8 : lookupName e8 "%xj" = some (.ptr xj))
    (hpred : (((evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32) |||
      (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32)) = 1))
    (hk64 : k + 1 < 2 ^ 64) (hq64 : q < 2 ^ 64) :
    ∃ M', runFuel flatValidateCalls 3 flatValidateBodyBody (n8uStateAt e8 sLeaf)
        = some (.ret (some (.int 32 0)) M') ∧
      M' = writeBytes (writeBytes (writeBytes sLeaf.mem reason (natToBytes 16 4)) off
        (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := by
  have hincp : phiIncoming P
      [("if.end95", (Operand.reg "%add92")),
       ("LeafBlock29", (Operand.reg "%or.3.i")),
       ("LeafBlock31", (Operand.reg "%or.3.i"))] = some (.reg "%or.3.i") := by
    rcases hP with rfl | rfl <;> decide
  have hopp : evalOperand (n8uStateAt e8 sLeaf) (.reg "%or.3.i")
      = some (.int 32 (BitVec.ofNat 32 cp)) :=
    n8u_evalOperand_reg_of e8 sLeaf "%or.3.i" (.int 32 (BitVec.ofNat 32 cp)) hor3
  have hinc : phiIncoming P
      [("if.end95", (Operand.reg "%add93")),
       ("LeafBlock29", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc"))] = some (.reg "%inc") := by
    rcases hP with rfl | rfl <;> decide
  have hopk : evalOperand (n8uStateAt e8 sLeaf) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of e8 sLeaf "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hinc8
  let e9 : Env := n8uCells
    [("%or.cond", .int 1
       ((evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32) |||
        (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32))),
     ("%switch", .int 1
       (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32)),
     ("%and", .int 32 ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32)),
     ("%or.cond148", .int 1
       (evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32)),
     ("%28", .int 32 ((BitVec.ofNat 32 cp) + 0xffff0230#32)),
     ("%k.3", .int 64 (BitVec.ofNat 64 (k + 1))),
     ("%cp.3", .int 32 (BitVec.ofNat 32 cp))] e8
  let sLeafS : State := { sLeaf with pc := "cleanup134.sink.split", pre := some "if.end106" }
  have hstepI' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e8 sLeaf) =
      .jump (n8uStateAt e9 sLeafS) := by
    rw [n8u_ifEnd106_step e8 sLeaf P (BitVec.ofNat 32 cp) (BitVec.ofNat 64 (k + 1))
      (.reg "%or.3.i") (.reg "%inc") hpc hpre hincp hopp hinc hopk]
    dsimp only
    rw [if_pos hpred]
    rfl
  have hstepI : step flatValidateCalls flatValidateBodyBody (n8uStateAt e8 sLeaf) =
      .jump (n8uStateAt e9 sLeafS) := hstepI'
  have hconvS : lookupName e9 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    dsimp only [e9]; n8u_lk
  have hreasonS : lookupName e9 "%reason" = some (.ptr reason) := by
    dsimp only [e9]; n8u_lk
  have hoffS : lookupName e9 "%off" = some (.ptr off) := by
    dsimp only [e9]; n8u_lk
  have hk3 : lookupName e9 "%k.3" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    dsimp only [e9]; n8u_lk
  have hincR : phiIncoming "if.end106"
      [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
       ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
       ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
       ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
       ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))]
      = some (.imm (.int 32 (0x00000010#32))) := by decide
  have hincC : phiIncoming "if.end106"
      [("if.end95.thread232", (Operand.reg "%inc")),
       ("if.end", (Operand.reg "%inc")),
       ("lor.lhs.false", (Operand.reg "%inc")),
       ("if.end8", (Operand.reg "%inc")),
       ("lor.lhs.false47", (Operand.reg "%inc")),
       ("if.else17.3.i", (Operand.reg "%inc")),
       ("if.else17.2.i", (Operand.reg "%inc")),
       ("if.else17.1.i", (Operand.reg "%inc")),
       ("if.else17.i", (Operand.reg "%inc")),
       ("if.then61", (Operand.reg "%inc")),
       ("land.lhs.true65", (Operand.reg "%inc")),
       ("land.lhs.true71", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc")),
       ("if.end106", (Operand.reg "%k.3")),
       ("LeafBlock", (Operand.reg "%inc")),
       ("LeafBlock1", (Operand.reg "%inc")),
       ("LeafBlock3", (Operand.reg "%inc")),
       ("LeafBlock5", (Operand.reg "%inc")),
       ("LeafBlock11", (Operand.reg "%inc")),
       ("LeafBlock13", (Operand.reg "%inc")),
       ("LeafBlock17", (Operand.reg "%inc")),
       ("LeafBlock19", (Operand.reg "%inc"))]
      = some (.reg "%k.3") := by decide
  have hopS : evalOperand (n8uStateAt e9 sLeafS) (.reg "%k.3")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of e9 sLeafS "%k.3" (.int 64 (BitVec.ofNat 64 (k + 1))) hk3
  obtain ⟨s9, hstepS', hs9pc, hs9pre, hs9mem, hs9next, hs9env⟩ :=
    n8u_sink_split_step (env := e9) (s := sLeafS) (P := "if.end106")
      (rw := (0x00000010#32)) (op := .reg "%k.3") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      rfl rfl hincR hincC hopS hq64 hconvS hreasonS hoffS
  have hstepS : step flatValidateCalls flatValidateBodyBody (n8uStateAt e9 sLeafS) =
      .jump s9 := hstepS'
  have hxj9 : lookupName s9.env "%xj" = some (.ptr xj) := by
    rw [hs9env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    dsimp only [e9]; n8u_lk
  have hinc9 : lookupName s9.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs9env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s10, hstepC', hs10mem⟩ :=
    n8u_cleanup134_step (env := s9.env) (s := s9) (j := k + 1) (xj := xj)
      hs9pc hs9pre hinc9 hxj9 (by omega)
  have hstepC : step flatValidateCalls flatValidateBodyBody s9 =
      .ret (some (.int 32 0)) s10 := by
    simpa only [n8uStateAt_self] using hstepC'
  have hsLeafSmem : sLeafS.mem = sLeaf.mem := rfl
  refine ⟨_, ?_, rfl⟩
  rw [show 3 = 2 + 1 from by omega, n8_runFuel_jump_succ hstepI]
  rw [show 2 = 1 + 1 from by omega, n8_runFuel_jump_succ hstepS]
  rw [hex_runFuel_ret_one hstepC]
  rw [hs10mem, hs9mem, hsLeafSmem]
  simp only [show (0x00000010#32).toNat = 16 from by decide]
/-- Look a register up past one prepended cell, leaving the base environment folded. -/
private theorem n8v_lookup_one {env : Env} {c : String × Value} {n : String} {v : Value}
    (h1 : c.1 ≠ n) (h : lookupName env n = some v) :
    lookupName (n8uCells [c] env) n = some v := by
  simp only [n8uCells]
  rw [lookupName_cons_ne _ _ h1]
  exact h

/-- Look a register up past two prepended cells, leaving the base environment folded. -/
private theorem n8v_lookup_two {env : Env} {c1 c2 : String × Value} {n : String} {v : Value}
    (h1 : c1.1 ≠ n) (h2 : c2.1 ≠ n) (h : lookupName env n = some v) :
    lookupName (n8uCells [c1, c2] env) n = some v := by
  simp only [n8uCells]
  rw [lookupName_cons_ne _ _ h1, lookupName_cons_ne _ _ h2]
  exact h

/-- The `LeafBlock29` side: `NodeBlock33`'s compare sends the walk there, its
equality test fails, and the emitted noncharacter predicate takes `if.end106`'s true
edge to the sink, reason 16, and `cleanup134`. -/
private theorem n8v_noncharacter_refuse_leaf29
    (s5 : State) (cp q reason off xj k : Nat) (cx : BitVec 32)
    (hpc : s5.pc = "NodeBlock33")
    (h22 : lookupName s5.env "%22" = some (.int 32 cx))
    (hslt : BitVec.slt cx 0x0000dc00#32 = true)
    (hne8 : cx ≠ 0x0000d800#32)
    (hor5 : lookupName s5.env "%or.3.i" = some (.int 32 (BitVec.ofNat 32 cp)))
    (hi5 : lookupName s5.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hcv5 : lookupName s5.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hreason5 : lookupName s5.env "%reason" = some (.ptr reason))
    (hoff5 : lookupName s5.env "%off" = some (.ptr off))
    (hxj5 : lookupName s5.env "%xj" = some (.ptr xj))
    (hpred : (((evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32) |||
      (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32)) = 1))
    (hk64 : k + 1 < 2 ^ 64) (hq64 : q < 2 ^ 64) :
    ∃ M', runFuel flatValidateCalls 5 flatValidateBodyBody s5 =
        some (.ret (some (.int 32 0)) M') ∧
      M' = writeBytes (writeBytes (writeBytes s5.mem reason (natToBytes 16 4)) off
        (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := by
  let piv : String × Value := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32)))
  let sw : String × Value := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32)))
  let e5 : Env := n8uCells [piv] s5.env
  let e6 : Env := n8uCells [sw, piv] s5.env
  let s5L : State := { s5 with pc := "LeafBlock29", pre := some "NodeBlock33" }
  let sLeaf : State := { s5 with pc := "if.end106", pre := some "LeafBlock29" }
  have h22e5 : lookupName e5 "%22" = some (.int 32 cx) :=
    n8v_lookup_one (c := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%Pivot34" : String) ≠ "%22") h22
  have hstepN : step flatValidateCalls flatValidateBodyBody s5 = .jump (n8uStateAt e5 s5L) := by
    have h' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s5.env s5) =
        .jump (n8uStateAt e5 s5L) := by
      rw [n8u_nodeBlock33_step s5.env s5 cx hpc h22]
      dsimp only
      rw [if_pos hslt]
      rfl
    simpa only [n8uStateAt_self] using h'
  have hstepL : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
      .jump (n8uStateAt e6 sLeaf) := by
    have h' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
        .jump (n8uStateAt e6 { s5 with pc := "if.end106", pre := some "LeafBlock29" }) := by
      rw [n8u_leafBlock29_step e5 s5L cx rfl h22e5]
      dsimp only
      rw [if_neg (show cx ≠ 0x0000d800#32 from hne8)]
      rfl
    simpa only [sLeaf] using h'
  have hor3 : lookupName e6 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 cp)) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf30" : String) ≠ "%or.3.i")
      (by decide : ("%Pivot34" : String) ≠ "%or.3.i") hor5
  have hinc8 : lookupName e6 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf30" : String) ≠ "%inc")
      (by decide : ("%Pivot34" : String) ≠ "%inc") hi5
  have hconv8 : lookupName e6 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf30" : String) ≠ "%conv")
      (by decide : ("%Pivot34" : String) ≠ "%conv") hcv5
  have hreason8 : lookupName e6 "%reason" = some (.ptr reason) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf30" : String) ≠ "%reason")
      (by decide : ("%Pivot34" : String) ≠ "%reason") hreason5
  have hoff8 : lookupName e6 "%off" = some (.ptr off) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf30" : String) ≠ "%off")
      (by decide : ("%Pivot34" : String) ≠ "%off") hoff5
  have hxj8 : lookupName e6 "%xj" = some (.ptr xj) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf30", .int 1 (evalICmp .eq cx (0x0000d800#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf30" : String) ≠ "%xj")
      (by decide : ("%Pivot34" : String) ≠ "%xj") hxj5
  obtain ⟨M9, hrun9, hm9⟩ :=
    n8v_ifend106_refuse e6 sLeaf "LeafBlock29" cp q reason off xj k rfl rfl
      (Or.inl rfl) hor3 hinc8 hconv8 hreason8 hoff8 hxj8 hpred hk64 hq64
  have hN : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s5
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e5 s5L) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepN j]
  have hL : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e5 s5L)
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e6 sLeaf) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepL j]
  have hmain := n8u_prefix_trans hN hL
  have hsLeafmem : sLeaf.mem = s5.mem := rfl
  refine ⟨M9, ?_, ?_⟩
  · rw [show 5 = 1 + 1 + 3 from by omega, hmain 3, hrun9]
  · simpa only [hsLeafmem] using hm9

/-- The `LeafBlock31` side: `NodeBlock33`'s compare sends the walk there, its
equality test fails, and the emitted noncharacter predicate takes `if.end106`'s true
edge to the sink, reason 16, and `cleanup134`. -/
private theorem n8v_noncharacter_refuse_leaf31
    (s5 : State) (cp q reason off xj k : Nat) (cx : BitVec 32)
    (hpc : s5.pc = "NodeBlock33")
    (h22 : lookupName s5.env "%22" = some (.int 32 cx))
    (hslt : BitVec.slt cx 0x0000dc00#32 = false)
    (hneC : cx ≠ 0x0000dc00#32)
    (hor5 : lookupName s5.env "%or.3.i" = some (.int 32 (BitVec.ofNat 32 cp)))
    (hi5 : lookupName s5.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hcv5 : lookupName s5.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hreason5 : lookupName s5.env "%reason" = some (.ptr reason))
    (hoff5 : lookupName s5.env "%off" = some (.ptr off))
    (hxj5 : lookupName s5.env "%xj" = some (.ptr xj))
    (hpred : (((evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32) |||
      (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32)) = 1))
    (hk64 : k + 1 < 2 ^ 64) (hq64 : q < 2 ^ 64) :
    ∃ M', runFuel flatValidateCalls 5 flatValidateBodyBody s5 =
        some (.ret (some (.int 32 0)) M') ∧
      M' = writeBytes (writeBytes (writeBytes s5.mem reason (natToBytes 16 4)) off
        (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := by
  let piv : String × Value := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32)))
  let sw : String × Value := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32)))
  let e5 : Env := n8uCells [piv] s5.env
  let e6 : Env := n8uCells [sw, piv] s5.env
  let s5L : State := { s5 with pc := "LeafBlock31", pre := some "NodeBlock33" }
  let sLeaf : State := { s5 with pc := "if.end106", pre := some "LeafBlock31" }
  have h22e5 : lookupName e5 "%22" = some (.int 32 cx) :=
    n8v_lookup_one (c := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%Pivot34" : String) ≠ "%22") h22
  have hstepN : step flatValidateCalls flatValidateBodyBody s5 = .jump (n8uStateAt e5 s5L) := by
    have h' : step flatValidateCalls flatValidateBodyBody (n8uStateAt s5.env s5) =
        .jump (n8uStateAt e5 s5L) := by
      rw [n8u_nodeBlock33_step s5.env s5 cx hpc h22]
      dsimp only
      rw [if_neg (by rw [hslt]; decide)]
      rfl
    simpa only [n8uStateAt_self] using h'
  have hstepL : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
      .jump (n8uStateAt e6 sLeaf) := by
    have h' : step flatValidateCalls flatValidateBodyBody (n8uStateAt e5 s5L) =
        .jump (n8uStateAt e6 { s5 with pc := "if.end106", pre := some "LeafBlock31" }) := by
      rw [n8u_leafBlock31_step e5 s5L cx rfl h22e5]
      dsimp only
      rw [if_neg (show cx ≠ 0x0000dc00#32 from hneC)]
      rfl
    simpa only [sLeaf] using h'
  have hor3 : lookupName e6 "%or.3.i" = some (.int 32 (BitVec.ofNat 32 cp)) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf32" : String) ≠ "%or.3.i")
      (by decide : ("%Pivot34" : String) ≠ "%or.3.i") hor5
  have hinc8 : lookupName e6 "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf32" : String) ≠ "%inc")
      (by decide : ("%Pivot34" : String) ≠ "%inc") hi5
  have hconv8 : lookupName e6 "%conv" = some (.int 64 (BitVec.ofNat 64 q)) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf32" : String) ≠ "%conv")
      (by decide : ("%Pivot34" : String) ≠ "%conv") hcv5
  have hreason8 : lookupName e6 "%reason" = some (.ptr reason) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf32" : String) ≠ "%reason")
      (by decide : ("%Pivot34" : String) ≠ "%reason") hreason5
  have hoff8 : lookupName e6 "%off" = some (.ptr off) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf32" : String) ≠ "%off")
      (by decide : ("%Pivot34" : String) ≠ "%off") hoff5
  have hxj8 : lookupName e6 "%xj" = some (.ptr xj) :=
    n8v_lookup_two
      (c1 := ("%SwitchLeaf32", .int 1 (evalICmp .eq cx (0x0000dc00#32))))
      (c2 := ("%Pivot34", .int 1 (evalICmp .slt cx (0x0000dc00#32))))
      (by decide : ("%SwitchLeaf32" : String) ≠ "%xj")
      (by decide : ("%Pivot34" : String) ≠ "%xj") hxj5
  obtain ⟨M9, hrun9, hm9⟩ :=
    n8v_ifend106_refuse e6 sLeaf "LeafBlock31" cp q reason off xj k rfl rfl
      (Or.inr rfl) hor3 hinc8 hconv8 hreason8 hoff8 hxj8 hpred hk64 hq64
  have hN : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody s5
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e5 s5L) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepN j]
  have hL : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody (n8uStateAt e5 s5L)
      = runFuel flatValidateCalls j flatValidateBodyBody (n8uStateAt e6 sLeaf) := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepL j]
  have hmain := n8u_prefix_trans hN hL
  have hsLeafmem : sLeaf.mem = s5.mem := rfl
  refine ⟨M9, ?_, ?_⟩
  · rw [show 5 = 1 + 1 + 3 from by omega, hmain 3, hrun9]
  · simpa only [hsLeafmem] using hm9

/-- A single noncharacter code unit. -/
theorem flatValidateBody_exec_noncharacter
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    {cp : Nat} (hhex : hex4 bs (q - pos0 + 2) = some cp)
    (hsur : IsSurrogateCp cp = false) (hnc : IsNoncharacter cp = true)
    (htail : surrogateTail bs (q - pos0) cp = none) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hge6 : q - pos0 + 6 ≤ bs.length := by
    have := n8v_hex4_length (k := q - pos0 + 2) hhex
    omega
  obtain ⟨s4, hrun4, hs4pc, hs4mem, hs4next, ha3_4, hsub4, hconv4, hinc4, hlen4,
    hxj4, hreason4, hoff4, hbytes4⟩ :=
    n8v_prefix_to_ifend52 hhead hhyps hq hb hctl hc1 hge6
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hi0 : q - pos0 + 2 < bs.length := by omega
  have hi1 : q - pos0 + 3 < bs.length := by omega
  have hi2 : q - pos0 + 4 < bs.length := by omega
  have hi3 : q - pos0 + 5 < bs.length := by omega
  obtain ⟨d0, hd0⟩ : ∃ d, bs[q - pos0 + 2]? = some d := by
    rw [List.getElem?_eq_getElem hi0]; exact ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, bs[q - pos0 + 3]? = some d := by
    rw [List.getElem?_eq_getElem hi1]; exact ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, bs[q - pos0 + 4]? = some d := by
    rw [List.getElem?_eq_getElem hi2]; exact ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, bs[q - pos0 + 5]? = some d := by
    rw [List.getElem?_eq_getElem hi3]; exact ⟨_, rfl⟩
  have hhex4 : hex4 bs (q - pos0 + 2) = hex4 [d0, d1, d2, d3] 0 := by
    simp [hex4, hd0, hd1, hd2, hd3]
  have hsome4 : hex4 [d0, d1, d2, d3] 0 = some cp := by
    rw [← hhex4]; exact hhex
  obtain ⟨v0, v1, v2, v3, h0, h1, h2, h3, hV⟩ := n8v_hex4_some_digits hsome4
  have hr0 : readBytes s4.mem ((p + (q - pos0)) + 2) 1 = some [d0] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd0
  have hr1 : readBytes s4.mem ((p + (q - pos0)) + 3) 1 = some [d1] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd1
  have hr2 : readBytes s4.mem ((p + (q - pos0)) + 4) 1 = some [d2] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd2
  have hr3 : readBytes s4.mem ((p + (q - pos0)) + 5) 1 = some [d3] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd3
  obtain ⟨n4, s5, hn4, hrun5', hs5pc, hs5pre, hs5mem, hs5next, hor5, h22, hi5,
    hcv5, hsub5, hlen5, hxj5, hreason5, hoff5, hhex5⟩ :=
    n8v_hex4_chain_some_keep (env := s4.env) (s := s4) (a := p + (q - pos0)) (k := k)
      (q := q) (pos0 := pos0) (lx := bs.length) (xj := xj) (reason := reason)
      (off := off) (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3)
      hs4pc ha3_4 hr0 hr1 hr2 hr3 hinc4 hconv4 hsub4 hlen4 hxj4 hreason4 hoff4
      h0 h1 h2 h3
  have hrun5 : ∀ j, runFuel flatValidateCalls (n4 + j) flatValidateBodyBody s4
      = runFuel flatValidateCalls j flatValidateBodyBody s5 := by
    intro j
    rw [← n8uStateAt_self s4]
    exact hrun5' j
  have hV' : v0 * 0x1000 + v1 * 0x100 + v2 * 0x10 + v3 = cp := hV.symm
  have hlt16 : cp < 0x10000 := by
    have hle := hex4_le bs (q - pos0 + 2) hhex
    omega
  have hcp32 : cp < 2 ^ 32 := by omega
  have hcpn : (BitVec.ofNat 32 cp).toNat = cp := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcp32]
  have hcpbound : (BitVec.ofNat 32 cp).toNat < 0x110000 := by rw [hcpn]; omega
  have hpred_eq : (((evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32) |||
      (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32)) = 1)
      ↔ IsNoncharacter cp = true := by
    rw [n8u_noncharacter_test (BitVec.ofNat 32 cp) hcpbound, hcpn]
  have hpred : (((evalICmp .ult ((BitVec.ofNat 32 cp) + 0xffff0230#32) 0x00000020#32) |||
      (evalICmp .eq ((BitVec.ofNat 32 cp) &&& 0x0000fffe#32) 0x0000fffe#32)) = 1) :=
    hpred_eq.mpr hnc
  have h22' : lookupName s5.env "%22" = some (.int 32
      (BitVec.ofNat 32 cp &&& 0xfffffc00#32)) := by
    rw [hV'] at h22
    exact h22
  obtain ⟨hsltiff, hne8, hneC⟩ := n8u_mask_nonsurrogate hlt16 hsur
  have htail' : surrogateTail bs (q - pos0) cp = none := htail
  have hse75 : simpleEscape (0x75 : UInt8) = none := by simp [simpleEscape]
  have hesc : escapeAtCp bs (q - pos0) = some (cp, 6) := by
    simp [escapeAtCp, hc1, hse75, hhex, htail']
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.noncharacter (q - pos0)) := by
    have hlen : ¬ bs.length ≤ q - pos0 := by
      have := lt_length_of_getElem?_eq_some hb; omega
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc, hsur, hnc]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    have hlen : ¬ bs.length ≤ q - pos0 := by
      have := lt_length_of_getElem?_eq_some hb; omega
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc, hsur, hnc]
  let cx : BitVec 32 := BitVec.ofNat 32 cp &&& 0xfffffc00#32
  have h22c : lookupName s5.env "%22" = some (.int 32 cx) := h22'
  have hor5' : lookupName s5.env "%or.3.i" = some (.int 32 (BitVec.ofNat 32 cp)) := by
    simpa only [hV'] using hor5
  have hs5m : s5.mem = s.mem := by rw [hs5mem, hs4mem]
  have hbound : 11 + n4 + 5 ≤ 256 := by
    have := hn4; unfold flatValidateBodyArmBound at this; omega
  have hpre : ∀ j, runFuel flatValidateCalls (11 + n4 + j) flatValidateBodyBody s
      = runFuel flatValidateCalls j flatValidateBodyBody s5 :=
    n8u_prefix_trans hrun4 hrun5
  obtain ⟨M', hrun5s, hM5⟩ : ∃ M', runFuel flatValidateCalls 5 flatValidateBodyBody s5 =
      some (.ret (some (.int 32 0)) M') ∧
      M' = writeBytes (writeBytes (writeBytes s5.mem reason (natToBytes 16 4)) off
        (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := by
    by_cases hltD : cp < 0xD800
    · exact n8v_noncharacter_refuse_leaf29 s5 cp q reason off xj k cx hs5pc h22c
        (hsltiff.mpr hltD) hne8 hor5' hi5 hcv5 hreason5 hoff5 hxj5 hpred
        (by omega) hq64
    · have hsltF : BitVec.slt cx (0x0000dc00#32) = false := by
        cases h : BitVec.slt cx (0x0000dc00#32)
        · rfl
        · exact absurd (hsltiff.mp h) hltD
      exact n8v_noncharacter_refuse_leaf31 s5 cp q reason off xj k cx hs5pc h22c
        hsltF hneC hor5' hi5 hcv5 hreason5 hoff5 hxj5 hpred (by omega) hq64
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 16 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := by
    rw [hM5, hs5m]
  refine ⟨11 + n4 + 5, M', hbound, ?_, ?_⟩
  · exact (hpre 5).trans hrun5s
  · refine FlatValidateBodyExit.noncharacter M' (q - pos0) hres ?_ ?_ ?_ ?_
    · rw [show (wordBytes 8
          (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
          = wordBytes 8 (k + 1) from by rw [hcurs]]
      rw [hM']
      simpa only [wordBytes, natToBytes_length] using
        readBytes_writeBytes_same
          (writeBytes (writeBytes s.mem reason (natToBytes 16 4)) off (natToBytes q 8))
          (wordBytes 8 (k + 1)) (addr := xj)
    · rw [hM']
      rw [n8_readBytes_writeBytes_apart
          (m := writeBytes (writeBytes s.mem reason (natToBytes 16 4)) off (natToBytes q 8))
          (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
          (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
      rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 16 4))
          (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
          (h := by
            have h' : RegionsApart off 8 reason 4 := by
              rcases hreo with h | h
              · exact Or.inr h
              · exact Or.inl h
            simpa only [natToBytes_length] using h')]
      simpa only [natToBytes_length] using
        readBytes_writeBytes_same s.mem (natToBytes 16 4) (addr := reason)
    · rw [hM']
      rw [n8_readBytes_writeBytes_apart
          (m := writeBytes (writeBytes s.mem reason (natToBytes 16 4)) off (natToBytes q 8))
          (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
          (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
      rw [show q - pos0 + pos0 = q from by omega]
      simpa only [wordBytes, natToBytes_length] using
        readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 16 4))
          (natToBytes q 8) (addr := off)
    · rw [hM']
      rw [hmem]
      exact UnchangedOutside.write_le (a := xj) (w := 8)
        (UnchangedOutside.write_le (a := off) (w := 8)
          (UnchangedOutside.write_le (a := reason) (w := 4)
            (UnchangedOutside.write_le (a := next) (w := 4)
              (UnchangedOutside.refl' mem0 _)
              ⟨(next, 4), by simp, by omega, by omega⟩
              (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
            ⟨(reason, 4), by simp, by omega, by omega⟩
            (bs := natToBytes 16 4) (by simp [natToBytes_length]))
          ⟨(off, 8), by simp, by omega, by omega⟩
          (bs := natToBytes q 8) (by simp [natToBytes_length]))
        ⟨(xj, 8), by simp, by omega, by omega⟩
        (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_noncharacter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_noncharacter


/-! ### The unknown-escape refusal -/

private theorem n8_evalICmp_slt_zero_of {w : Nat} {x a : BitVec w}
    (h : BitVec.slt x a = false) : evalICmp .slt x a = (0 : BitVec 1) := by
  rw [BitVec.slt_eq_decide] at h
  have h' : ¬ (x.toInt < a.toInt) := of_decide_eq_false h
  have hle : a.toInt ≤ x.toInt := not_lt.mp h'
  simp [evalICmp, BitVec.slt_eq_decide, not_lt.mpr hle]

private theorem n8_evalICmp_slt_one_of {w : Nat} {x a : BitVec w}
    (h : BitVec.slt x a = true) : evalICmp .slt x a = (1 : BitVec 1) := by
  rw [BitVec.slt_eq_decide] at h
  have h' : x.toInt < a.toInt := of_decide_eq_true h
  simp [evalICmp, BitVec.slt_eq_decide, h']

private theorem n8_evalICmp_eq_zero_of {w : Nat} {x a : BitVec w}
    (h : ¬ x = a) : evalICmp .eq x a = (0 : BitVec 1) := by
  simp [evalICmp, h]

/-! ## P36 — the refusal walk to `cleanup134.sink.split` -/

set_option maxRecDepth 100000 in
private theorem n8_chain_to_sink {c1 : UInt8} (t : State)
    (hpc : t.pc = "NodeBlock27")
    (h3 : lookupName t.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)))
    (hsimple : simpleEscape c1 = none) (hnotu : c1 ≠ 0x75) :
    ∃ (n : Nat) (s' : State) (L : String), n ≤ 5 ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody t
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some L ∧
      L ∈ ["LeafBlock", "LeafBlock1", "LeafBlock3", "LeafBlock5", "LeafBlock11",
            "LeafBlock13", "LeafBlock17", "LeafBlock19"] ∧
      s'.mem = t.mem ∧ s'.next = t.next ∧
      lookupName s'.env "%inc" = lookupName t.env "%inc" ∧
      lookupName s'.env "%conv" = lookupName t.env "%conv" ∧
      lookupName s'.env "%sub" = lookupName t.env "%sub" ∧
      lookupName s'.env "%arrayidx3" = lookupName t.env "%arrayidx3" ∧
      lookupName s'.env "%xj" = lookupName t.env "%xj" ∧
      lookupName s'.env "%reason" = lookupName t.env "%reason" ∧
      lookupName s'.env "%off" = lookupName t.env "%off" ∧
      lookupName s'.env "%lo" = lookupName t.env "%lo" ∧
      lookupName s'.env "%nxp" = lookupName t.env "%nxp" ∧
      lookupName s'.env "%p" = lookupName t.env "%p" ∧
      lookupName s'.env "%xp" = lookupName t.env "%xp" ∧
      lookupName s'.env "%pos0" = lookupName t.env "%pos0" ∧
      lookupName s'.env "%add" = lookupName t.env "%add" := by
  -- the eight simple escapes are excluded by `hsimple`
  have hne22 : c1 ≠ 0x22 := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne5c : c1 ≠ 0x5C := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne2f : c1 ≠ 0x2F := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne62 : c1 ≠ 0x62 := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne66 : c1 ≠ 0x66 := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne6e : c1 ≠ 0x6E := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne72 : c1 ≠ 0x72 := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  have hne74 : c1 ≠ 0x74 := by
    intro hc; rw [hc] at hsimple; exact absurd hsimple (by decide)
  -- a `BitVec` equality at the switch value reads back as a byte equality
  have hbitOf : ∀ (b : UInt8),
      BitVec.ofNat 8 c1.toNat = BitVec.ofNat 8 b.toNat → c1 = b := by
    intro b hb
    apply UInt8.toNat_inj.mp
    have h := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_ofNat] at h
    have h1 : c1.toNat < 2 ^ 8 := by simpa using c1.toBitVec.isLt
    have h2 : b.toNat < 2 ^ 8 := by simpa using b.toBitVec.isLt
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    exact h
  -- `NodeBlock27`
  cases hP28 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x66#8
  · -- false: `NodeBlock25`
    let t1 : State := n8_jmp t "%Pivot28" 0 "NodeBlock25" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t = .jump t1 :=
      n8_chainStep_zero (t := t) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3)
        (hbit := n8_evalICmp_slt_zero_of hP28)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3
    have hpc1 : t1.pc = "NodeBlock25" := rfl
    cases hP26 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x72#8
    · -- false: `NodeBlock23`
      let t2 : State := n8_jmp t1 "%Pivot26" 0 "NodeBlock23" "NodeBlock25"
      have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
        n8_chainStep_zero (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
          (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
          (kk := 0x72#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc1)
          (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
          (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1)
          (hbit := n8_evalICmp_slt_zero_of hP26)
      have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
        simp only [t2, t1, n8_jmp]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h3
      have hpc2 : t2.pc = "NodeBlock23" := rfl
      cases hP24 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x74#8
      · -- false: `NodeBlock21`
        let t3 : State := n8_jmp t2 "%Pivot24" 0 "NodeBlock21" "NodeBlock23"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_zero (t := t2) (name := "NodeBlock23") (dd := "%Pivot24") (src := "%3")
            (tgt1 := "LeafBlock17") (tgt2 := "NodeBlock21") (w := 8) (pred := .slt)
            (kk := 0x74#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock23)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_zero_of hP24)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "NodeBlock21" := rfl
        cases hP22 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x75#8
        · -- false: `LeafBlock19`, then the false equality is the sink
          let t4 : State := n8_jmp t3 "%Pivot22" 0 "LeafBlock19" "NodeBlock21"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "NodeBlock21") (dd := "%Pivot22") (src := "%3")
              (tgt1 := "cleanup131") (tgt2 := "LeafBlock19") (w := 8) (pred := .slt)
              (kk := 0x75#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock21)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_slt_zero_of hP22)
          have h3_4 : lookupName t4.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
            simp only [t4, t3, t2, t1, n8_jmp]
            repeat rw [lookupName_cons_ne _ _ (by decide)]
            exact h3
          have hpc4 : t4.pc = "LeafBlock19" := rfl
          by_cases hE : BitVec.ofNat 8 c1.toNat = 0x75#8
          · exact absurd (hbitOf 0x75 (by simpa using hE)) hnotu
          · let t5 : State := n8_jmp t4 "%SwitchLeaf20" 0 "cleanup134.sink.split" "LeafBlock19"
            have hs5 : step flatValidateCalls flatValidateBodyBody t4 = .jump t5 :=
              n8_chainStep_zero (t := t4) (name := "LeafBlock19") (dd := "%SwitchLeaf20")
                (src := "%3") (tgt1 := "lor.lhs.false47") (tgt2 := "cleanup134.sink.split")
                (w := 8) (pred := .eq) (kk := 0x75#8) (v := (BitVec.ofNat 8 c1.toNat))
                (hpc := hpc4)
                (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock19)
                (hinstrs := by rfl) (hterm := by rfl) (hval := h3_4)
                (hbit := n8_evalICmp_eq_zero_of hE)
            refine ⟨5, t5, "LeafBlock19", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j
              rw [show 5 + j = (4 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
              rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
              rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
              rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs4]
              rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs5]
            all_goals
              (simp only [t5, t4, t3, t2, t1, n8_jmp]
               repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
        · -- true: `NodeBlock21` tests `%Pivot22`, so `c1 = 0x74`; contradiction
          have hzero : ¬ (BitVec.ofNat 8 c1.toNat).toInt < (0x74#8 : BitVec 8).toInt := by
            have h := hP24
            rw [BitVec.slt_eq_decide] at h
            exact of_decide_eq_false h
          have hone : (BitVec.ofNat 8 c1.toNat).toInt < (0x75#8 : BitVec 8).toInt := by
            have h := hP22
            rw [BitVec.slt_eq_decide] at h
            exact of_decide_eq_true h
          have hk74 : (0x74#8 : BitVec 8).toInt = 116 := by decide
          have hk75 : (0x75#8 : BitVec 8).toInt = 117 := by decide
          rw [hk74] at hzero
          rw [hk75] at hone
          have hv : BitVec.ofNat 8 c1.toNat = 0x74#8 := by
            apply BitVec.toInt_inj.mp
            rw [hk74]
            omega
          exact absurd (hbitOf 0x74 (by simpa using hv)) hne74
      · -- true: `LeafBlock17`
        let t3 : State := n8_jmp t2 "%Pivot24" 1 "LeafBlock17" "NodeBlock23"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_one (t := t2) (name := "NodeBlock23") (dd := "%Pivot24") (src := "%3")
            (tgt1 := "LeafBlock17") (tgt2 := "NodeBlock21") (w := 8) (pred := .slt)
            (kk := 0x74#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock23)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_one_of hP24)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock17" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x72#8
        · exact absurd (hbitOf 0x72 (by simpa using hE)) hne72
        · let t4 : State := n8_jmp t3 "%SwitchLeaf18" 0 "cleanup134.sink.split" "LeafBlock17"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock17") (dd := "%SwitchLeaf18")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x72#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock17)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock17", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
    · -- true: `NodeBlock15`
      let t2 : State := n8_jmp t1 "%Pivot26" 1 "NodeBlock15" "NodeBlock25"
      have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
        n8_chainStep_one (t := t1) (name := "NodeBlock25") (dd := "%Pivot26") (src := "%3")
          (tgt1 := "NodeBlock15") (tgt2 := "NodeBlock23") (w := 8) (pred := .slt)
          (kk := 0x72#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc1)
          (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock25)
          (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1)
          (hbit := n8_evalICmp_slt_one_of hP26)
      have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
        simp only [t2, t1, n8_jmp]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h3
      have hpc2 : t2.pc = "NodeBlock15" := rfl
      cases hP16 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x6E#8
      · -- false: `LeafBlock13`
        let t3 : State := n8_jmp t2 "%Pivot16" 0 "LeafBlock13" "NodeBlock15"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_zero (t := t2) (name := "NodeBlock15") (dd := "%Pivot16") (src := "%3")
            (tgt1 := "LeafBlock11") (tgt2 := "LeafBlock13") (w := 8) (pred := .slt)
            (kk := 0x6E#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock15)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_zero_of hP16)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock13" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x6E#8
        · exact absurd (hbitOf 0x6E (by simpa using hE)) hne6e
        · let t4 : State := n8_jmp t3 "%SwitchLeaf14" 0 "cleanup134.sink.split" "LeafBlock13"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock13") (dd := "%SwitchLeaf14")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x6E#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock13)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock13", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
      · -- true: `LeafBlock11`
        let t3 : State := n8_jmp t2 "%Pivot16" 1 "LeafBlock11" "NodeBlock15"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_one (t := t2) (name := "NodeBlock15") (dd := "%Pivot16") (src := "%3")
            (tgt1 := "LeafBlock11") (tgt2 := "LeafBlock13") (w := 8) (pred := .slt)
            (kk := 0x6E#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock15)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_one_of hP16)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock11" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x66#8
        · exact absurd (hbitOf 0x66 (by simpa using hE)) hne66
        · let t4 : State := n8_jmp t3 "%SwitchLeaf12" 0 "cleanup134.sink.split" "LeafBlock11"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock11") (dd := "%SwitchLeaf12")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x66#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock11)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock11", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
  · -- true: `NodeBlock9`
    let t1 : State := n8_jmp t "%Pivot28" 1 "NodeBlock9" "NodeBlock27"
    have hs1 : step flatValidateCalls flatValidateBodyBody t = .jump t1 :=
      n8_chainStep_one (t := t) (name := "NodeBlock27") (dd := "%Pivot28") (src := "%3")
        (tgt1 := "NodeBlock9") (tgt2 := "NodeBlock25") (w := 8) (pred := .slt)
        (kk := 0x66#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc)
        (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock27)
        (hinstrs := by rfl) (hterm := by rfl) (hval := h3)
        (hbit := n8_evalICmp_slt_one_of hP28)
    have h3_1 : lookupName t1.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
      simp only [t1, n8_jmp]
      rw [lookupName_cons_ne _ _ (by decide)]
      exact h3
    have hpc1 : t1.pc = "NodeBlock9" := rfl
    cases hP10 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x5C#8
    · -- false: `NodeBlock7`
      let t2 : State := n8_jmp t1 "%Pivot10" 0 "NodeBlock7" "NodeBlock9"
      have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
        n8_chainStep_zero (t := t1) (name := "NodeBlock9") (dd := "%Pivot10") (src := "%3")
          (tgt1 := "NodeBlock") (tgt2 := "NodeBlock7") (w := 8) (pred := .slt)
          (kk := 0x5C#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc1)
          (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock9)
          (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1)
          (hbit := n8_evalICmp_slt_zero_of hP10)
      have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
        simp only [t2, t1, n8_jmp]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h3
      have hpc2 : t2.pc = "NodeBlock7" := rfl
      cases hP8 : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x62#8
      · -- false: `LeafBlock5`
        let t3 : State := n8_jmp t2 "%Pivot8" 0 "LeafBlock5" "NodeBlock7"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_zero (t := t2) (name := "NodeBlock7") (dd := "%Pivot8") (src := "%3")
            (tgt1 := "LeafBlock3") (tgt2 := "LeafBlock5") (w := 8) (pred := .slt)
            (kk := 0x62#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock7)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_zero_of hP8)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock5" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x62#8
        · exact absurd (hbitOf 0x62 (by simpa using hE)) hne62
        · let t4 : State := n8_jmp t3 "%SwitchLeaf6" 0 "cleanup134.sink.split" "LeafBlock5"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock5") (dd := "%SwitchLeaf6")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x62#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock5)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock5", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
      · -- true: `LeafBlock3`
        let t3 : State := n8_jmp t2 "%Pivot8" 1 "LeafBlock3" "NodeBlock7"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_one (t := t2) (name := "NodeBlock7") (dd := "%Pivot8") (src := "%3")
            (tgt1 := "LeafBlock3") (tgt2 := "LeafBlock5") (w := 8) (pred := .slt)
            (kk := 0x62#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock7)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_one_of hP8)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock3" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x5C#8
        · exact absurd (hbitOf 0x5C (by simpa using hE)) hne5c
        · let t4 : State := n8_jmp t3 "%SwitchLeaf4" 0 "cleanup134.sink.split" "LeafBlock3"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock3") (dd := "%SwitchLeaf4")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x5C#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock3)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock3", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
    · -- true: `NodeBlock`
      let t2 : State := n8_jmp t1 "%Pivot10" 1 "NodeBlock" "NodeBlock9"
      have hs2 : step flatValidateCalls flatValidateBodyBody t1 = .jump t2 :=
        n8_chainStep_one (t := t1) (name := "NodeBlock9") (dd := "%Pivot10") (src := "%3")
          (tgt1 := "NodeBlock") (tgt2 := "NodeBlock7") (w := 8) (pred := .slt)
          (kk := 0x5C#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc1)
          (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock9)
          (hinstrs := by rfl) (hterm := by rfl) (hval := h3_1)
          (hbit := n8_evalICmp_slt_one_of hP10)
      have h3_2 : lookupName t2.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
        simp only [t2, t1, n8_jmp]
        repeat rw [lookupName_cons_ne _ _ (by decide)]
        exact h3
      have hpc2 : t2.pc = "NodeBlock" := rfl
      cases hPv : BitVec.slt (BitVec.ofNat 8 c1.toNat) 0x2F#8
      · -- false: `LeafBlock1`
        let t3 : State := n8_jmp t2 "%Pivot" 0 "LeafBlock1" "NodeBlock"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_zero (t := t2) (name := "NodeBlock") (dd := "%Pivot") (src := "%3")
            (tgt1 := "LeafBlock") (tgt2 := "LeafBlock1") (w := 8) (pred := .slt)
            (kk := 0x2F#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_zero_of hPv)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock1" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x2F#8
        · exact absurd (hbitOf 0x2F (by simpa using hE)) hne2f
        · let t4 : State := n8_jmp t3 "%SwitchLeaf2" 0 "cleanup134.sink.split" "LeafBlock1"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock1") (dd := "%SwitchLeaf2")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x2F#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock1)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock1", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)
      · -- true: `LeafBlock`
        let t3 : State := n8_jmp t2 "%Pivot" 1 "LeafBlock" "NodeBlock"
        have hs3 : step flatValidateCalls flatValidateBodyBody t2 = .jump t3 :=
          n8_chainStep_one (t := t2) (name := "NodeBlock") (dd := "%Pivot") (src := "%3")
            (tgt1 := "LeafBlock") (tgt2 := "LeafBlock1") (w := 8) (pred := .slt)
            (kk := 0x2F#8) (v := (BitVec.ofNat 8 c1.toNat)) (hpc := hpc2)
            (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_NodeBlock)
            (hinstrs := by rfl) (hterm := by rfl) (hval := h3_2)
            (hbit := n8_evalICmp_slt_one_of hPv)
        have h3_3 : lookupName t3.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
          simp only [t3, t2, t1, n8_jmp]
          repeat rw [lookupName_cons_ne _ _ (by decide)]
          exact h3
        have hpc3 : t3.pc = "LeafBlock" := rfl
        by_cases hE : BitVec.ofNat 8 c1.toNat = 0x22#8
        · exact absurd (hbitOf 0x22 (by simpa using hE)) hne22
        · let t4 : State := n8_jmp t3 "%SwitchLeaf" 0 "cleanup134.sink.split" "LeafBlock"
          have hs4 : step flatValidateCalls flatValidateBodyBody t3 = .jump t4 :=
            n8_chainStep_zero (t := t3) (name := "LeafBlock") (dd := "%SwitchLeaf")
              (src := "%3") (tgt1 := "cleanup131") (tgt2 := "cleanup134.sink.split")
              (w := 8) (pred := .eq) (kk := 0x22#8) (v := (BitVec.ofNat 8 c1.toNat))
              (hpc := hpc3)
              (hfind := JsonTapeValidateIR.flatValidateBody_findBlock_LeafBlock)
              (hinstrs := by rfl) (hterm := by rfl) (hval := h3_3)
              (hbit := n8_evalICmp_eq_zero_of hE)
          refine ⟨4, t4, "LeafBlock", by omega, ?_, rfl, rfl, by decide, rfl, rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            rw [show 4 + j = (3 + j) + 1 from by omega, n8_runFuel_jump_succ hs1]
            rw [show 3 + j = (2 + j) + 1 from by omega, n8_runFuel_jump_succ hs2]
            rw [show 2 + j = (1 + j) + 1 from by omega, n8_runFuel_jump_succ hs3]
            rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hs4]
          all_goals
            (simp only [t4, t3, t2, t1, n8_jmp]
             repeat rw [lookupName_cons_ne _ _ (by decide)] <;> rfl)

theorem flatValidateBody_exec_badEscape_unknown
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b c1 : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some c1)
    (hnotu : c1 ≠ 0x75) (hsimple : simpleEscape c1 = none) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhead' := hhead
  have hhyps' := hhyps
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hbs64 : bs.length < 2 ^ 64 := by omega
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbsmem : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  obtain ⟨t, hrun3, htpc, htmem, htnext, ht2, hta3, htsub, htconv, htinc, htp,
    htxp, htxj, htreason, htoff, htlo, htpos0, htlen, htadd, htnxp⟩ :=
    n8_prefix_to_lor hhead' hhyps' hq hb hctl
  obtain ⟨sa, hstepa, hsapc, hsapre, hsamem, hsanext, hsaenv⟩ :=
    n8_lorLhsFalse_step (bs := bs) (pos0 := pos0) (q := q) t htpc htsub htlen
      hq32 hbs64 hc1
  have hp_a : lookupName sa.env "%p" = some (.ptr p) := by
    rw [hsaenv, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htp
  have hadd13_a : lookupName sa.env "%add13"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
    rw [hsaenv]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbytes_a : readBytes sa.mem p bs.length = some bs := by
    rw [hsamem, htmem]
    exact hbsmem
  obtain ⟨sb, hstepb, hsbpc, hsbpre, hsbmem, hsbnext, hsbenv⟩ :=
    n8_ifEnd17_step (bs := bs) (p := p) (pos0 := pos0) (q := q) sa hsapc hp_a
      hadd13_a hbytes_a hq32 hc1
  have h3_b : lookupName sb.env "%3" = some (.int 8 (BitVec.ofNat 8 c1.toNat)) := by
    rw [hsbenv]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  have hv_inc_b : lookupName sb.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htinc
  have hv_conv_b : lookupName sb.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htconv
  have hv_sub_b : lookupName sb.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htsub
  have hv_a3_b : lookupName sb.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hta3
  have hv_xj_b : lookupName sb.env "%xj" = some (.ptr xj) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htxj
  have hv_reason_b : lookupName sb.env "%reason" = some (.ptr reason) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htreason
  have hv_off_b : lookupName sb.env "%off" = some (.ptr off) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htoff
  obtain ⟨n, s3, L, hn, hrun_chain, hpc3, hpre3, hL, hmem3, hnext3,
    hinc3eq, hconv3eq, hsub3eq, ha3_3eq, hxj3eq, hreason3eq, hoff3eq, hlo3eq,
    hnxp3eq, hp3eq, hxp3eq, hpos03eq, hadd3eq⟩ :=
    n8_chain_to_sink (c1 := c1) sb hsbpc h3_b hsimple hnotu
  have hinc3 : lookupName s3.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hinc3eq]; exact hv_inc_b
  have hconv3 : lookupName s3.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hconv3eq]; exact hv_conv_b
  have hreason3 : lookupName s3.env "%reason" = some (.ptr reason) := by
    rw [hreason3eq]; exact hv_reason_b
  have hoff3 : lookupName s3.env "%off" = some (.ptr off) := by
    rw [hoff3eq]; exact hv_off_b
  have hxj3 : lookupName s3.env "%xj" = some (.ptr xj) := by
    rw [hxj3eq]; exact hv_xj_b
  have hincR : phiIncoming L
      [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
       ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
       ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
       ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
       ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))]
      = some (.imm (.int 32 (0x00000006#32))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hincC : phiIncoming L
      [("if.end95.thread232", (Operand.reg "%inc")),
       ("if.end", (Operand.reg "%inc")),
       ("lor.lhs.false", (Operand.reg "%inc")),
       ("if.end8", (Operand.reg "%inc")),
       ("lor.lhs.false47", (Operand.reg "%inc")),
       ("if.else17.3.i", (Operand.reg "%inc")),
       ("if.else17.2.i", (Operand.reg "%inc")),
       ("if.else17.1.i", (Operand.reg "%inc")),
       ("if.else17.i", (Operand.reg "%inc")),
       ("if.then61", (Operand.reg "%inc")),
       ("land.lhs.true65", (Operand.reg "%inc")),
       ("land.lhs.true71", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc")),
       ("if.end106", (Operand.reg "%k.3")),
       ("LeafBlock", (Operand.reg "%inc")),
       ("LeafBlock1", (Operand.reg "%inc")),
       ("LeafBlock3", (Operand.reg "%inc")),
       ("LeafBlock5", (Operand.reg "%inc")),
       ("LeafBlock11", (Operand.reg "%inc")),
       ("LeafBlock13", (Operand.reg "%inc")),
       ("LeafBlock17", (Operand.reg "%inc")),
       ("LeafBlock19", (Operand.reg "%inc"))]
      = some (.reg "%inc") := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hop : evalOperand (n8uStateAt s3.env s3) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of s3.env s3 "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hinc3
  have hs3self : n8uStateAt s3.env s3 = s3 := n8uStateAt_self s3
  obtain ⟨s4, hstep4', hs4pc, hs4pre, hs4mem, hs4next, hs4env⟩ :=
    n8u_sink_split_step (env := s3.env) (s := s3) (P := L)
      (rw := (0x00000006#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      hpc3 hpre3 hincR hincC hop hq64 hconv3 hreason3 hoff3
  have hstep4 : step flatValidateCalls flatValidateBodyBody s3 = .jump s4 := by
    simpa only [hs3self] using hstep4'
  have hxj4 : lookupName s4.env "%xj" = some (.ptr xj) := by
    rw [hs4env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxj3
  have hinc4 : lookupName s4.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs4env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s5, hstep5', hs5mem⟩ :=
    n8u_cleanup134_step (env := s4.env) (s := s4) (j := k + 1) (xj := xj)
      hs4pc hs4pre hinc4 hxj4 (by omega)
  have hs4self : n8uStateAt s4.env s4 = s4 := n8uStateAt_self s4
  have hstep5 : step flatValidateCalls flatValidateBodyBody s4 =
      .ret (some (.int 32 0)) s5 := by
    simpa only [hs4self] using hstep5'
  let M' : Mem := writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
    (natToBytes q 8)) xj (wordBytes 8 (k + 1))
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := rfl
  have hs5memM : s5.mem = M' := by
    rw [hM']
    rw [hs5mem, hs4mem, hmem3, hsbmem, hsamem, htmem]
    simp only [show (0x00000006#32).toNat = 6 from by decide]
  have h1 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody t
      = runFuel flatValidateCalls j flatValidateBodyBody sa := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepa j]
  have h2 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sa
      = runFuel flatValidateCalls j flatValidateBodyBody sb := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepb j]
  have hr1 := n8u_prefix_trans hrun3 h1
  have hr2 := n8u_prefix_trans hr1 h2
  have hmain := n8u_prefix_trans hr2 hrun_chain
  have hrun : runFuel flatValidateCalls (7 + n) flatValidateBodyBody s =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 7 + n = (3 + 1 + 1 + n) + 2 from by omega]
    rw [hmain 2]
    rw [show 2 = 1 + 1 from by omega, n8_runFuel_jump_succ hstep4]
    simpa only [hs5memM] using hex_runFuel_ret_one hstep5
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb
    omega
  have hesc : escapeAtCp bs (q - pos0) = none := by
    simp [escapeAtCp, hc1, hsimple, hnotu]
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.badEscape (q - pos0)) := by
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc]
  refine ⟨7 + n, M', by omega, hrun, ?_⟩
  refine FlatValidateBodyExit.badEscape M' (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    rw [hM']
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 6 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreo with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 6 4) (addr := reason)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 6 4))
        (natToBytes q 8) (addr := off)
  · rw [hM']
    rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 6 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_badEscape_unknown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_badEscape_unknown

/-! ### The failing `\u` digit chain -/

private theorem n8v_hex4_chain_none_keep
    (env : Env) (s : State) (a k q pos0 : Nat) (d0 d1 d2 d3 : UInt8)
    {lx xj reason off : Nat}
    (hpc : s.pc = "if.end52")
    (harr : lookupName env "%arrayidx3" = some (.ptr a))
    (hr0 : readBytes s.mem (a + 2) 1 = some [d0])
    (hr1 : readBytes s.mem (a + 3) 1 = some [d1])
    (hr2 : readBytes s.mem (a + 4) 1 = some [d2])
    (hr3 : readBytes s.mem (a + 5) 1 = some [d3])
    (hinc0 : lookupName env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))))
    (hconv0 : lookupName env "%conv" = some (.int 64 (BitVec.ofNat 64 q)))
    (hsub0 : lookupName env "%sub" = some (.int 64 (BitVec.ofNat 64 (q - pos0))))
    (hlen0 : lookupName env "%len" = some (.int 64 (BitVec.ofNat 64 lx)))
    (hxj0 : lookupName env "%xj" = some (.ptr xj))
    (hreason0 : lookupName env "%reason" = some (.ptr reason))
    (hoff0 : lookupName env "%off" = some (.ptr off))
    (hnone : hex4 [d0, d1, d2, d3] 0 = none) :
    ∃ (n : Nat) (P : String) (s' : State), n ≤ flatValidateBodyArmBound ∧
      (∀ j, runFuel flatValidateCalls (n + j) flatValidateBodyBody (n8uStateAt env s)
        = runFuel flatValidateCalls j flatValidateBodyBody s') ∧
      s'.pc = "cleanup134.sink.split" ∧ s'.pre = some P ∧
      (P = "if.else17.i" ∨ P = "if.else17.1.i" ∨ P = "if.else17.2.i" ∨
        P = "if.else17.3.i") ∧
      phiIncoming P n8uSinkReasonPhi = some (.imm (.int 32 6)) ∧
      s'.mem = s.mem ∧ s'.next = s.next ∧
      lookupName s'.env "%inc" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) ∧
      lookupName s'.env "%reason" = some (.ptr reason) ∧
      lookupName s'.env "%off" = some (.ptr off) ∧
      lookupName s'.env "%xj" = some (.ptr xj) := by
  cases hd0 : hexDigit d0 with
  | none =>
    obtain ⟨n, P, s', hn, hrun, hpc', hpre', hdisj, hreason, hmem, hnext, hinc',
      hconvF, hreasonF, hoffF, hxjF⟩ :=
      n8u_sink_of_fail0 env s a k q pos0 d0 hpc harr hr0 hinc0 hconv0 hsub0 hd0
    have hconv' : lookupName s'.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
      rw [hconvF]; exact hconv0
    have hreason' : lookupName s'.env "%reason" = some (.ptr reason) := by
      rw [hreasonF]; exact hreason0
    have hoff' : lookupName s'.env "%off" = some (.ptr off) := by
      rw [hoffF]; exact hoff0
    have hxj' : lookupName s'.env "%xj" = some (.ptr xj) := by
      rw [hxjF]; exact hxj0
    exact ⟨n, P, s', by unfold flatValidateBodyArmBound; omega, hrun, hpc', hpre',
      hdisj, hreason, hmem, hnext, hinc', hconv', hreason', hoff', hxj'⟩
  | some v0 =>
    obtain ⟨n0, P0, cx0, s0, hn0, hrun0, hpc0, hpre0, hinc0', hc0, hmem0, hnext0,
      hcvi0, harr0, hi0, hcv0, hsb0, hlenS0, hxjS0, hreasonS0, hoffS0⟩ :=
      n8u_ifEnd52_push_full env s a k q pos0 d0 v0 hpc harr hr0 hinc0 hconv0 hsub0
        hlen0 hxj0 hreason0 hoff0 hd0
    have hread1' : readBytes s0.mem (a + 3) 1 = some [d1] := by rw [hmem0]; exact hr1
    cases hd1 : hexDigit d1 with
    | none =>
      obtain ⟨n1, P1, s1, hn1, hrun1, hpc1, hpre1, hdisj, hreason, hmem1, hnext1,
        hinc1, hconvF, hreasonF, hoffF, hxjF⟩ :=
        n8u_sink_of_fail1 s0.env s0 P0 cx0 (BitVec.ofNat 32 d0.toNat) a k q pos0 d1
          hpc0 hpre0 hinc0' hcvi0 harr0 hread1' hi0 hcv0 hsb0 hd1
      have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
          = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
        intro j
        rw [← n8uStateAt_self s0]
        exact hrun1 j
      have hr := n8u_prefix_trans hrun0 hrun1'
      have hmem1s : s1.mem = s.mem := by rw [hmem1, hmem0]
      have hnext1s : s1.next = s.next := by rw [hnext1, hnext0]
      have hconv1 : lookupName s1.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
        rw [hconvF]; exact hcv0
      have hreason1 : lookupName s1.env "%reason" = some (.ptr reason) := by
        rw [hreasonF]; exact hreasonS0
      have hoff1 : lookupName s1.env "%off" = some (.ptr off) := by
        rw [hoffF]; exact hoffS0
      have hxj1 : lookupName s1.env "%xj" = some (.ptr xj) := by
        rw [hxjF]; exact hxjS0
      exact ⟨n0 + n1, P1, s1, by unfold flatValidateBodyArmBound; omega, hr, hpc1,
        hpre1, hdisj, hreason, hmem1s, hnext1s, hinc1, hconv1, hreason1, hoff1, hxj1⟩
    | some v1 =>
      obtain ⟨n1, P1, cx1, s1, hn1, hrun1, hpc1, hpre1, hinc1', hc1, hmem1, hnext1,
        hsubi1, hcv1, h8_1, harr1, hi1, hcv1', hsb1, hlenS1, hxjS1, hreasonS1,
        hoffS1⟩ :=
        n8u_forIncI_push_full s0.env s0 P0 cx0 (BitVec.ofNat 32 d0.toNat) a k q pos0 d1 v0 v1
          hc0 hpc0 hpre0 hinc0' hcvi0 harr0 hread1' hi0 hcv0 hsb0 hlenS0 hxjS0 hreasonS0
          hoffS0 hd1
      have hread2' : readBytes s1.mem (a + 4) 1 = some [d2] := by
        rw [hmem1, hmem0]; exact hr2
      cases hd2 : hexDigit d2 with
      | none =>
        obtain ⟨n2, P2, s2, hn2, hrun2, hpc2, hpre2, hdisj, hreason, hmem2, hnext2,
          hinc2, hconvF, hreasonF, hoffF, hxjF⟩ :=
          n8u_sink_of_fail2 s1.env s1 P1 cx1 (BitVec.ofNat 32 d1.toNat) a k q pos0 d2
            hpc1 hpre1 hinc1' hcv1 harr1 hread2' hi1 hcv1' hsb1 hd2
        have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
            = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
          intro j
          rw [← n8uStateAt_self s0]
          exact hrun1 j
        have hrun2' : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
            = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
          intro j
          rw [← n8uStateAt_self s1]
          exact hrun2 j
        have hr := n8u_prefix_trans (n8u_prefix_trans hrun0 hrun1') hrun2'
        have hmem2s : s2.mem = s.mem := by rw [hmem2, hmem1, hmem0]
        have hnext2s : s2.next = s.next := by rw [hnext2, hnext1, hnext0]
        have hconv2 : lookupName s2.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
          rw [hconvF]; exact hcv1' 
        have hreason2 : lookupName s2.env "%reason" = some (.ptr reason) := by
          rw [hreasonF]; exact hreasonS1
        have hoff2 : lookupName s2.env "%off" = some (.ptr off) := by
          rw [hoffF]; exact hoffS1
        have hxj2 : lookupName s2.env "%xj" = some (.ptr xj) := by
          rw [hxjF]; exact hxjS1
        exact ⟨n0 + n1 + n2, P2, s2, by unfold flatValidateBodyArmBound; omega, hr,
          hpc2, hpre2, hdisj, hreason, hmem2s, hnext2s, hinc2, hconv2, hreason2, hoff2,
          hxj2⟩
      | some v2 =>
        obtain ⟨n2, P2, cx2, s2, hn2, hrun2, hpc2, hpre2, hinc2', hc2, hmem2, hnext2,
          hsub1_2, hcv2, h12_2, hsubi2, harr2, hi2, hcv2', hsb2, hlenS2, hxjS2,
          hreasonS2, hoffS2⟩ :=
          n8u_forInc1I_push_full s1.env s1 P1 cx1 (BitVec.ofNat 32 d1.toNat) a k q pos0 d2
            v0 v1 v2 hc1 hpc1 hpre1 hinc1' hcv1 harr1 hread2' hsubi1 hi1 hcv1' hsb1
            hlenS1 hxjS1 hreasonS1 hoffS1 hd2
        have hread3' : readBytes s2.mem (a + 5) 1 = some [d3] := by
          rw [hmem2, hmem1, hmem0]; exact hr3
        have hd3none : hexDigit d3 = none := n8u_hex4_none_first hnone hd0 hd1 hd2
        obtain ⟨n3, P3, s3, hn3, hrun3, hpc3, hpre3, hdisj, hreason, hmem3, hnext3,
          hinc3, hconvF, hreasonF, hoffF, hxjF⟩ :=
          n8u_sink_of_fail3 s2.env s2 P2 cx2 a k q pos0 d2 d3 v0 v1
            hpc2 hpre2 hinc2' hcv2 hsubi2 hsub1_2 harr2 hread3' hi2 hcv2' hsb2 hd3none
        have hrun1' : ∀ j, runFuel flatValidateCalls (n1 + j) flatValidateBodyBody s0
            = runFuel flatValidateCalls j flatValidateBodyBody s1 := by
          intro j
          rw [← n8uStateAt_self s0]
          exact hrun1 j
        have hrun2' : ∀ j, runFuel flatValidateCalls (n2 + j) flatValidateBodyBody s1
            = runFuel flatValidateCalls j flatValidateBodyBody s2 := by
          intro j
          rw [← n8uStateAt_self s1]
          exact hrun2 j
        have hrun3' : ∀ j, runFuel flatValidateCalls (n3 + j) flatValidateBodyBody s2
            = runFuel flatValidateCalls j flatValidateBodyBody s3 := by
          intro j
          rw [← n8uStateAt_self s2]
          exact hrun3 j
        have hr := n8u_prefix_trans (n8u_prefix_trans (n8u_prefix_trans hrun0 hrun1')
          hrun2') hrun3'
        have hmem3s : s3.mem = s.mem := by rw [hmem3, hmem2, hmem1, hmem0]
        have hnext3s : s3.next = s.next := by rw [hnext3, hnext2, hnext1, hnext0]
        have hconv3 : lookupName s3.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
          rw [hconvF]; exact hcv2' 
        have hreason3 : lookupName s3.env "%reason" = some (.ptr reason) := by
          rw [hreasonF]; exact hreasonS2
        have hoff3 : lookupName s3.env "%off" = some (.ptr off) := by
          rw [hoffF]; exact hoffS2
        have hxj3 : lookupName s3.env "%xj" = some (.ptr xj) := by
          rw [hxjF]; exact hxjS2
        exact ⟨n0 + n1 + n2 + n3, P3, s3, by unfold flatValidateBodyArmBound; omega, hr,
          hpc3, hpre3, hdisj, hreason, hmem3s, hnext3s, hinc3, hconv3, hreason3, hoff3,
          hxj3⟩

theorem flatValidateBody_exec_badEscape_hex
    {mem0 : Mem} {bs : List UInt8} {ps : List Nat}
    {p xp xj reason off pos0 next sl k : Nat} {s : State}
    (hhead : FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s)
    (hhyps : FlatValidateBodyArmHyps mem0 next bs ps p xp xj reason off pos0 k)
    {q : Nat} {b : UInt8} (hq : ps[k]? = some q) (hb : bs[q - pos0]? = some b)
    (hctl : IsControlB b = false) (hc1 : bs[q - pos0 + 1]? = some 0x75)
    (hge6 : q - pos0 + 6 ≤ bs.length) (hhex : hex4 bs (q - pos0 + 2) = none) :
    ∃ (f : Nat) (M' : Mem), f ≤ 256 ∧
      runFuel flatValidateCalls f flatValidateBodyBody s =
        some (.ret (some (.int 32 0)) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k (.int 32 0) M' := by
  have hhead' := hhead
  have hhyps' := hhyps
  obtain ⟨hpc, hmem, hnext, hpre, hadd, hxpv, hpv, hpos0v, hlenv, hnxpv, hxjv,
    hreasonv, hoffv, hlov, hkle⟩ := hhead
  obtain ⟨hbs0, hxp0, hpos, hlist, hwidth, hklt, hpos0lt, hpos0len, hpslt,
    hnextlt, hxjn, hxjxp, hxjr, hxjo, hxjn2, hrep, hrexp, hreo, hren,
    hofp, hofxp, hofn, hnp, hnxp2⟩ := hhyps
  have hq32 : q < 2 ^ 32 := hwidth q (List.mem_of_getElem? hq)
  have hq64 : q < 2 ^ 64 := by omega
  have hpos0q : pos0 ≤ q := hpos q (List.mem_of_getElem? hq)
  have hbs64 : bs.length < 2 ^ 64 := by omega
  have hbsmem : readBytes s.mem p bs.length = some bs := by
    rw [hmem, n8_readBytes_writeBytes_apart (m := mem0) (ws := wordBytes 4 sl)
      (n := bs.length) (addr := p) (start := next)
      (h := by simpa [wordBytes, natToBytes_length] using hnp)]
    exact hbs0
  obtain ⟨t, hrun3, htpc, htmem, htnext, ht2, hta3, htsub, htconv, htinc, htp,
    htxp, htxj, htreason, htoff, htlo, htpos0, htlen, htadd, htnxp⟩ :=
    n8_prefix_to_lor hhead' hhyps' hq hb hctl
  obtain ⟨sa, hstepa, hsapc, hsapre, hsamem, hsanext, hsaenv⟩ :=
    n8_lorLhsFalse_step (bs := bs) (pos0 := pos0) (q := q) t htpc htsub htlen
      hq32 hbs64 hc1
  have hp_a : lookupName sa.env "%p" = some (.ptr p) := by
    rw [hsaenv, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htp
  have hadd13_a : lookupName sa.env "%add13"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0 + 1))) := by
    rw [hsaenv]
    simp only [List.cons_append, List.nil_append]
    rw [lookupName_cons_ne _ _ (by decide)]
    rw [lookupName_cons_self]
  have hbytes_a : readBytes sa.mem p bs.length = some bs := by
    rw [hsamem, htmem]
    exact hbsmem
  obtain ⟨sb, hstepb, hsbpc, hsbpre, hsbmem, hsbnext, hsbenv⟩ :=
    n8_ifEnd17_step (bs := bs) (p := p) (pos0 := pos0) (q := q) sa hsapc hp_a
      hadd13_a hbytes_a hq32 hc1
  have h3_b : lookupName sb.env "%3"
      = some (.int 8 (BitVec.ofNat 8 (0x75 : UInt8).toNat)) := by
    rw [hsbenv]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨sc, _, hrun_c, hpc_c, hpre_c, hmem_c, hnext_c, hscenv, hdsmem,
    h3_c, hsub_c_eq, hlen_c_eq, hconv_c_eq, hinc_c_eq, ha3_c_eq, hp_c_eq,
    hxp_c_eq, hxj_c_eq, hreason_c_eq, hoff_c_eq, hlo_c_eq, hpos0_c_eq,
    hadd_c_eq, hnxp_c_eq⟩ :=
    n8_chain_to_lor47 sb hsbpc h3_b
  have hsub_b : lookupName sb.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htsub
  have hlen_b : lookupName sb.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htlen
  have hconv_c : lookupName sc.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hconv_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htconv
  have hinc_c : lookupName sc.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hinc_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htinc
  have hsub_c : lookupName sc.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hsub_c_eq]; exact hsub_b
  have hlen_c : lookupName sc.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hlen_c_eq]; exact hlen_b
  have ha3_c : lookupName sc.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [ha3_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hta3
  have hxj_c : lookupName sc.env "%xj" = some (.ptr xj) := by
    rw [hxj_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htxj
  have hreason_c : lookupName sc.env "%reason" = some (.ptr reason) := by
    rw [hreason_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htreason
  have hoff_c : lookupName sc.env "%off" = some (.ptr off) := by
    rw [hoff_c_eq, hsbenv, hsaenv]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    rw [n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact htoff
  obtain ⟨s4, hstep4, hs4pre, hs4mem, hs4next, hs4env, hs4disj⟩ :=
    n8_lorLhsFalse47_step (bs := bs) (pos0 := pos0) (q := q) sc hpc_c hsub_c hlen_c
      hq32 hbs64
  have hs4pc : s4.pc = "if.end52" := by
    rcases hs4disj with ⟨hlt, _⟩ | ⟨_, hpce⟩
    · exfalso; omega
    · exact hpce
  have hconv4 : lookupName s4.env "%conv" = some (.int 64 (BitVec.ofNat 64 q)) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hconv_c
  have hreason4 : lookupName s4.env "%reason" = some (.ptr reason) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hreason_c
  have hoff4 : lookupName s4.env "%off" = some (.ptr off) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hoff_c
  have hinc4 : lookupName s4.env "%inc"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hinc_c
  have hsub4 : lookupName s4.env "%sub"
      = some (.int 64 (BitVec.ofNat 64 (q - pos0))) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hsub_c
  have hxj4 : lookupName s4.env "%xj" = some (.ptr xj) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hxj_c
  have ha3_4 : lookupName s4.env "%arrayidx3" = some (.ptr (p + (q - pos0))) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact ha3_c
  have hbytes4 : readBytes s4.mem p bs.length = some bs := by
    rw [hs4mem, hmem_c, hsbmem, hsamem, htmem]
    exact hbsmem
  have hi0 : q - pos0 + 2 < bs.length := by omega
  have hi1 : q - pos0 + 3 < bs.length := by omega
  have hi2 : q - pos0 + 4 < bs.length := by omega
  have hi3 : q - pos0 + 5 < bs.length := by omega
  obtain ⟨d0, hd0⟩ : ∃ d, bs[q - pos0 + 2]? = some d := by
    rw [List.getElem?_eq_getElem hi0]; exact ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, bs[q - pos0 + 3]? = some d := by
    rw [List.getElem?_eq_getElem hi1]; exact ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, bs[q - pos0 + 4]? = some d := by
    rw [List.getElem?_eq_getElem hi2]; exact ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, bs[q - pos0 + 5]? = some d := by
    rw [List.getElem?_eq_getElem hi3]; exact ⟨_, rfl⟩
  have hhex4 : hex4 bs (q - pos0 + 2) = hex4 [d0, d1, d2, d3] 0 := by
    simp [hex4, hd0, hd1, hd2, hd3]
  have hnone4 : hex4 [d0, d1, d2, d3] 0 = none := by
    rw [← hhex4]; exact hhex
  have hr0 : readBytes s4.mem ((p + (q - pos0)) + 2) 1 = some [d0] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd0
  have hr1 : readBytes s4.mem ((p + (q - pos0)) + 3) 1 = some [d1] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd1
  have hr2 : readBytes s4.mem ((p + (q - pos0)) + 4) 1 = some [d2] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd2
  have hr3 : readBytes s4.mem ((p + (q - pos0)) + 5) 1 = some [d3] := by
    simpa only [Nat.add_assoc] using n8_readBytes_byte_of hbytes4 hd3
  -- NOTE: this `obtain` reads the strengthened `n8v_hex4_chain_none_keep` conclusion:
  -- it takes `reason off xj` and, besides `%inc`, also preserves `%conv`,
  -- `%reason`, `%off` and `%xj` in the reached sink state.
  have hlen4 : lookupName s4.env "%len"
      = some (.int 64 (BitVec.ofNat 64 bs.length)) := by
    rw [hs4env, n8_lookupName_append_of_not_mem _ _ _ (by simp)]
    exact hlen_c
  obtain ⟨n4, P4, s5, hn4, hrun4', hpc5, hpre5, hdisj5, hreasonphi5, hmem5,
    hnext5, hinc5, hconv5, hreason5, hoff5, hxj5⟩ :=
    n8v_hex4_chain_none_keep (env := s4.env) (s := s4) (a := p + (q - pos0)) (k := k)
      (q := q) (pos0 := pos0) (lx := bs.length) (xj := xj) (reason := reason) (off := off)
      (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      hs4pc ha3_4 hr0 hr1 hr2 hr3 hinc4 hconv4 hsub4 hlen4 hxj4 hreason4 hoff4 hnone4
  have hrun4 : ∀ j, runFuel flatValidateCalls (n4 + j) flatValidateBodyBody s4
      = runFuel flatValidateCalls j flatValidateBodyBody s5 := by
    intro j
    rw [← n8uStateAt_self s4]
    exact hrun4' j
  have hincR : phiIncoming P4
      [("if.end95.thread232", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end", (Operand.imm (Const.int 32 0x00000009#32))),
       ("lor.lhs.false", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.end8", (Operand.imm (Const.int 32 0x00000006#32))),
       ("lor.lhs.false47", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.3.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.2.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.1.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.else17.i", (Operand.imm (Const.int 32 0x00000006#32))),
       ("if.then61", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true65", (Operand.imm (Const.int 32 0x00000008#32))),
       ("land.lhs.true71", (Operand.imm (Const.int 32 0x00000008#32))),
       ("LeafBlock31", (Operand.imm (Const.int 32 0x00000008#32))),
       ("if.end106", (Operand.imm (Const.int 32 0x00000010#32))),
       ("LeafBlock", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock1", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock3", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock5", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock11", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock13", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock17", (Operand.imm (Const.int 32 0x00000006#32))),
       ("LeafBlock19", (Operand.imm (Const.int 32 0x00000006#32)))]
      = some (.imm (.int 32 (0x00000006#32))) := by
    rcases hdisj5 with rfl | rfl | rfl | rfl <;> decide
  have hincC : phiIncoming P4
      [("if.end95.thread232", (Operand.reg "%inc")),
       ("if.end", (Operand.reg "%inc")),
       ("lor.lhs.false", (Operand.reg "%inc")),
       ("if.end8", (Operand.reg "%inc")),
       ("lor.lhs.false47", (Operand.reg "%inc")),
       ("if.else17.3.i", (Operand.reg "%inc")),
       ("if.else17.2.i", (Operand.reg "%inc")),
       ("if.else17.1.i", (Operand.reg "%inc")),
       ("if.else17.i", (Operand.reg "%inc")),
       ("if.then61", (Operand.reg "%inc")),
       ("land.lhs.true65", (Operand.reg "%inc")),
       ("land.lhs.true71", (Operand.reg "%inc")),
       ("LeafBlock31", (Operand.reg "%inc")),
       ("if.end106", (Operand.reg "%k.3")),
       ("LeafBlock", (Operand.reg "%inc")),
       ("LeafBlock1", (Operand.reg "%inc")),
       ("LeafBlock3", (Operand.reg "%inc")),
       ("LeafBlock5", (Operand.reg "%inc")),
       ("LeafBlock11", (Operand.reg "%inc")),
       ("LeafBlock13", (Operand.reg "%inc")),
       ("LeafBlock17", (Operand.reg "%inc")),
       ("LeafBlock19", (Operand.reg "%inc"))]
      = some (.reg "%inc") := by
    rcases hdisj5 with rfl | rfl | rfl | rfl <;> decide
  have hop : evalOperand (n8uStateAt s5.env s5) (.reg "%inc")
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) :=
    n8u_evalOperand_reg_of s5.env s5 "%inc" (.int 64 (BitVec.ofNat 64 (k + 1))) hinc5
  have hs5self : n8uStateAt s5.env s5 = s5 := n8uStateAt_self s5
  obtain ⟨s6, hstep6', hs6pc, hs6pre, hs6mem, hs6next, hs6env⟩ :=
    n8u_sink_split_step (env := s5.env) (s := s5) (P := P4)
      (rw := (0x00000006#32)) (op := .reg "%inc") (cur := BitVec.ofNat 64 (k + 1))
      (q := q) (reason := reason) (off := off)
      hpc5 hpre5 hincR hincC hop hq64 hconv5 hreason5 hoff5
  have hstep6 : step flatValidateCalls flatValidateBodyBody s5 = .jump s6 := by
    simpa only [hs5self] using hstep6'
  have hxj6 : lookupName s6.env "%xj" = some (.ptr xj) := by
    rw [hs6env]
    simp only [List.cons_append, List.nil_append]
    repeat rw [lookupName_cons_ne _ _ (by decide)]
    exact hxj5
  have hinc6 : lookupName s6.env "%inc.lcssa288.sink.ph"
      = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    rw [hs6env]
    simp only [List.cons_append, List.nil_append, lookupName_cons_self]
  obtain ⟨s7, hstep7', hs7mem⟩ :=
    n8u_cleanup134_step (env := s6.env) (s := s6) (j := k + 1) (xj := xj)
      hs6pc hs6pre hinc6 hxj6 (by omega)
  have hs6self : n8uStateAt s6.env s6 = s6 := n8uStateAt_self s6
  have hstep7 : step flatValidateCalls flatValidateBodyBody s6 =
      .ret (some (.int 32 0)) s7 := by
    simpa only [hs6self] using hstep7'
  let M' : Mem := writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
    (natToBytes q 8)) xj (wordBytes 8 (k + 1))
  have hM' : M' = writeBytes (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off
      (natToBytes q 8)) xj (wordBytes 8 (k + 1)) := rfl
  have hs7memM : s7.mem = M' := by
    rw [hM']
    rw [hs7mem, hs6mem, hmem5, hs4mem, hmem_c, hsbmem, hsamem, htmem]
    simp only [show (0x00000006#32).toNat = 6 from by decide]
  have h1 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody t
      = runFuel flatValidateCalls j flatValidateBodyBody sa := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepa j]
  have h2 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sa
      = runFuel flatValidateCalls j flatValidateBodyBody sb := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstepb j]
  have h4 : ∀ j, runFuel flatValidateCalls (1 + j) flatValidateBodyBody sc
      = runFuel flatValidateCalls j flatValidateBodyBody s4 := by
    intro j
    rw [show 1 + j = j + 1 from by omega, n8_runFuel_jump_succ hstep4 j]
  have hr1 := n8u_prefix_trans hrun3 h1
  have hr2 := n8u_prefix_trans hr1 h2
  have hr3 := n8u_prefix_trans hr2 hrun_c
  have hmain := n8u_prefix_trans hr3 h4
  have hmain4 := n8u_prefix_trans hmain hrun4
  have hrun : runFuel flatValidateCalls (13 + n4) flatValidateBodyBody s =
      some (.ret (some (.int 32 0)) M') := by
    rw [show 13 + n4 = (3 + 1 + 1 + 5 + 1 + n4) + 2 from by omega]
    rw [hmain4 2]
    rw [show 2 = 1 + 1 from by omega, n8_runFuel_jump_succ hstep6]
    simpa only [hs7memM] using hex_runFuel_ret_one hstep7
  have hlen : ¬ bs.length ≤ q - pos0 := by
    have := lt_length_of_getElem?_eq_some hb
    omega
  have hse75 : simpleEscape (0x75 : UInt8) = none := by simp [simpleEscape]
  have hesc : escapeAtCp bs (q - pos0) = none := by
    simp [escapeAtCp, hc1, hse75, hhex]
  have hres : validatePositions bs ((ps.drop k).map (fun q => q - pos0))
      = .refuse (.badEscape (q - pos0)) := by
    rw [drop_map_eq_cons hq]
    simp [validatePositions, hlen, hb, hctl, hesc]
  have hcurs : (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2 = 1 := by
    rw [drop_map_eq_cons hq]
    simp [validateCursor, hlen, hb, hctl, hesc]
  have hn4b : n4 ≤ 64 := by simpa [flatValidateBodyArmBound] using hn4
  refine ⟨13 + n4, M', by omega, hrun, ?_⟩
  refine FlatValidateBodyExit.badEscape M' (q - pos0) hres ?_ ?_ ?_ ?_
  · rw [show (wordBytes 8
        (k + (validateCursor bs ((ps.drop k).map (fun q => q - pos0))).2))
        = wordBytes 8 (k + 1) from by rw [hcurs]]
    rw [hM']
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same
        (writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (wordBytes 8 (k + 1)) (addr := xj)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 4) (addr := reason) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjr)]
    rw [n8_readBytes_writeBytes_apart (m := writeBytes s.mem reason (natToBytes 6 4))
        (ws := natToBytes q 8) (n := 4) (addr := reason) (start := off)
        (h := by
          have h' : RegionsApart off 8 reason 4 := by
            rcases hreo with h | h
            · exact Or.inr h
            · exact Or.inl h
          simpa only [natToBytes_length] using h')]
    simpa only [natToBytes_length] using
      readBytes_writeBytes_same s.mem (natToBytes 6 4) (addr := reason)
  · rw [hM']
    rw [n8_readBytes_writeBytes_apart
        (m := writeBytes (writeBytes s.mem reason (natToBytes 6 4)) off (natToBytes q 8))
        (ws := wordBytes 8 (k + 1)) (n := 8) (addr := off) (start := xj)
        (h := by simpa [wordBytes, natToBytes_length] using hxjo)]
    rw [show q - pos0 + pos0 = q from by omega]
    simpa only [wordBytes, natToBytes_length] using
      readBytes_writeBytes_same (writeBytes s.mem reason (natToBytes 6 4))
        (natToBytes q 8) (addr := off)
  · rw [hM']
    rw [hmem]
    exact UnchangedOutside.write_le (a := xj) (w := 8)
      (UnchangedOutside.write_le (a := off) (w := 8)
        (UnchangedOutside.write_le (a := reason) (w := 4)
          (UnchangedOutside.write_le (a := next) (w := 4)
            (UnchangedOutside.refl' mem0 _)
            ⟨(next, 4), by simp, by omega, by omega⟩
            (bs := wordBytes 4 sl) (by simp [wordBytes, natToBytes_length]))
          ⟨(reason, 4), by simp, by omega, by omega⟩
          (bs := natToBytes 6 4) (by simp [natToBytes_length]))
        ⟨(off, 8), by simp, by omega, by omega⟩
        (bs := natToBytes q 8) (by simp [natToBytes_length]))
      ⟨(xj, 8), by simp, by omega, by omega⟩
      (bs := wordBytes 8 (k + 1)) (by simp [wordBytes, natToBytes_length])

/-- info: 'LeanLLVM.Refinement.JsonTapeValidateBodyIR.flatValidateBody_exec_badEscape_hex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flatValidateBody_exec_badEscape_hex

end LeanLLVM.Refinement.JsonTapeValidateBodyIR
