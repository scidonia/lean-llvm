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
  transition at `j = ps.length` (with `k + 1` the single-entry case, whose
  concrete `%inc` tie is unproved) — `cleanup131` compares the incremented
  cursor with `%nxp` and jumps to `cleanup134`, which returns 1 with the stored
  cursor — not a `while.body` head state: no `ArmHyps` head is at
  `k = ps.length` (the position load would run past the list); the exit is taken
  by the `cleanup131` state after the increment.  `FlatValidateBodyPrefix` is the
  model-cursor invariant that exit carries: the shifted list's verdict is
  unchanged by the entries consumed, and the cursor advanced by exactly those
  entries; it holds at the origin (`FlatValidateBodyPrefix.refl`) and the exit
  derives the accept relation's residue from it at `j = ps.length`.
* Address computation in this semantics routes through `BitVec.signExtend_eq`,
  which carries `Classical.choice` in a `gep`-executing proof.  A `decide`,
  `simp` or `omega` subterm can also synthesise a classical instance, so each new
  arm pins its observed footprint rather than assuming this carrier: the two
  `cleanup131` transitions, which execute no `gep`, are pinned as observed.

What is stated and not proved here, as named `Prop` definitions rather than
assumptions: `flatHex4_refines` (the callee's run), the remaining
`FlatValidateBodyArmsObligation` (its unproved arm facts and the induction), and
therefore the unconditional instantiated validator theorem.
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


/-- The C body's reason word for a refusal class: `TAPE_REJECT_*` as the pinned
sink stores them. -/
def validateReasonWord : ValidateError → Nat
  | .control _ => 9
  | .badEscape _ => 6
  | .unpairedSurrogate _ => 8
  | .noncharacter _ => 16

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
but **its truth is not proved**: the arm facts beyond the entry and entry-stop
steps are open, and the obligation remains the N8 remainder. -/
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
non-control case is never taken.  The arm cases below are stated as "not a control
byte", never as a byte disequality. -/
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
    (hj : j = ps.length) (hprefix : FlatValidateBodyPrefix bs ps pos0 k0 j)
    (hxjnext : RegionsApart xj 8 next 4) :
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
(`switchLowering_i8`/`switchLowering_i32`) and the conditional reduction — while
the unproved `Prop` definitions (`flatValidateBody_refines`,
`FlatValidateBodyArmsObligation`, `flatHex4_refines`) are not kernel-checked.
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
otherwise. -/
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
    (FlatValidateBodyPrefix.refl _ _ _ 1) (by unfold RegionsApart; decide)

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

end LeanLLVM.Refinement.JsonTapeValidateBodyIR
