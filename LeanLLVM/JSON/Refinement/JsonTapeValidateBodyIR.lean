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
* the witness family: `#guard` checks of the model and of the pinned body's own
  run on the seven concrete bodies below, a satisfying instance of the refinement
  statement's hypotheses, `flatValidateBody_stopped_unreachable` for the `endp <=
  q` exit, and the hypotheses' falsifiers.

What is stated and not proved here, as named `Prop` definitions rather than
assumptions: `flatHex4_refines` (the callee's run), `FlatValidateBodyArmsObligation`
(the body's per-arm steps and loop induction), and `flatValidateBody_refines`
itself (the body's run against the model).  Entry seating
(`flatValidateBody_entry`) and the reduction from the loop obligation to the
refinement (`flatValidateBody_refines_of_arms`) are not present, so
`FlatValidateBodyArmsObligation` is stated beside the refinement but is not shown
to imply it.  The emitted `.ll` is not committed:
the kernel checks the recorded arm tables against the pinned chain, and the
tables' tie to the emission is the capture command, the source digest and the
external checker's result above, not a kernel-checked object.
-/
import LeanLLVM.JSON.Refinement.JsonTapeValidateIR
import LeanLLVM.JSON.Refinement.JsonTapeValidate
import LeanLLVM.JSON.Refinement.JsonStage2WalkRun
import LeanLLVM.JSON.Refinement.JsonStage2HelperIR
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

/-- **The remaining obligation, false as stated.**  From the head at cursor `k`,
the body would reach its exit carrying the model's answer for the list from `k`,
within the remaining budget.  The per-arm steps — including the inlined four-digit
hex arm and every per-arm memory store — are what its proof needs.

**This obligation is not true as written**, so no implication from it is a
connection.  `FlatValidateBodyHead` confines memory to a slot write and gives no
`readBytes` premise for the body bytes at `%p` or the position list at `%xp`, while
`%xp` is an arbitrary pointer.  Take `mem0 = []`, `xp` outside memory, `k = 0`,
`ps = [0]`: the `while.body` load of `positionsBytes` is `none`, the step is `ub`,
and the quantified accepting run does not exist.  The reduction must be withheld
until the repaired obligation carries the read, width, apartness and cursor
premises; the open repair is the N8 remainder in `ROADMAP-north-star.md`. -/
def FlatValidateBodyArmsObligation : Prop :=
  ∀ (mem0 : Mem) (bs : List UInt8) (ps : List Nat)
    (p xp xj reason off pos0 next : Nat) (sl k : Nat) (s : State),
    FlatValidateBodyHead mem0 bs ps p xp xj reason off pos0 next sl k s →
    ∃ (v : Value) (M' : Mem),
      runFuel flatValidateCalls (flatValidateBodyLoopBudget (ps.length - k)) flatValidateBodyBody s
        = some (.ret (some v) M') ∧
      FlatValidateBodyExit mem0 next bs ps pos0 reason off xj k v M'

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
-- the pinned blocks.  They are used only by `switchLowering_i32`, whose pin
-- records their combined axiom footprint.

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

end LeanLLVM.Refinement.JsonTapeValidateBodyIR
