# The optimized walk: the shared relation and the first dispatch cutpoint

**3 December 2026 · base `3b9341d3f7` plus this change · source `13c32418…` ·
the checkpoint it extends: `docs/json-tape-ir-g1-result.md`.**

**Status (4 December 2026, resumed checkpoint): fourteen cutpoints proved and
pinned, none stated with `sorry`; module B is refactored onto the shared
relation and proved; the item is complete.** On source `c1b94822…`
(12,451 lines) `lake build LeanLLVM.JSON.Refinement.JsonTapeWalkIR` completes
with no `declaration uses sorry` warning and no error;
`value_cutpoint_string`, `value_cutpoint_scalar`, `objFirst_cutpoint`,
`arrFirst_cutpoint`, `keyBody_cutpoint`, `stringRefuse_unexpectedEnd`,
`valueRefuse_unexpectedByte`, `afterValue_refuse`,
`afterValue_refuse_reentry`, `afterValue_accept`,
`afterValue_accept_reentry`, `value_cutpoint_object`,
`value_cutpoint_array` and `afterValue_closeObj` carry `#guard_msgs` axiom
pins that the build matches, all but the byte refusal at
`[propext, Classical.choice, Quot.sound]`, the byte refusal at
`[propext, Quot.sound]` — all within the ceiling.
`stringValue_cutpoint` in
`LeanLLVM/JSON/Refinement/JsonTapeWalkStringCut.lean` is stated over `WalkSim`
and `walkCutFunction` and elaborates with no `sorry` and the same axiom set;
the module no longer defines its own relation or blocks. No row remains open:
the object and array dispatch arms and the object close closed on the resumed
source, as did the accept and accept-re-entry terminals. The
prose below is the 3 December checkpoint (`13c32418…`) and its line anchors
refer to that source; the fixture, the relation and the dispatch argument are
unchanged.

## The fixture is parsed, not hand-extracted

`walkCutSrc:112` includes `probes/install/ir/tape-flat-walk.ll` (55,919 bytes),
the scored nopol lane's emission of `kernel/json/tape_flat_walk.c` normalised to
the reader's fragment; the fixture's own header lists the six normalisation
classes, among them the removed call-site surface (`#N` group references,
argument and result attributes) and two intrinsics lowered to modelled
equivalents with the reason beside each. The fixture carries the function's 134
blocks (133 numbered plus the unlabelled entry), and blocks 160, 167 and 198 are
byte-identical to the earlier string-cut fixture's pinned copies. The parsed IR
text carries no `#N` reference; the header prose names `#2` and `#N` only to
record that they were removed.

`walkCutFunction:1568` states the cutpoints over 63 of those blocks —
`walkCutBlocks:1563`, in the emission's order — behind a synthetic `entry` block
that branches to `45`. A `#guard` at `:1581` asserts that
`parseModule walkCutSrc` returns exactly that function: one function,
`leanllvm_json_walk_flat_nopol`, every retained block equal to the block the
list names. The control at `:1591` runs the same comparison over
`walkCutSrcMutated:116`, one `or` replaced by `and` in block 198, and requires
the mutated block 198 not to be the listed one, so the guard is not satisfied by
a parse that returns nothing. Both guards are in the build that passed, so the
parse they assert is established, and since no `#N` reference remains the guard
does not exercise attribute-group parsing. The parsed IR text carries ten
`switch` terminators.

## The shared relation

`WalkSim:51` fixes what a cutpoint may assume of a state and what it must
re-establish: the staged length `%2`; the entry array's base `%3` with its `i32`
cells at the entry index up to and including the past-the-end entry; the escape
cursor's word in the slot `%19` points at; the record buffer's base `%9`, its
count in the register the relation is instantiated with, and its words
(`RecordsAt:45`); the window `%1`; the container stack `%20` and its bytes; and
the walk's own state `⟨k, sp, frame, stk, p, out⟩`.

Two of the fields are in reversed order and are stated that way: record slot
`j` holds `w.out.reverse[j]`, the most recently emitted word first, and the
stack's byte `j` sits at `stkA + (w.sp - 2 - j)`. The count register is a
parameter rather than a fixed name because the dispatch's `phi` run binds
`%234` and the string path's binds `%52`.

## The dispatch cutpoint

`value_cutpoint_string:1645` proves that at block 45 entered from `233`, when
the byte the switch reads at the entry index is `"` and the model's byte at that
index is `"`, one step is a jump to block `160` with predecessor `45`, and the
model's `step` takes `.value` to `.cont .stringValue`, advancing `k` by one,
setting `p` to the opening quote's position, and leaving `sp`, `frame`, `stk`
and `out` unchanged; the relation is re-established at the far end with the
count register `%52`, and the `phi` run's bindings are stated at `%46`, `%48`,
`%49`, `%50` and `%51`. The hypotheses are the relation at block 45, the `233`
edge's six dispatch registers, the entry position's own address-width premise
`epAt ep n k + 1 < 2 ^ 30`, and the two byte facts — the window's byte at that
position and the model's own byte there, both `"`.

The build prints `[propext, Classical.choice, Quot.sound]` for
`#print axioms value_cutpoint_string`; the expected line at `:1876` is enforced
by `#guard_msgs` at `:1877-1878`, so any other footprint fails the build.

The hypothesis set is inhabited, and the instance elaborates in that build.
`witnessBytes:1883` is the document `"a"`; `witnessMem:1888` holds the opening
quote at `0`, the entry positions `0` and `2` with the past-the-end `3` at `8`,
and the escape cursor's zero at `24`; `witnessEnv:1899` and
`witnessState:1907` place block 45 at predecessor `233`. The `example` at
`:1913` builds that instance's `WalkSim` at `:1928` and reads the conclusion
there for the step, the block and predecessor, the model's contract and the five
register bindings. It does not restate the far-side `WalkSim`: the existential's
sixth component is that conjunct, and the example's own statement omits it, so
the instance witnesses the hypotheses and those components, not the whole
conclusion.

## Boundaries

- Fourteen statements are stated on the 3 December checkpoint: the string arm
  above was the only proved one there. On the resumed source all fourteen are
  proved (string, scalar, the two first-element rows, the object key body, both
  refusals, both depth-one refusal re-entries, the accept and accept-re-entry
  terminals, the object and array dispatch arms, and the object close) and none
  remains `sorry`; the list below records
  the 3 December checkpoint's state, where only the string arm was proved. The
  ten open at that checkpoint were the dispatch's object
  (`value_cutpoint_object:1956`), array (`value_cutpoint_array:2027`) and
  scalar (`value_cutpoint_scalar:2094`) arms; the object key body
  (`keyBody_cutpoint:2124`, whose `walkBody … = .ok ()` premise at `:2147` is
  the validator's result rather than an executed call); the object close
  (`afterValue_closeObj:2201`); the terminal accept and refusal at depth zero
  (`afterValue_accept:2271`, `afterValue_refuse:2318`); a string's unexpected
  end (`stringRefuse_unexpectedEnd:2360`); the dispatch past the end
  (`valueRefuse_unexpectedByte:2402`); the object's and array's first-element
  cutpoints (`objFirst_cutpoint:2438`, `arrFirst_cutpoint:2470`); and the two
  depth-one re-entry paths (`afterValue_accept_reentry:2513`,
  `afterValue_refuse_reentry:2559`).
- The item is complete at this checkpoint: every reachable walk cutpoint
  composes through `WalkSim`, including the object and array dispatch, the
  object close, and the accept and refusal terminals. No termination measure is
  claimed here; that is the termination item's scope.
- `stringValue_cutpoint` was refactored after that checkpoint: it now states
  over `WalkSim`/`walkCutFunction` and is proved, and module B no longer defines
  `SimAt`, `RecordsAt`, `recBits`, its own blocks or its own fixture guard.
- The reader vocabulary this module adds — `step_at:1613` and
  `denoteCode_load8:1622` — is stated at a block's definition and carries no
  footprint pin; the four proved cutpoints above are the pinned statements.
