# The release claim, and every premise under it

**28 November 2026 · `main` at `1a036ef` (101 commits since the handoff at `e88ee2d`)**

This page exists so that a reader can see, without reconstructing it from the
tree, exactly what a release claim for the certified JSON parser rests on at
this revision — which parts are theorems, which are assumptions the claim
names, and which are outside the proof entirely. It is the list the review at
`2477864` asked the next review to open with.

The claim under discussion is the deployed fast call, on the admitted input
domain, terminating and returning the same caller-visible result as the
reference decoder.

## Theorem: the run and its value

| statement | anchor | footprint |
|---|---|---|
| the emitted stream's value at the run's post is the reference decoder's canonical value, given the run's own facts | `JsonEventEmission.evb_emission_of_spec` | pinned in `LeanLLVMTest/Refinement.lean` |
| the emission at `[1]`'s accept route, from the walk's four reads | `JsonStage2WalkSpansChain.evb_emission_of_bracket_walk` | `[propext, Classical.choice, Quot.sound]` |
| the walk's interface: the `%ndst` and `%nev` words and the two payloads, each read at its own address and length | `JsonNumFastSpine.JsonWalkReads`, `JsonStage2WalkSpansNil.walk_accept_ndst_zero_of_reads` | `[propext, Quot.sound]` |
| **the result at the modelled pipeline's entry** — verdict, both counts, both extents, both payloads, canonical value and certificate, at the pipeline run's own final memory; the verdict derived from the specification post plus the literal's parse | `JsonEventPipelineResult.evb_pipeline_result` | `[propext, Classical.choice, Quot.sound]` |
| **the caller's result for staged `[1]`** — verdict, both cursors, both payloads, the canonical value and the certificate, with **no** segment, carry equation, numeral record, window or address-width row among its hypotheses — only the route's layout, the staged entry and the document's two facts | `JsonEventCallerResultEntry.evb_caller_result_staged` | `[propext, Classical.choice, Quot.sound]` |

A frame cannot substitute for the interface: `UnchangedOutside` is silent
inside its region list, and the report's list is not the walk's. Both failures
are proved there (`frame_not_identifying`, `reportFrame_not_walkWideAt`), which
is why the interface is four reads rather than an equality of the heap.

| the stage-2 evidence at the literal, and the pipeline result with the universal replaced by it | `JsonEventPipelineStaged.evb_evidence_at_staged`, `evb_pipeline_result_at_staged` | `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]` |

What the pipeline result still takes is named: the walk's five payload groups, and —
until the exit composition builds them — the pipeline's **run and two counts**,
which are the stage-1 loop's and the tail's record rather than the walk's.

## Theorem: the callees

| callee | statement | anchor |
|---|---|---|
| `num_d8_el1` | both exits of the digit shortcut | `JsonStage2NumFastCalleeD8.numD8_run_success`, `numD8_run_refusal` |
| `num_el_el1` | the body's run as a `CallOutcome` equality on all four routes, and its site | `JsonStage2NumFastCalleeElRun.numElBodyCalls_eq`, `JsonStage2NumFastCalleeElSeam.numFast_ifEnd268_denote_body` |
| `stk_mul_u64` | the group loop from its head to the join, measure decreasing | `JsonStage2NumFastCalleeMulRun.loop_run_at` |
| `stk_cmp` | the copy block and what the caller relies on | `JsonStage2NumFastCalleeCmp.numCmp_run_copy_stage2`, `numCmp_copy_span`, `numCmp_copy_count` |
| `__memcpy_chk` | the fortified copy's contract, and its answer derived from the selection | `JsonStage2NumFastCalls.numMemcpyChkAnswer_copy`, `JsonNumFastAssumed.numFastCalleesAnswered_memcpyChk` |

Two facts about this list are worth stating because they are easy to get wrong.
The selection and the body's own environment can **never** be the same function
— one answers four callees and the other one — and that is proved, with the two
answers in view (`numElBodyCalls_ne_stage2NumFastCalls`); what the route needs,
and has, is the kernel's answer at its own arguments. And the exponent's table
bound (`t.e` inside the signed decode's range) is a **kernel check over all
ninety-one rows**, not a comment (`epow_rows_e_bounds`).

## Theorem: the bounds

| bound | statement | anchor |
|---|---|---|
| the window's significand and its fold fit the limb capacity | `window_M_lt_two_pow`, `window_fold_lt` | `JsonStage2NumFastStkArith` |
| the five- and ten-powers fit at the largest exponent the clamps admit | `pow_five_lt`, `pow_ten_lt` | same |
| the accumulation's carry stays inside a limb | `stkMulFold_carry_lt_96` | same |
| the comparator's copy length, and the constant half | `numCmpCopyLen_le_of_value` (`8·n ≤ 776`) | same |
| the producer's two counts, from the nests' own call counts | `ingest_limbs_le`, `pow_five_limbs_le`, `pow_ten_limbs_le`, `fold_limbs_le` (`41`, `42`, `59`, `58` limbs) | `JsonStage2NumFastProducerCount` |

## Assumption: three, each scoped to the consumer that needs it

None of the three appears among the hypotheses of the staged consumer for `[1]`
(`evb_caller_result_staged`, `JsonEventCallerResultEntry`), whose signature is seven
layout rows, the staged entry in two, and the document's two facts. They are
premises of *other* consumers, and the table says which — a page that listed them
without their scope would overstate what the `[1]` claim rests on.

| premise | scope: which theorem needs it | anchor | what would discharge it |
|---|---|---|---|
| `NumFastCalleesAnswered calls epow` | the `num_fast` arm (`if.end268`'s routes), not the walk's staged entry | `JsonNumFastAssumed:176` | nothing in this tree — it is the trust statement |
| `fbStkCounts mem v` | the multi-digit number path, where the comparator copies a bignum; `[1]`'s digit takes the single-digit arm and never reaches it | `JsonStage2NumFastFallback:349`, read at `NumFastProducerCount.stkBnCountTie` | each nest's memory being the model's run: the counts are bounded from the nests' guards (`41`, `42`, `59`, `58`, each under `96`) and the store's own count is proved, so what remains is that the emitted body is `stkMulAddRun` |
| the cursor record's words at `%c.i` | **the generic seam structure** (`HcontSeamStage.hpreS` is a field for exactly this) — *not* the staged consumer, which derives both words from the staging stores (`evbStagedBase`, `evbStagedErr`) | `JsonEventCallerResultSeamWords` | a proof that starts from the staging stores: `walkSeg3Stores` writes both and no block of the walk rewrites them, so the row is available to any consumer that begins at the entry |

The staged error pointer's width was removed rather than discharged by argument:
the bound joined the ABI precondition's address-word group (beside `b`, `ep`, `dst`
and `ev`), was threaded through the staging record and the route's precondition by
the layout refusal, became a field of the walk's stage and geometry, and with it
the seam's error word is produced from the entry memory — eleven files, `+171/−52`,
one constructor needing the workspace table's address word named.

## Outside the proof: two items

**The artifact transfer.** The fixture and the linked object are not the same
function, and `docs/json-route-artifact-correspondence.md` measures the gap: same
source, flags differing in the optimisation level alone, three of eleven helper
bodies identical under the transform, the walk's body different (937 instruction
lines against 622), and **ten helper call sites the fixture keeps that the object
inlines**. A release claim therefore carries, in addition to the theorems above:
the fixture→object correspondence as measured, the compiler/backend trust row,
and the transfer of each differing helper's contract. None of the three is
implied by the shared filename.

**The compiler and ABI step — decided, and scoped.** The certificate is scoped to
the modelled IR and its stated hypotheses. For the existing production object, the
fixture-to-production correspondence is a **separate, open premise**; the
differential tests (`tests/json-*`) are its evidence, not its proof. The pinned
LLVM toolchain is trusted to compile the identified IR, and the Lean/C ABI
assumptions are to be stated explicitly beside the certificate rather than implied
by its fields.

The direction that closes the gap structurally is stated here so it is not lost:
**emit the production IR once, prove that module against the caller contract, and
compile and link that same artifact**, so no fixture-versus-production step exists
to transfer. A validated semantics-preserving bridge from the existing fixture is
an acceptable alternative. Per-helper correspondence is deferred unless it closes
a specific obligation on this path — and the measurements above say it would be
partial by nature (six of eleven bodies differ under the transform).

## The one-line summary

Three of the release's obligations are theorems with callers (the run and its
value, the five callees, the bounds); two are assumptions the tree names; two are
outside the proof — the measured artifact gap, and the compiler/ABI trust
decision. Nothing else is load-bearing, and anything added to this page should
carry its anchor and its footprint.
