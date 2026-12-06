# Ending the day's endpoint: 1.32 held-out, and what the composition now says

**30 November 2026 · `01bfb96` · base for the combination attempt `01bfb96`.**
Two endpoint builds exist in the tree: the flat one-pass producer (landed, materialising) and a
validate-only variant (measured, not adopted).

**Superseded note:** the validate-only variant is now the gate endpoint's default; the current
release decision is `docs/json-validate-only-obligation.md` (`6c4d68f`), where certification is
`nativeParserCorrect_IR` from `nativeRunObservableIR` under the single uninhabited premise
`nativeTapeRunBridge`; `NativeABI`, `CompiledWalkImplementsModel` and
`FlatValidateBodyArtifact` are retired from the certified path. The IR-built six-document gate
is green (simdjson held-out geomean 1.0509, worst `locales-24k` 1.1905); the `649ec5b` pair
(1.0556/0.9793, worst 1.2161/1.1095) and its rows below stay that snapshot's historical
measurements, and yyjson was not re-run on the IR build. Installation and route remain
`leanllvm_json_pipeline` until the lane is installed.

Their held-out ratios against a same-session simdjson:

| build | held-out | shapes |
|---|---:|---:|
| flat, materialising | 1.88 | - |
| **flat, validate-only** | **1.32** | **0.79** |
| flat + batched staging + size-gated threads | 1.70 | - |

## The combination regressed, and why

Batch layout at the endpoint: api 1.578, config 1.636, escaped 2.021, geo 1.332, log 1.633,
unicode 2.148 - geomean 1.703 against the flat build's 1.32. Producer-only the batch entry is
neutral to worse than the flat validate-only producer (api 51.9 vs 50.7 us, nested 2.191 vs
1.805 ms): the flat walk already removed the gap/EV/capacity work that made the compact layout
pay, and the batch form adds a per-event refill compare and moves the emitter to the consumer.
At the endpoint its per-call slot/expbuf allocations interact with the adapter's output
allocation, growing the wrapper from ~14 us to ~43 us on api.

Threads do not pay either once the walk is flat: the 1 MiB shapes with the pinned pair are worse
than the single-thread flat producer on three of four (dense 1.846 vs 1.522, escaped 1.172 vs
1.020, nested 0.894 vs 0.828). The stage-1 crossover was measured against the committed
producer; the flat walk moves the balance.

**Neither is adopted.** A size policy and a staging layout that lose are not product.

## What the composition says now

Shares of the flat validate-only call (shipped fast fold):

| document | stage 1 | walk | adapter | fold |
|---|---:|---:|---:|---:|
| api-64k | 13.7 | 31.8 | **38.1** | 16.5 |
| log-64k | 17.3 | 35.5 | **35.1** | 12.1 |
| unicode-32k | 19.5 | 27.6 | **40.0** | 12.9 |
| config-16k | 14.6 | 32.5 | **36.5** | 16.4 |
| escaped-32k | 19.8 | **44.4** | 26.2 | 9.6 |
| geo-64k | 11.9 | **52.0** | 24.1 | 12.0 |

The adapter - the per-call tape ByteArray, FFI and wrapper - is now the largest single term on
three of six held-out documents. That is the opposite of what the allocation experiment measured
on the old endpoint (0.2% of a call whose fold dominated), so the number is a hypothesis until
it is bracketed in *this* endpoint. The lesson of the day applies: composition proposes, a bracket
decides.

## Trust, unchanged and still open

The validate-only producer is 1.32; the materialising one is 1.88. The gap is the string work the
expander does that the tape never reads. Adopting the faster one moves the producer's trust
boundary from the certified expander to a differential (237 documents, 470 delegation checks,
221+16 end-to-end, refusals replayed by Lean). That is evidence, and the obligation it leaves - the
validator's acceptance equals the expander's - is not yet a proof.

**Correction (30 November, later).** The 1.88 quoted here compares *our materialising path* with
simdjson's **parse+walk arm**, which materialises no Lean value. It is therefore not a
delivery comparison: the like-for-like measurement - the same Lean structure built on both
sides, conversion counted on both - is `LeanDelivery`, and its result supersedes this row for
any claim of the form "delivery is slower".

