# The endpoint is 1.105, and the 1.282 was a compiler

**30 November 2026 · base `01bfb96` · host `walk-fusion-01a21253`, EPYC 9B45.**
`docs/json-wrapper-split.md` found the pair exe's producer running 11.7/27.4 us slower than the
same producer source in the split exe. The difference is the compiler, and the corrected ratio is
better than anything quoted before.

## The defect

| build | compiler | archive |
|---|---|---|
| pair, before | **leanc (gcc 16.2.0)**, taken from the dev shell's `CC` | `b487abef…` |
| split | clang 21.1.8 | `d2c2fc7e…` |

Same flags, same sources, same nine objects, same order - **all nine objects differ by compiler
only**. Under `nix develop`, `CC=leanc`, so `endpoint-build.sh`'s `cc=${CC:-clang}` silently built
the C kernel with gcc. Rebuilt at clang, the pair's archive is **byte-identical** to the split's
(`d2c2fc7e…`) and the 11.7/27.4 us recover exactly: api 64,138 -> 52,412, geo 111,945 -> 84,054,
log 58,960 -> 51,060, unicode 25,178 -> 21,296, config 14,808 -> 12,544, escaped 29,630 -> 28,417.

The fix pins the build: `cc=${KERNEL_CC:-clang}`, `cxx=${VARIANT_CXX:-clang++}`. **Any script in
this repository that defaults a C compiler from `CC` has the same defect available to it.**

## The reconciled endpoint

| document | A ns | B ns | A/B |
|---|---:|---:|---:|
| api-64k | 71,295 | 71,081 | **1.003** |
| config-16k | 16,835 | 15,988 | **1.053** |
| escaped-32k | 32,874 | 23,600 | **1.393** |
| geo-64k | 100,434 | 104,293 | **0.963** |
| log-64k | 62,838 | 57,073 | **1.101** |
| unicode-32k | 27,290 | 23,384 | **1.167** |
| **held-out** | | | **1.105** |

Shapes: dense-1m 1.213, escaped-1m 0.970, nested-1m **0.645**, numeric-1m **0.275**.

**The bar (<=1.10) is missed by 0.005.** The remaining terms are the two string documents and
`log`; api is at parity and geo is below it.

## What is still not a claim

This ratio uses the **validate-only** build, which is not the default; the materialising build is
1.88. Parity therefore exists today only in a build whose trust boundary is a differential over
237 documents and 470 delegation checks, with refusals replayed by Lean. Turning that into a
claim needs the validator-acceptance proof, or the number is 1.88 and the programme continues.

**Superseded note:** the validate-only build is now the gate endpoint's default,
`flatValidateBody_refines` is proved at the pinned body, and the current certification is the
pinned-IR record in `docs/json-validate-only-obligation.md` (`6c4d68f`): `nativeParserCorrect_IR`
from `nativeRunObservableIR` under the single uninhabited premise `nativeTapeRunBridge`, with
`NativeABI`, `CompiledWalkImplementsModel` and `FlatValidateBodyArtifact` retired from the
certified path. The IR-built six-document gate is green (simdjson held-out geomean 1.0509, worst
`locales-24k` 1.1905); the `649ec5b` numbers and the 237-document measurements above stay that
build's historical record, and yyjson was not re-run on the IR build. Installation and route
remain `leanllvm_json_pipeline` until the lane is installed.

**Correction (30 November, later).** The 1.88 quoted here compares *our materialising path* with
simdjson's **parse+walk arm**, which materialises no Lean value. It is therefore not a
delivery comparison: the like-for-like measurement - the same Lean structure built on both
sides, conversion counted on both - is `LeanDelivery`, and its result supersedes this row for
any claim of the form "delivery is slower".

