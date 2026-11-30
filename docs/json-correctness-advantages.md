# Where we are more correct than the comparators, and where we are only stricter

**30 November 2026 · base `f994f8e` · measured through all three actors on `yjson-arm-01a21253`.**
Every row that says "measured" ran on: our certified scalar parser (`parseDocument Limits.default`,
rendered); yyjson 0.13.0 `YYJSON_READ_NOFLAG`; simdjson 5.0.5 (`number_as_string(true)`). A claim
without all three observations does not belong here.

## The three tiers

1. **Fidelity — information is not lost.** The only tier where "more correct" needs no argument.
2. **Strictness — we refuse what they accept.** A product policy; never called correctness.
3. **Certified correspondence — trust, not correctness.** Theorems versus tests.

## Tier 1: measured, and smaller than the code's commitments suggested

The value model declares: *"Numbers keep their exact source lexeme. Object members are ordered and
may repeat a key."*

| input | ours | yyjson | simdjson | standing |
|---|---|---|---|---|
| `[1e400]` | **accept, lexeme kept** | refuse ("infinity as double") | refuse (`NUMBER_ERROR`) | **capability advantage**: valid JSON, and §6 permits their limit |
| `[123456789012345678901234567890]` | accept, **exact** | accept, **rounded** to `1.2345678901234568e29` | accept, `bigint` **exact** | yyjson **loses** the value (§6 permits); simdjson preserves it as text |
| `[18446744073709551616]` | accept, exact | rounded, writes `18446744073709552000.0` | `bigint` exact | as above |
| `[1e2]`, `[1.0]` | accept, text kept (`1e2`, `1.0`) | normalised: writes `100.0`, `1.0` | double 100, 1; no writer | value-preserving; **lexeme fidelity only with ours** |
| `[9007199254740993]` | exact | `uint64` exact | `int64` exact | no difference |
| `{"a":1,"a":2}` | both members, ordered | **both members, ordered** | **both members, ordered** | **no difference — our earlier claim was wrong** |
| 200-deep array | refuses at 128 | library builds 201; arm refuses at 128 | library builds 201; adapter refuses | no difference (§9 permits limits) |

**The corrected net position:**

- **we accept documents the others refuse** — `1e400` (and any number whose magnitude exceeds
  binary64) — because we carry the lexeme rather than a value;
- **we lose nothing that they keep**: simdjson preserves big integers exactly as `bigint`, and we keep
  them exactly as text; the only value-losing actor is **yyjson**, whose binary64 rounding is
  permitted by §6;
- **we alone round-trip number text byte-for-byte** (`1e2` stays `1e2`), and simdjson has no writer,
  so this is a fidelity advantage over yyjson and a non-comparison with simdjson;
- **duplicate keys are not an advantage**: all three retain both members in order. The earlier claim
  that yyjson keeps one per key was wrong and is removed.

## Tier 2: strictness (permitted restriction, not correctness)

| input | ours | yyjson | simdjson | standing |
|---|---|---|---|---|
| `["\uFDD0"]`, raw `U+FDD0` | **refuse** (`Reject.noncharacter` at offset 2) | accept, and re-serialise the escape as a raw noncharacter | accept | §7 admits the raw character; §9 permits a limit on character contents; our refusal matches **RFC 7493 (I-JSON)** and is a policy the comparators avoid |

So on documents 8259's grammar allows, **we reject and they accept** — the direction of strictness
is against us for acceptance, in favour of us for I-JSON consumers. Both statements are true and
neither is "more correct".

## Tier 3: certified correspondence

| property | ours |
|---|---|
| UTF-8 verdict | `utf8_stage_refines`, proved |
| escape validation equals the expander's verdict | `validatePositions_ok_iff`, proved |
| body verdict at the corrected premise | proved at `RawSegmentsClean` |
| structural fold equals its specification | `summaryOfTapeFast_eq`, proved |

Advantages in *trust*: nothing here parses a document the comparators refuse.

## Not advantages, measured rather than assumed

depth (128 everywhere as benchmarked), lone surrogates, BOM, UTF-8 validity, member order,
duplicate keys, and speed (which is a performance claim, recorded in
`docs/json-cross-library-result.md`).

## A build error that was not a defect

The fidelity lane could not run `lake exe leanllvm-json`: the umbrella import failed with
`'LeanLLVM.Value.intToNat.eq_5' already declared`. That is **not reproducible** — a clean build of
the same target at `66e4cdf` completes, **2,654 jobs, exit 0** — and `Value.intToNat` has exactly one
definition (`LeanLLVM/Semantics.lean:255`). The earlier failure is recorded as stale or partial build
state on that machine, corrected here rather than carried as an open defect.

The probe used `Parse`/`Render` directly, so nothing in the measurements depends on the executable
target either way.
