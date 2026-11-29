# Decoder behaviour: what we have measured, and what we have not

**29 November 2026 · CPython 3.12.3 · orjson 3.13.0 · msgspec 0.23.0 (untyped) ·
yjson 0.3.3 · simdjson 5.0.5 (unmeasured on policy) · our wheel
`f3ea08a9…`.**

Every cell below is an **observation**, not documentation. A cell marked
**not measured** is not a guess in either direction: it means no probe has been run, and
no claim about that decoder's behaviour may be made from this page until one is.

The probe source for the policy cells is the Python experiment's own probes, recorded on
`exp/python-loads` (`experiments/python-loads/README.md`, Appendix A); the rounding and
simdjson policy cells are the subject of the run described under "What is being measured".

## Measured

One run, one host (CPython 3.12.16, glibc 2.42, simdjson `icelake`), 36 cases x 6
decoders with no blank cells, plus a 10,000-case bit-exact rounding comparison.
Transcript: `tests/json-units-bench/float-round/transcript.txt`; all 216 cells in
`matrix-records.jsonl`. A local cross-check on a different host reproduced 216/216 rows
and identical rounding counts.

### Rounding to binary64

| decoder | random mismatches | hard literals | overflow |
|---|---:|---|---|
| stdlib, orjson, msgspec, yjson, our wheel, simdjson DOM | **0 / 10,000 each** | 18 match, 3 refused (the overflow literals), 1 integer | stdlib returns `+inf`; orjson/msgspec/yjson/wheel refuse; simdjson errors on the document |

Detection power: the same corpus checked against a naive significand-times-power-of-ten
conversion differs on **3,973/10,000**, and against Horner accumulation on
**4,705/10,000**. So the zeros are a result, not a blind test.

**Correct rounding is universal.** It is table stakes, not a differentiator, and the
wheel's float cost is the generic conversion path rather than the requirement.

### Acceptance and semantics

| case | stdlib | orjson | msgspec | yjson | simdjson | wheel |
|---|---|---|---|---|---|---|
| leading BOM | **accept** | refuse | refuse | refuse | **accept** | refuse |
| `NaN`/`Infinity`/`-Infinity` | **accept** | refuse | refuse | refuse | refuse | refuse |
| lone-surrogate escape | **accept** | refuse | refuse | refuse | refuse | refuse |
| `U+FFFF` escaped | accept | accept | accept | accept | accept | accept |
| raw control byte, invalid UTF-8, trailing junk, leading zero, `+1`, `.5`, `1.`, `1e` | refuse | refuse | refuse | refuse | refuse | refuse |
| depth 128 / 129 | accept / accept | accept / accept | accept / accept | accept / accept | accept / accept | accept / **refuse** |
| depth 1023 / 1024 / 1025 | accept / accept / accept | accept / accept / refuse | accept / accept / accept | accept / accept / refuse | accept / **`DEPTH_ERROR`** / refuse | refuse / refuse / refuse |
| `2^53+1` | exact | exact | exact | exact | exact `int64` | exact |
| `2^64-1` | exact | exact | exact | exact | exact `uint64` | exact |
| `2^64` and a 30-digit integer | exact | **binary64** | exact | **binary64** | **`BIGINT_ERROR`** | exact |
| 1000-digit integer | exact | **refuse** | exact | **refuse** | `BIGINT_ERROR` | **exact** |
| duplicate keys | all accept | last wins | last wins | last wins | **first wins** | last wins |
| key order | preserved | preserved | preserved | preserved | preserved | preserved |

## What the measured cells establish

- **The contract's numeric promises are not universal.** orjson and yjson demote a
  30-digit integer to `binary64`; the stdlib, msgspec and the wheel keep it exact. At
  1000 digits orjson and yjson refuse, simdjson errors, and three arms stay exact - our
  exactness is real extra work, and the one place we are strictly stronger than all four
  Python decoders.
- **Overflow and surrogate refusal are the majority position**, with the stdlib the
  outlier; they are table stakes.
- **`U+FFFF` and last-wins duplicates are universal** among the Python decoders - except
  that **simdjson is first-wins**, so a same-output comparison with it needs a partition
  or a stated difference.
- **simdjson accepts a BOM** where every Python decoder except the stdlib refuses it, and
  its `DEPTH_ERROR` at 1024 sits one below its own documented default. Both are
  differences a like-for-like claim has to name.

## Limits of these rows

- The matrix is 36 cases on one host; it bounds the divergences, it does not enumerate
  every grammar edge.
- simdjson's rows are its DOM API with default options; `get_double` on an integer tape
  entry returned the oracle bits, and its error codes are the document-level ones.
- A row is an observation of one pinned version; a new release is a new measurement.
