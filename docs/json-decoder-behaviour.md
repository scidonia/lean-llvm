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

| case | stdlib `json` | orjson | msgspec | yjson | simdjson | our wheel |
|---|---|---|---|---|---|---|
| `1e400` (float overflow) | **`inf`** | **refuses** | **refuses** | **refuses** | not measured | **refuses** (`float_overflow`) |
| `9007199254740993` (2^53+1) | not measured | not measured | not measured | not measured | not measured | not measured |
| 30-digit integer | **exact** | **binary64** | **exact** | **binary64** | not measured | **exact** |
| lone-surrogate escape (`"\ud800"`) | **accepted, kept** | **refuses** | **refuses** | **refuses** | not measured | **refuses** |
| `U+FFFF` (noncharacter) | accepted | accepted | accepted | accepted | not measured | **accepted** |
| duplicate keys `{"a":1,"a":2}` | last wins | last wins | last wins | last wins | not measured | last wins |
| float bit patterns vs correct rounding | **correct** (strtod) | not measured | not measured | not measured | not measured (claims correct) | **correct** (`PyOS_string_to_double`) |

The 2^53+1 row is deliberately blank: the probes that produced the other integer cell
used a 30-digit value, and carrying its result down to a smaller magnitude would be an
inference, not an observation. It is in the run that fills the remaining blanks.

## What the measured cells already establish

- **Our contract's numeric promises are not universal among the competition.** Two of the
  four Python decoders demote a 30-digit integer to `binary64`; the contract's exact
  arbitrary-precision integers are real extra work, not a slogan.
- **Overflow refusal is the majority position**, not ours alone - only the stdlib returns
  `inf` - so that guarantee also is table stakes rather than a differentiator.
- **Surrogate refusal is the majority position** among the fast decoders.
- **`U+FFFF` acceptance and last-wins duplicates are universal** here, so our acceptance
  of noncharacters and last-wins ordering are not divergences we introduced.
- **Correct rounding is currently unproven as a differentiator**: we know stdlib and our
  wheel are correct, and simdjson *claims* it; nothing else is measured.

## What is being measured, and will fill the blanks

One run, on one host, with the harness that produced the rounding oracle
(`struct.pack('<d', float(lexeme))` over 22 hard literals and 10,000 seeded 17-digit
cases), extended to the acceptance matrix:

- **rounding**, per decoder, as bit-pattern mismatches against the oracle;
- **acceptance**: leading BOM, trailing data, raw controls, invalid UTF-8,
  lone-surrogate escape, `U+FFFF`, `NaN`/`Infinity` literals, leading zeros, `+1`, `.5`,
  `1.`, `1e`, depth 129, duplicates and their winner, top-level scalar, empty,
  whitespace-only;
- **integers** at 2^53+1, 2^64-1, 2^64, 30 and 1000 digits, with type and value;
- **floats** at `1e400`, `-1e400`, `1.7976931348623159e308` - refuse, `inf` or other.

Rules for the result, recorded here so they cannot be relaxed later: no blank cells
(accept / refuse / other with the exception class or error code), defaults named where an
option changes behaviour, and "not exposed by the API" written as the result.

## Why this page exists

Two claims in other documents depend on cells that were blank until now:

- **"our contract is stricter"** - true on integers and surrogates for two of four
  decoders, not established for simdjson at all;
- **"same-output comparison"** - a comparison is only like-for-like where both arms agree
  on acceptance and on numeric results; the rows above are the size of that caveat, and
  the run will bound it.
