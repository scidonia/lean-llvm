# The wrapper was the instrument: the pair exe's producer ran 12-27 us slower

**30 November 2026 · base `01bfb96` · host `walk-fusion-01a21253`, EPYC 9B45.**
Follow-up to `docs/json-wrapper-bracket.md`, which put the endpoint's remaining term at 12.6 us
(api) and 28.8 us (geo). Splitting that term shows it is none of the parts it was attributed to.

## The split (one exe, identical producer source, six rounds, steal 0)

| component | api | geo | escaped | unicode |
|---|---:|---:|---:|---:|
| header read + count decode | +0.19 us | -0.16 | -0.13 | -0.01 |
| `NativeTape` construction | -0.13 | +0.01 | -0.06 | +0.01 |
| full `decodeNativeOut` | +0.02 | -0.07 | -0.11 | -0.03 |
| harness addition | +0.18 | +0.21 | -0.01 | +0.07 |
| allocation (`16 + 8n`) | 361 ns | 376 | 60 | 60 |
| producer into a retained buffer | **-500 ns** | **-726** | -130 | -80 |
| session + fold | +22.2 us | +16.7 | +6.2 | +8.8 |

**The per-call Lean object is not the cost**: every candidate component is within 0.21 us, and
allocating into a retained buffer saves under a microsecond. The session form would buy nothing,
so it was not built and the contract did not change.

## Where the 12.6/28.8 us actually is

The pair exe's endpoint parse-only is 64,138 / 111,945 / 29,630 / 25,178 ns; the split exe's
identical endpoint core is 52,412 / 84,559 / 28,436 / 21,502. The difference is **11.7 / 27.4 /
1.2 / 3.7 us**, and it is the pair exe's producer call being that much slower than the same
producer source in the split exe - archive `b487abef…` in the pair, `d2c2fc7e…` in the split.

So the 1.282 held-out endpoint **may be understated by up to that difference**, and the correct
number is unknown until the two builds are reconciled. No ratio quoted above the split should be
trusted until then; that includes the 1.282 itself.

## The pattern, for the record

Today's wrong terms were each an *artifact of the instrument* rather than a property of the code:
the staging copy that was parity, the wrapper that was the fold, the allocation that was 0.2%,
the batch layout that was a regression, and now a wrapper that is a link/build difference. The
bracketing discipline caught each one. The rule that survives: a term is real only when it is
observable in the same binary that produces the ratio.
