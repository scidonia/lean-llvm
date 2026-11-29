# Recorded incumbent baseline

Base revision `fb9124eb915362a75183d57b22c6e8fdc4149ed2`, recorded
2026-11-29 on the host below. This is the independent incumbent reference for
drift. Candidate runs compare against incumbents measured in the candidate's
own session; this file is not a substitute for pairing.

## Environment

- CPU: Intel(R) Core(TM) Ultra 7 268V, 8 logical CPUs, pinned to CPU 2.
- Interpreter: CPython 3.12.3 (`/usr/bin/python3`), venv at
  `experiments/python-loads/.venv`.
- Incumbents: `orjson==3.13.0`, `msgspec==0.23.0` (untyped
  `msgspec.json.decode`), `yjson==0.3.3`; wheel hashes in
  `../requirements.txt`.
- Corpus manifest sha256:
  `768dd0081f6219ecf95304c0e54164d441c276de3dba21f4529c01be3b6469ae`.
- The full interpreter, extension, CPU-flag, affinity, source and manifest
  digests are in `incumbent-baseline.json`.

Command:

```bash
python -m bench.cli bench --set all --rounds 7 --reps 15 \
  --small-rounds 3 --small-reps 500 --cpu 2 --sessions 2 --session baseline \
  --raw baseline/raw/rows.jsonl --summary-out baseline/summary.json \
  --combined-out baseline/incumbent-baseline.json
```

## Held-out geometric mean (six predeclared documents)

| Arm | Session 1 | Session 2 |
|---|---:|---:|
| `incumbent:yjson` | 0.0900 ms | 0.0889 ms |
| `incumbent:orjson` | 0.0982 ms | 0.0992 ms |
| `incumbent:msgspec` | 0.1139 ms | 0.1124 ms |
| `diagnostic:replay-sink` | 1.8255 ms | 1.8238 ms |

Cross-session max/min spread: yjson 1.0124, orjson 1.0106, msgspec 1.0138,
replay 1.0009. No candidate exists, so the threshold fields are empty.

## Files

- `incumbent-baseline.json` — both sessions in full: environment, arm
  identities and digests, held-out and per-shape medians, small-message rows,
  threshold state and reproducibility spread.
- `summary-baseline-s1.json`, `summary-baseline-s2.json` — the per-session
  summaries.
- `raw/rows-baseline-s1.jsonl`, `raw/rows-baseline-s2.jsonl` — every
  per-repetition timing row, including every arm and document.
- `correctness-incumbents.json` — every incumbent's universal cases and the
  held-out/small corpus checks; zero failures.
- `native.json` — the native traversal arm was unavailable at the base
  revision; the driver contract and optional harness arm are in
  `../bench/native.py`.

The per-shape rows (dense 4 KiB/64 KiB/256 KiB, escaped, numeric, nested,
unicode, mixed) and the ten small-message rows are in both
`incumbent-baseline.json` and the per-session summaries.
