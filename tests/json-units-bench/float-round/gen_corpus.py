#!/usr/bin/env python3
"""Fixed-seed decimal corpus for the binary64 conversion comparison.

Two files are written, one lexeme per line:

  named.txt     the hard decimal literals, exactly as listed for the probe
  random.txt    10,000 values, 17 significant digits, exponent in [-323, 307]

The random stream is splitmix64, seeded at 0x5EEDF10A7C0DE, so the corpus is
reproducible on every host and interpreter without depending on a language
runtime's random implementation.  The exponent range keeps every generated
value finite: the mantissa is in [1, 10) and 9.9e307 < the largest binary64,
so the random set measures rounding rather than overflow.  Both signs occur;
the subnormal range is reached at the low end.

  gen_corpus.py --out <dir>

Exit status: 0 on success, 2 on a bad argument or unwritable output.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

MASK = (1 << 64) - 1
SEED = 0x5EEDF10A7C0DE
COUNT = 10_000

NAMED = [
    "0.1",
    "1e23",
    "9007199254740993",
    "2.2250738585072011e-308",
    "2.2250738585072014e-308",
    "5e-324",
    "4.9406564584124654e-324",
    "2.4703282292062327e-324",
    "1.7976931348623157e308",
    "1.7976931348623158e308",
    "1.7976931348623159e308",
    "1e308",
    "1e-308",
    "0.30000000000000004",
    "1.000000000000000111",
    "7.038531e-26",
    "3.141592653589793",
    "2.718281828459045",
    "1.2345678901234567890123",
    "-0.0",
    "1e400",
    "-1e400",
]


class SplitMix64:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK

    def next(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return (z ^ (z >> 31)) & MASK

    def below(self, n: int) -> int:
        return self.next() % n


def random_lexemes(count: int) -> list[str]:
    rng = SplitMix64(SEED)
    out: list[str] = []
    for _ in range(count):
        digit = 1 + rng.below(9)
        rest = "".join(str(rng.below(10)) for _ in range(16))
        exponent = -323 + rng.below(631)  # [-323, 307]
        sign = "-" if rng.below(2) else ""
        out.append(f"{sign}{digit}.{rest}e{exponent}")
    return out


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, help="output directory")
    args = parser.parse_args(argv)

    out = Path(args.out)
    try:
        out.mkdir(parents=True, exist_ok=True)
        named_path = out / "named.txt"
        random_path = out / "random.txt"
        named_path.write_text("\n".join(NAMED) + "\n", encoding="ascii")
        random_path.write_text("\n".join(random_lexemes(COUNT)) + "\n", encoding="ascii")
        meta = {
            "seed": f"0x{SEED:x}",
            "generated_count": COUNT,
            "pattern": "1-9 then 16 digits, e<exp>, exp in [-323, 307], optional '-'",
            "named_count": len(NAMED),
            "files": {
                "named.txt": sha256(named_path),
                "random.txt": sha256(random_path),
            },
        }
        (out / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    except OSError as exc:
        print(f"gen_corpus: {exc}", file=sys.stderr)
        return 2

    print(json.dumps(meta, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
