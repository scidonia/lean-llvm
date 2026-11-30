#!/usr/bin/env python3
"""Generate the adversarial decimal corpus the carried-number comparison uses.

    python3 num_fuzz.py --out DIR

Writes `DIR/lexemes.txt`, one lexeme per line: 200,000 seeded random shapes
plus 572 structured edges, for the programme's 200,572.  The random shapes mix
integers, decimals, exponents, long mantissas and malformed tokens (so
acceptance is compared, not assumed); the structured block covers exponent
edges, subnormals, `-0.0`, exact binary64 midpoints and one-unit near-ties, and
the famous `2.2250738585072011e-308`.

The previous lane's lexeme file was never committed, so this reproduces its
size and shape deterministically; the comparison is against the scalar
converter over this file, the corpus, and a second fresh fuzz.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction
from pathlib import Path


def exact_decimal(value: Fraction) -> str:
    """The exact finite decimal for a dyadic rational, without an exponent."""
    num, den = value.numerator, value.denominator
    assert den & (den - 1) == 0, "not a dyadic rational"
    k = den.bit_length() - 1
    scaled = num * 5**k                      # value = scaled / 10^k
    sign = "-" if scaled < 0 else ""
    digits = str(abs(scaled))
    if k == 0:
        return sign + digits
    if len(digits) <= k:
        digits = "0" * (k + 1 - len(digits)) + digits
    return f"{sign}{digits[:-k]}.{digits[-k:]}"


def midpoint(lo: Fraction, hi: Fraction) -> str:
    return exact_decimal((lo + hi) / 2)


def step_last(s: str, delta: int) -> str:
    """`s` shifted by `delta` in its last written decimal place."""
    neg = s.startswith("-")
    t = s.lstrip("-")
    if "." in t:
        a, b = t.split(".")
        scale = len(b)
    else:
        a, b, scale = t, "", 0
    n = int(a + b) + delta
    digits = str(n).zfill(scale + 1 if scale else 1)
    if scale:
        out = digits[:-scale] + "." + digits[-scale:]
    else:
        out = digits
    return ("-" if neg else "") + out


def structured() -> list[str]:
    import math
    out: list[str] = []
    # -0.0 in every spelling the grammar admits.
    out += ["-0", "-0.0", "-0.000", "-0e0", "-0E+0", "-0.0e-0"]
    # Subnormal and range boundaries, plus the classic strtod slack cases.
    out += [
        "0e999999999", "0.0e-999999999", "1e-324", "2e-324", "3e-324",
        "4e-324", "5e-324", "6e-324", "1e-323", "2.2250738585072014e-308",
        "2.2250738585072011e-308", "2.2250738585072012e-308",
        "1.7976931348623157e308", "1.7976931348623158e308",
        "1.7976931348623159e308", "1e308", "1e309", "-1e309", "1e-400",
        "-1e-400", "1e-325", "1e-324", "1e-323",
        "4.9406564584124654e-324", "2.4703282292062327e-324",
        "2.4703282292062328e-324", "7.4109846876186982e-324",
    ]
    # Exponent edges, leading zeros and long exponent digit runs.
    for e in (-400, -350, -330, -325, -324, -323, -320, -310, -309, -308,
              -307, -300, -200, -100, -23, -22, -1, 0, 1, 22, 23, 100, 200,
              300, 307, 308, 309, 310, 320, 324, 350, 400):
        for mant in ("1", "9", "1.5", "1234567890123456789", "9999999999999999999"):
            out.append(f"{mant}e{e:+d}")
    out += ["1e00005", "1e0000000000000000000005", "1E+00000000022",
            "1e-00000000000000000000022", "1e00000000000000000000000000000001"]
    # Exact binary64 midpoints: a tie rounds to even, and one decimal unit on
    # either side of it must still round to the same double.
    for base in (1.0, 2.0, 3.0, 1.5, 0.5, 1e-300, 1e300, 5e-324, 1e-320):
        lo = Fraction(base)
        hi = Fraction(math.nextafter(base, math.inf))
        mid = (lo + hi) / 2
        s = midpoint(lo, hi)
        out += [s, "-" + s]
        # One unit in the last written place above and below the tie.
        out += [step_last(s, 1), step_last(s, -1),
                step_last("-" + s, 1), step_last("-" + s, -1)]
    # Long mantissas with no exponent: 1..40 significant digits.
    rng = random.Random(11)
    for n in (16, 17, 18, 19, 20, 24, 30, 40):
        d = "".join(rng.choice("0123456789") for _ in range(n))
        d = d.lstrip("0") or "1"
        out.append(d)
        out.append(d[:n // 2] + "." + d[n // 2:])
    # A malformed block: acceptance and the refusal index are part of the
    # contract, and the scalar form answers these.
    out += ["01", "-01", "1.", ".5", "-.5", "1e", "1e+", "1e-", "1e+e",
            "--1", "1..2", "1e1e1", "1e1.2", "+1", "0x10", "1 2", "00",
            "0.", "1e--2", "-", "e5", ".", "1.2.3", "9e99999999999999999999"]
    return out


def random_shapes(rng: random.Random, n: int) -> list[str]:
    out: list[str] = []
    digits = "0123456789"
    for _ in range(n):
        neg = rng.random() < 0.5
        kind = rng.random()
        s = "-" if neg else ""
        if kind < 0.30:                       # integer
            k = rng.choice((1, 2, 3, 4, 6, 9, 15, 16, 17, 18, 19, 20, 22))
            first = rng.choice("123456789")
            s += first + "".join(rng.choice(digits) for _ in range(k - 1))
        elif kind < 0.85:                     # decimal
            a = rng.choice((1, 1, 2, 3, 4, 6, 9, 12))
            b = rng.choice((1, 2, 3, 4, 6, 9, 12, 15, 17, 19))
            s += rng.choice("123456789")
            s += "".join(rng.choice(digits) for _ in range(a - 1))
            s += "." + "".join(rng.choice(digits) for _ in range(b))
        else:                                 # integer with an exponent
            k = rng.choice((1, 2, 3, 5, 8, 12, 18))
            s += rng.choice("123456789")
            s += "".join(rng.choice(digits) for _ in range(k - 1))
            s += rng.choice("eE")
            s += rng.choice(("", "+", "-"))
            s += "".join(rng.choice(digits) for _ in range(rng.choice((1, 2, 3, 4, 6))))
        if kind < 0.85 and rng.random() < 0.25:
            s += rng.choice("eE") + rng.choice(("", "+", "-"))
            s += "".join(rng.choice(digits) for _ in range(rng.choice((1, 2, 3, 4, 5))))
        if rng.random() < 0.08:               # malformed tail or body
            s = rng.choice((
                "0" + s.lstrip("-").lstrip("0") or "0",
                s + ".", s.replace(".", "..", 1), s + "e+",
                s.lstrip("-") + s.lstrip("-"),
                "-" + s, s + " ",
            ))
        out.append(s)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--random", type=int, default=200000)
    ap.add_argument("--structured", type=int, default=572)
    ap.add_argument("--seed", type=int, default=20261130)
    args = ap.parse_args()

    rng = random.Random(args.seed)
    lex = random_shapes(rng, args.random)
    edge = structured()[: args.structured]
    if len(edge) < args.structured:
        # Extend deterministically along the subnormal midpoints.
        import math
        base = 1e-320
        while len(edge) < args.structured:
            hi = math.nextafter(base, math.inf)
            edge.append(midpoint(Fraction(base), Fraction(hi)))
            base = hi
    lex += edge

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    path = out / "lexemes.txt"
    with path.open("w", encoding="ascii", newline="\n") as fh:
        for s in lex:
            if "\n" in s or not s:
                continue
            fh.write(s + "\n")
    total = sum(1 for _ in path.open("rb"))
    print(f"wrote {total} lexemes to {path}")


if __name__ == "__main__":
    main()
