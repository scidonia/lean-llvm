#!/usr/bin/env python3
"""Compare the delivery module's numbers against CPython's own binary64.

    python3 num_verify.py --module-dir BUILD --lexemes FILE...

Each lexeme file is split into chunks of JSON numbers, every lexeme CPython's
`json` accepts becomes one array element, and `loads_deliver` must return the
same value for each: bit-identical bits for a float (so `-0.0` and a one-ulp
difference are visible) and the same integer otherwise.

Two classes of disagreement are not number mismatches.  A lexeme CPython
refuses is counted and left to the C comparator, which compares acceptance and
the refusal index.  A lexeme CPython reads as an infinity is a binary64
overflow, which the delivery entry refuses by contract rather than returning
inf; the refusal is counted and checked to have been the expected one.
"""
from __future__ import annotations

import argparse
import json
import math
import struct
import sys
from pathlib import Path

CHUNK = 20000


def bits(v: float) -> bytes:
    return struct.pack("<d", v)


def same(a, b) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        return bits(a) == bits(b)
    return a == b


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--module-dir", required=True)
    ap.add_argument("--lexemes", nargs="+", required=True)
    args = ap.parse_args()

    sys.path.insert(0, args.module_dir)
    import pdjson as mod

    checked = refused_json = refused_overflow = mismatch = 0
    examples: list[str] = []

    def note(lex: str, want, got) -> None:
        nonlocal mismatch
        mismatch += 1
        if len(examples) < 8:
            examples.append(f"{lex!r}: python={want!r} deliver={got!r}")

    def check(lex: str, want) -> None:
        """Deliver one lexeme and compare, counting the two refusal classes."""
        nonlocal checked, refused_overflow
        doc = ("[" + lex + "]").encode()
        try:
            got = mod.loads_deliver(doc)[0]
        except mod.DecodeError:
            if isinstance(want, float) and math.isinf(want):
                refused_overflow += 1
            else:
                note(lex, want, "<refused>")
            return
        checked += 1
        if not same(want, got):
            note(lex, want, got)

    for name in args.lexemes:
        lines = [s.strip() for s in Path(name).read_text().splitlines() if s.strip()]
        accepted: list[tuple[str, object]] = []
        for s in lines:
            try:
                accepted.append((s, json.loads(s)))
            except (ValueError, OverflowError):
                refused_json += 1
        for i in range(0, len(accepted), CHUNK):
            chunk = accepted[i:i + CHUNK]
            doc = ("[" + ",".join(s for s, _ in chunk) + "]").encode()
            try:
                got = mod.loads_deliver(doc)
            except mod.DecodeError:
                for lex, want in chunk:
                    check(lex, want)
                continue
            if len(got) != len(chunk):
                print(f"length mismatch: {len(chunk)} != {len(got)}", file=sys.stderr)
                return 1
            for (lex, want), g in zip(chunk, got):
                checked += 1
                if not same(want, g):
                    note(lex, want, g)
    print(f"checked={checked} refused_by_json={refused_json} "
          f"refused_overflow={refused_overflow} mismatch={mismatch}")
    for e in examples:
        print("  " + e)
    return 1 if mismatch else 0


if __name__ == "__main__":
    raise SystemExit(main())
