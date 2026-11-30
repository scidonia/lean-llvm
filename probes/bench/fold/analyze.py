#!/usr/bin/env python3
"""analyze.py -- fold-only medians, the deltas against the shipped fold, the
C reference, and the bar's verdict.

    python3 probes/bench/fold/analyze.py <results-dir>

A document's statistic is the median over rounds of its per-round median.  The
ratio is that statistic against `F0-shipped` from the same rounds; the C
reference is the floor the Lean variants are compared with.  The bar is stated
where the spike states it: a variant continues if it is at least 2x faster than
the shipped fold on at least two of the three documents.
"""
import glob
import os
import statistics
import sys

ARMS = ["F0-shipped", "F1-word-usize", "F2-kind-byte", "FC-c-reference"]
DOC_ORDER = ["dense-1m", "nested-1m", "escaped-32k"]
BAR = 2.0


def parse_rows(path):
    rows = []
    with open(path) as f:
        for line in f:
            if not line.startswith("ROW "):
                continue
            d = {}
            for tok in line.split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    d[k] = v
            rows.append(d)
    return rows


def med(xs):
    return statistics.median(xs)


def main():
    work = sys.argv[1]
    rows = []
    for p in sorted(glob.glob(os.path.join(work, "round-*.tsv"))):
        rows += parse_rows(p)
    if not rows:
        print("no ROW lines")
        return 1

    docs = [d for d in DOC_ORDER if any(r["doc"] == d for r in rows)]
    docs += sorted({r["doc"] for r in rows} - set(docs))

    per = {}
    per_round = {}
    for r in rows:
        per.setdefault((r["doc"], r["arm"]), []).append(int(r["median_ns"]))
        per_round[(r["doc"], r["arm"], int(r["round"]))] = int(r["median_ns"])

    rounds = sorted({r["round"] for r in rows})
    print(f"rounds={len(rounds)} docs={len(docs)} arms={len(ARMS)}")
    print("per-document, median over rounds of the per-round median (ns)")
    hdr = f"{'document':14s} {'records':>9s} " + " ".join(f"{a.split('-')[0]:>12s}" for a in ARMS)
    print(hdr)

    for d in docs:
        recs = next((r["records"] for r in rows if r["doc"] == d), "?")
        cells = []
        for a in ARMS:
            xs = per.get((d, a), [])
            cells.append(f"{int(med(xs)):12d}" if xs else f"{'-':>12s}")
        print(f"{d:14s} {recs:>9s} " + " ".join(cells))
    print()

    print("fold-only time in us, speedup against F0, and F0-Fx delta in us")
    print(f"{'document':14s} {'F0 us':>9s} " +
          " ".join(f"{a.split('-')[0] + ' us':>9s} {a.split('-')[0] + ' x':>7s}" for a in ARMS[1:]) +
          f" {'F1/FC':>6s} {'F2/FC':>6s}")
    verdict = {}
    for d in docs:
        f0 = med(per[(d, "F0-shipped")])
        cells = [f"{f0 / 1000:9.2f}"]
        for a in ARMS[1:]:
            xs = per.get((d, a), [])
            if not xs:
                cells += [f"{'-':>9s}", f"{'-':>7s}"]
                continue
            m = med(xs)
            cells += [f"{m / 1000:9.2f}", f"{f0 / m:7.2f}"]
            verdict.setdefault(a, []).append((d, f0 / m))
        fc = med(per[(d, "FC-c-reference")]) if per.get((d, "FC-c-reference")) else None
        f1 = med(per.get((d, "F1-word-usize"), [0])) or None
        f2 = med(per.get((d, "F2-kind-byte"), [0])) or None
        cells += [f"{(f1 / fc):6.2f}" if fc and f1 else f"{'-':>6s}",
                  f"{(f2 / fc):6.2f}" if fc and f2 else f"{'-':>6s}"]
        print(f"{d:14s} " + " ".join(cells))
    print()
    print("F1/FC and F2/FC are how many times slower the Lean fold still is than the")
    print("same fold in C on the same tape (1.00 would be parity).")
    print()

    print("per-round spread: paired ratio against F0 on the same round, median (min..max)")
    rnums = sorted({int(r["round"]) for r in rows})
    for d in docs:
        parts = []
        for a in ARMS[1:]:
            pairs = []
            for k in rnums:
                f0 = per_round.get((d, "F0-shipped", k))
                ax = per_round.get((d, a, k))
                if f0 and ax:
                    pairs.append(f0 / ax)
            if pairs:
                parts.append(f"{a.split('-')[0]}={med(pairs):.2f} ({min(pairs):.2f}..{max(pairs):.2f})")
        print(f"  {d:14s} " + "  ".join(parts))
    print()

    print("the bar: >=2x faster than the shipped fold on at least two of three documents")
    for a in ("F1-word-usize", "F2-kind-byte"):
        hits = [(d, r) for d, r in verdict.get(a, []) if r >= BAR]
        passes = len(hits) >= 2
        detail = ", ".join(f"{d} {r:.2f}x" for d, r in verdict.get(a, []))
        print(f"  {a:14s} docs_at_bar={len(hits)}/2 pass={'YES' if passes else 'no'} ({detail})")
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
