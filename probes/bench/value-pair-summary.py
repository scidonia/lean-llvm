#!/usr/bin/env python3
"""Summarise the delivery rows: bytes -> one Lean Value, ours vs simdjson.

Reads the `ROW ...` lines of a `value-pair.sh` run and prints, per document,
the median over rounds of each timed row, then the delivery ratio, the
parse/stream/builder split, and the geometric mean over the six held-out
documents and over the four one-MiB shapes.

Ours:      parse (native tape) -> delivery (materialise)
simdjson:  iterate (stage 1) -> stream (ondemand walk -> records) -> delivery
           (the same materialiser)

`builder` is delivery minus the arm's last non-materialising row, so both are
the cost of the same Lean materialiser; `conversion` is ours' zero (the native
producer already emitted the records) and simdjson's stream-minus-iterate.
"""
import math
import sys
from collections import defaultdict


def median(xs):
    xs = sorted(xs)
    n = len(xs)
    if n == 0:
        return None
    if n % 2:
        return xs[n // 2]
    return 0.5 * (xs[n // 2 - 1] + xs[n // 2])


def parse_rows(path):
    groups = defaultdict(list)  # (doc, arm, mode) -> [(round, median_ns)]
    sets = {}
    size = {}
    for line in open(path, encoding="utf-8", errors="replace"):
        if not line.startswith("ROW "):
            continue
        fields = {}
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                fields[k] = v
        try:
            key = (fields["doc"], fields["arm"], fields["mode"])
            groups[key].append((int(fields["round"]), int(fields["median_ns"])))
            sets[fields["doc"]] = fields["set"]
            if "bytes" in fields:
                size[fields["doc"]] = int(fields["bytes"])
        except (KeyError, ValueError):
            continue
    return groups, sets, size


def med(groups, doc, arm, mode):
    xs = [t for _, t in groups.get((doc, arm, mode), [])]
    return median(xs)


def per_round(groups, doc, arm, mode):
    return dict(groups.get((doc, arm, mode), []))


def us(ns):
    return "     -" if ns is None else f"{ns / 1000.0:9.3f}"


def ratio(a, b):
    if a is None or b is None or b == 0:
        return None
    return a / b


def geomean(xs):
    xs = [x for x in xs if x is not None and x > 0]
    if not xs:
        return None
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def main(path):
    groups, sets, size = parse_rows(path)
    docs = sorted(sets, key=lambda d: (sets[d] != "heldout", d))
    if not docs:
        print("no rows", file=sys.stderr)
        return 1

    print("document set        bytes   A:parse A:deliver  B:iterate B:stream B:deliver  A:builder B:builder  ratio A/B")
    held = []
    shapes = []
    for doc in docs:
        ap = med(groups, doc, "A-native", "parse")
        ad = med(groups, doc, "A-native", "delivery")
        bi = med(groups, doc, "B-simdjson", "iterate")
        bs = med(groups, doc, "B-simdjson", "stream")
        bd = med(groups, doc, "B-simdjson", "delivery")
        abuild = None if ap is None or ad is None else ad - ap
        bbuild = None if bs is None or bd is None else bd - bs
        r = ratio(ad, bd)
        if r is not None:
            (held if sets[doc] == "heldout" else shapes).append(r)
        print(
            f"{doc:19s} {sets[doc]:7s} {size.get(doc, 0):7d} {us(ap)} {us(ad)}  "
            f"{us(bi)} {us(bs)} {us(bd)}  {us(abuild)} {us(bbuild)}  "
            + ("    -" if r is None else f"{r:6.3f}")
        )

    print()
    for label, rs in (("held-out (6)", held), ("shapes (4)", shapes)):
        g = geomean(rs)
        if g is not None:
            print(f"geomean {label}: {g:.4f}  (ours/simdjson; <1.0 is ours faster)")
    print()

    # Per-round delivery ratio spread.
    print("delivery ratio by round (ours/simdjson), per document")
    rounds = sorted({r for key in groups for r, _ in groups[key]})
    for doc in docs:
        a = per_round(groups, doc, "A-native", "delivery")
        b = per_round(groups, doc, "B-simdjson", "delivery")
        cells = []
        for k in rounds:
            if k in a and k in b and b[k]:
                cells.append(f"r{k}={a[k] / b[k]:.3f}")
        if cells:
            print(f"  {doc:19s} " + "  ".join(cells))
    print()

    # The decomposition, medians over rounds and documents.
    print("decomposition (medians over rounds; us)")
    for doc in docs:
        ap = med(groups, doc, "A-native", "parse")
        ad = med(groups, doc, "A-native", "delivery")
        bi = med(groups, doc, "B-simdjson", "iterate")
        bs = med(groups, doc, "B-simdjson", "stream")
        bd = med(groups, doc, "B-simdjson", "delivery")
        bdom = med(groups, doc, "B-simdjson-dom", "parse")
        parts = []
        if ap is not None and ad is not None:
            parts.append(f"A parse={ap/1000:.3f} build={((ad-ap)/1000):.3f} delivery={ad/1000:.3f}")
        if bi is not None and bs is not None and bd is not None:
            parts.append(
                f"B iterate={bi/1000:.3f} walk+emit={((bs-bi)/1000):.3f} "
                f"build={((bd-bs)/1000):.3f} delivery={bd/1000:.3f}"
            )
        if bdom is not None:
            parts.append(f"B dom-parse={bdom/1000:.3f}")
        print(f"  {doc:19s} " + "; ".join(parts))

    print()
    print("reference stack, round 1 (median; us)")
    for doc in docs:
        rt = med(groups, doc, "R-reference", "ref-tape")
        rv = med(groups, doc, "R-reference", "delivery")
        if rt is None and rv is None:
            continue
        print(f"  {doc:19s} parseBytes={us(rt).strip()} parseBytes+decodeTape={us(rv).strip()}")
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: value-pair-summary.py rows.tsv", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
