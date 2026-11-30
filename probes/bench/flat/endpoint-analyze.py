#!/usr/bin/env python3
"""Summarise the paired tape endpoint.

Reads the rows `endpoint-run.sh` wrote: every round's `ROW` line per arm, mode
and document.  Reports the median of the six per-round medians for the shipped
fold (A-native-tape) and the fast fold (A-fastfold), the fold's own cost (parse
plus fold minus parse-only), and arm B for context.
"""
import argparse
import os
import statistics
import sys

SHIPPED = "A-native-tape"
FAST = "A-fastfold"
SIMS = "B-simdjson"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("work")
    args = ap.parse_args()
    path = os.path.join(args.work, "rows.tsv")
    if not os.path.exists(path):
        sys.exit(f"no {path}")

    rows = {}
    agrees = 0
    bad = 0
    rounds = []
    with open(path) as f:
        for line in f:
            if line.startswith("ROUND "):
                rounds.append(line.strip())
                continue
            if not line.startswith("ROW "):
                continue
            kv = {}
            for part in line.split()[1:]:
                if "=" in part:
                    k, v = part.split("=", 1)
                    kv[k] = v
            if "median_ns" not in kv:
                continue
            key = (kv["set"], kv["doc"], kv["arm"], kv["mode"])
            rows.setdefault(key, []).append(int(kv["median_ns"]))
            if kv.get("agree") == "true":
                agrees += 1
            elif "agree" in kv:
                bad += 1

    def med(set_, doc, arm, mode):
        xs = rows.get((set_, doc, arm, mode), [])
        return statistics.median(xs) if xs else float("nan")

    docs = []
    for (set_, doc, arm, mode) in rows:
        if (set_, doc) not in docs:
            docs.append((set_, doc))
    docs.sort(key=lambda x: (x[0] != "heldout", x[1]))

    print(f"rounds={len(rounds)} rows_agree={agrees} rows_disagree={bad}")
    print("\n== parse plus fold, median over rounds (ns) ==")
    print(f"{'set':<8}{'document':<26}{'shipped':>12}{'fast':>12}"
          f"{'fast/shipped':>14}{'parse-only':>12}{'fold shipped':>14}"
          f"{'fold fast':>12}")
    for set_, doc in docs:
        s = med(set_, doc, SHIPPED, "parse-plus-fold")
        f = med(set_, doc, FAST, "parse-plus-fold")
        p = med(set_, doc, SHIPPED, "parse-only")
        fp = med(set_, doc, FAST, "parse-only")
        pmed = statistics.median([p, fp])
        print(f"{set_:<8}{doc:<26}{s:>12,.0f}{f:>12,.0f}{f/s:>14.3f}"
              f"{pmed:>12,.0f}{s-pmed:>14,.0f}{f-pmed:>12,.0f}")

    print("\n== arm B context: shipped endpoint over simdjson ==")
    print(f"{'set':<8}{'document':<26}{'A/B':>8}{'fast/B':>8}")
    for set_, doc in docs:
        s = med(set_, doc, SHIPPED, "parse-plus-fold")
        f = med(set_, doc, FAST, "parse-plus-fold")
        b = med(set_, doc, SIMS, "parse-plus-fold")
        print(f"{set_:<8}{doc:<26}{s/b:>8.3f}{f/b:>8.3f}")

    print("\n== round boundaries ==")
    for r in rounds:
        print(r)


if __name__ == "__main__":
    main()
