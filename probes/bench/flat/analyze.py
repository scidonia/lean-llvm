#!/usr/bin/env python3
"""Summarise the flat producer's paired rounds.

Reads the `rounds.tsv` a run wrote (the harness's DIGEST/AGREE/ROW lines) and
prints, per document: each arm's median call, its ratio to the committed
producer, the change that separates it from the previous arm, and the flat
producer's phase split under the same ablation definitions the committed
attribution used.  The predeclared bar is checked and printed.
"""
import argparse
import os
import statistics
import sys

ARMS = ["A", "H", "R", "E", "F", "NE", "NS", "S1", "V", "O"]
LARGE = ["dense-1m.json", "nested-1m.json", "escaped-32k.json"]

# The committed attribution's shares of the same five calls
# (`docs/json-arm-a-phase-attribution-after-fix.md`, EPYC 9B45).  Stage 1 here
# is the `s1` column; `record` and `expander` are its `record` and `expand`
# columns; `core` is its walk core.  The remaining columns are copy,
# alloc/free, out/header, policy and utf8.
OLD = {
    "api-64k.json":     {"stage1": 24.4, "record": 19.6, "expander": 13.7, "core": 32.5},
    "config-16k.json":  {"stage1": 26.2, "record": 20.0, "expander": 15.0, "core": 30.4},
    "escaped-32k.json": {"stage1": 21.3, "record": 15.2, "expander": 40.9, "core": 18.6},
    "dense-1m.json":    {"stage1": 21.9, "record": 21.1, "expander": 11.2, "core": 35.2},
    "nested-1m.json":   {"stage1": 17.8, "record": 31.9, "expander": 9.6,  "core": 39.8},
}


def read_rows(path):
    rows = {}
    digests = {}
    agrees = []
    meta = {}
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line.startswith("ROW "):
                kv = dict(p.split("=", 1) for p in line.split()[1:])
                key = (kv["doc"], kv["arm"])
                rows.setdefault(key, []).append(int(kv["median_ns"]))
            elif line.startswith("DIGEST "):
                kv = dict(p.split("=", 1) for p in line.split()[1:])
                digests[(kv["doc"], kv["arm"])] = kv
            elif line.startswith("AGREE "):
                agrees.append(line)
            elif line.startswith("META "):
                kv = dict(p.split("=", 1) for p in line.split()[1:])
                meta.update(kv)
    return rows, digests, agrees, meta


def med(xs):
    return statistics.median(xs) if xs else float("nan")


def fmt(x):
    return f"{x:,.0f}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("work")
    args = ap.parse_args()
    path = os.path.join(args.work, "rounds.tsv")
    if not os.path.exists(path):
        sys.exit(f"no {path}")
    rows, digests, agrees, meta = read_rows(path)
    docs = []
    for (doc, _arm) in rows:
        if doc not in docs:
            docs.append(doc)

    nan = float("nan")
    per = {d: {a: med(rows.get((d, a), [])) for a in ARMS} for d in docs}

    print(f"reps={meta.get('reps','?')} rounds={meta.get('rounds','?')} "
          f"arms={meta.get('arms','?')}")
    print("\n== call medians over rounds (ns) and ratio to the committed producer ==")
    hdr = f"{'document':<18}" + "".join(f"{a:>12}" for a in ARMS)
    print(hdr)
    for d in docs:
        print(f"{d:<18}" + "".join(
            f"{per[d][a] / per[d]['A']:>12.3f}" if a != 'A'
            else f"{per[d][a] / per[d]['A']:>12.3f}" for a in ARMS))
    print("\n== absolute ns ==")
    print(hdr)
    for d in docs:
        print(f"{d:<18}" + "".join(f"{fmt(per[d][a]):>12}" for a in ARMS))

    print("\n== change attribution: time removed from the committed call ==")
    deltas = [
        ("hoist stream/token/capacity tests", "A", "H"),
        ("separator records in the grammar (gap removed)", "H", "R"),
        ("escape-free body bypasses the expander", "R", "E"),
        ("policy sink chosen once per call", "E", "F"),
        ("escaped path outlined (F-O)", "F", "O"),
        ("body validated without materialising (O-V)", "O", "V"),
        ("outlined + validate-only (F-V)", "F", "V"),
        ("total validate-only vs committed", "A", "V"),
        ("total flat vs committed", "A", "F"),
    ]
    for label, lo, hi in deltas:
        print(f"\n{label}  ({lo}-{hi})")
        print(f"{'document':<18}{'ns':>12}{'% of A':>10}{'ratio':>9}")
        for d in docs:
            dv = per[d][lo] - per[d][hi]
            print(f"{d:<18}{fmt(dv):>12}{100.0*dv/per[d]['A']:>9.1f}%"
                  f"{per[d][hi]/per[d][lo]:>9.3f}")

    print("\n== flat producer phase split (ablation deltas of the same call) ==")
    print(f"{'document':<18}{'stage1':>10}{'core':>10}{'record':>10}"
          f"{'expander':>10}{'policy':>9}{'total ns':>12}")
    for d in docs:
        s1 = per[d]["S1"]
        rec = per[d]["F"] - per[d]["NS"]
        exp = per[d]["F"] - per[d]["NE"]
        pol = per[d]["E"] - per[d]["F"]
        core = per[d]["F"] - s1 - rec - exp - pol
        print(f"{d:<18}{100*s1/per[d]['F']:>9.1f}%{100*core/per[d]['F']:>9.1f}%"
              f"{100*rec/per[d]['F']:>9.1f}%{100*exp/per[d]['F']:>9.1f}%"
              f"{100*pol/per[d]['F']:>8.1f}%{fmt(per[d]['F']):>12}")

    print("\n== the four old phases, for the same documents (committed attribution) ==")
    print(f"{'document':<18}{'stage1':>9}{'core':>9}{'record':>9}{'expander':>10}")
    for d in docs:
        o = OLD.get(d)
        if not o:
            continue
        print(f"{d:<18}{o['stage1']:>8.1f}%{o['core']:>8.1f}%"
              f"{o['record']:>8.1f}%{o['expander']:>9.1f}%")

    print("\n== the predeclared bar ==")
    print("flat producer <= 0.78 of the committed call on at least two of")
    print("dense-1m, nested-1m, escaped-32k")
    met = 0
    for d in LARGE:
        if d in per:
            r = per[d]["F"] / per[d]["A"]
            ok = r <= 0.78
            met += 1 if ok else 0
            print(f"  {d:<18} {r:.3f}  {'met' if ok else 'miss'}")
    print(f"  verdict: {'MET' if met >= 2 else 'MISSED'} ({met}/3)")

    print("\n== the escaped-32k attack bar (arm V) ==")
    print("V <= 0.70 on escaped-32k, <= 0.70 on dense-1m, <= 0.56 on nested-1m")
    vchecks = [("dense-1m.json", 0.70), ("nested-1m.json", 0.56),
               ("escaped-32k.json", 0.70)]
    allok = True
    for d, lim in vchecks:
        if d in per:
            r = per[d]["V"] / per[d]["A"]
            ok = r <= lim
            allok = allok and ok
            print(f"  {d:<18} {r:.3f}  {'met' if ok else 'miss'}"
                  f"  (limit {lim:.2f})")
    print(f"  verdict: {'MET' if allok else 'MISSED'}")

    print("\n== digests and agreement ==")
    bad = [a for a in agrees if a.endswith(" no")]
    print(f"AGREE rows: {len(agrees)}; disagreeing: {len(bad)}")
    for (doc, arm), kv in sorted(digests.items()):
        if arm == "A":
            print(f"  {doc:<18} status={kv['status']} count={kv['count']} "
                  f"digest={kv['digest']}")


if __name__ == "__main__":
    main()
