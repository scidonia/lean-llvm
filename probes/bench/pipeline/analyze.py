#!/usr/bin/env python3
"""Summarise the paired producer rows and apply the predeclared bar.

Reads rounds.tsv from the run directory.  Per document and arm, the round
medians are reduced by their median; the producer speed-up is
measured/pipeline (the bar is 1.5x on at least two of the three documents).
The probe rows are printed as a share of the pipelined call, with the
bracket's own inflation left to the prose that quotes them.
"""

import collections
import statistics
import sys
from pathlib import Path

BAR = 1.5
DOCS = ["dense-1m.json", "nested-1m.json", "escaped-32k.json"]


def parse_rows(path):
    rows = collections.defaultdict(list)
    probe = {}
    for line in path.read_text().splitlines():
        f = line.split()
        if not f:
            continue
        if f[0] == "ROW":
            kv = dict(x.split("=", 1) for x in f[1:] if "=" in x)
            rows[(kv["doc"], kv["arm"])].append(int(kv["median_ns"]))
        elif f[0] == "PROBE":
            kv = dict(x.split("=", 1) for x in f[1:] if "=" in x)
            probe[kv["doc"]] = kv
    return rows, probe


def main():
    work = Path(sys.argv[1] if len(sys.argv) > 1 else ".")
    rows, probe = parse_rows(work / "rounds.tsv")

    print("document                     measured_ns   pipeline_ns   speedup")
    print("----------------------------------------------------------------")
    speedups = {}
    for doc in DOCS:
        a = rows.get((doc, "measured"), [])
        b = rows.get((doc, "pipeline"), [])
        if not a or not b:
            print(f"{doc:28s} MISSING")
            continue
        ma, mb = statistics.median(a), statistics.median(b)
        speedups[doc] = ma / mb
        print(f"{doc:28s} {ma:12.0f} {mb:13.0f} {ma / mb:9.3f}x")
        print(f"    round medians measured={a}")
        print(f"    round medians pipeline={b}")

    print()
    hit = [d for d, s in speedups.items() if s >= BAR]
    verdict = "REACHED" if len(hit) >= 2 else "MISSED"
    print(f"BAR producer >= {BAR}x on at least two of three documents: {verdict}"
          f" ({len(hit)}/3: {', '.join(hit) if hit else 'none'})")

    if probe:
        print()
        print("probe shares of the pipelined call (rdtsc-bracketed; inflated):")
        for doc in DOCS:
            p = probe.get(doc)
            if not p:
                continue
            ns = int(p["ns_per_call"])
            stage = int(p["stage"]) / int(p["walks"]) / 2.7  # cycles->ns approx
            walk = int(p["walk"]) / int(p["walks"]) / 2.7
            print(f"  {doc}: ns/call={ns} blocks={p['blocks']}"
                  f" walks={p['walks']} pauses={p['pauses']}"
                  f" rebases={p['rebases']} moved_words={p['moved']}"
                  f" stage~{stage:.0f}ns walk~{walk:.0f}ns")
        print("  (per-call stage and walk are bracket sums divided by walk"
              " calls; shares, not independent timings)")


if __name__ == "__main__":
    main()
