#!/usr/bin/env python3
"""analyze.py -- ratios and the crossover for the stage-1-parallel probe.

    python3 probes/bench/stage1-parallel/analyze.py <run-dir>

The run directory holds one `round-<r>-<order>.tsv` per round.  A document's
arm value is the median of that round's repetition rows; a ratio is the median
over rounds of the per-round ratio of two arms' medians, which is the gate's
statistic.  `T` is the producer thread with position batches, `E` the producer
thread with entry-word batches, `D` the staged entry-word control, `S1` stage 1
alone, and `A` the measured producer.
"""
import glob
import math
import os
import re
import statistics
import sys

REQUIRED = ["dense-1m", "nested-1m", "escaped-32k", "api-64k", "config-16k"]
SIZES = {"4k": 4096, "8k": 8192, "16k": 16384, "32k": 32768, "64k": 65536,
         "128k": 131072, "256k": 262144, "512k": 524288, "1m": 1048576}


def parse(path):
    rows = {}
    for line in open(path):
        p = line.split()
        if not p or p[0] != "ROW":
            continue
        d = {}
        for f in p[1:]:
            k, _, v = f.partition("=")
            d[k] = v
        rnd = int(d["round"])
        rows.setdefault((rnd, d["doc"], d["arm"]), []).append(int(d["ns"]))
    return {k: statistics.median(v) for k, v in rows.items()}


def load(path):
    all_rows = {}
    rounds = set()
    for f in glob.glob(os.path.join(path, "round-*.tsv")):
        r = parse(f)
        all_rows.update(r)
        rounds.update(k[0] for k in r)
    return all_rows, sorted(rounds)


def per_round(rows, rounds, doc, arm):
    return [rows[(r, doc, arm)] for r in rounds if (r, doc, arm) in rows]


def med(xs):
    return statistics.median(xs) if xs else float("nan")


def ratio(rows, rounds, doc, num, den):
    rs = []
    for r in rounds:
        a = rows.get((r, doc, den))
        b = rows.get((r, doc, num))
        if a and b:
            rs.append(b / a)
    return med(rs), (min(rs) if rs else float("nan")), (max(rs) if rs else float("nan"))


def size_of(doc):
    m = re.search(r"-(4k|8k|16k|32k|64k|128k|256k|512k|1m)$", doc)
    return SIZES[m.group(1)] if m else None


def interp_cross(points, target):
    """Log-linear size where the ratio crosses `target`, from (size, ratio)."""
    pts = sorted(points)
    for (s0, r0), (s1, r1) in zip(pts, pts[1:]):
        if (r0 - target) * (r1 - target) <= 0 and r0 != r1:
            t = (target - r0) / (r1 - r0)
            return math.exp(math.log(s0) + t * (math.log(s1) - math.log(s0)))
    return None


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: analyze.py <run-dir>")
    path = sys.argv[1]
    rows, rounds = load(path)
    docs = []
    for (_, doc, arm) in rows:
        if doc not in docs:
            docs.append(doc)
    docs.sort(key=lambda d: (size_of(d) or 0, d))

    lines = []
    out = lines.append
    out(f"run {os.path.basename(os.path.normpath(path))}")
    out(f"rounds {rounds[0]}..{rounds[-1]} ({len(rounds)})")
    out("")
    out("arm values are medians of the round medians, us/call; ratios are the "
        "median of the per-round ratios")
    out("")
    out(f"{'document':14s} {'bytes':>8s} {'A':>9s} {'D/A':>7s} {'E/A':>7s} "
        f"{'T/A':>7s} {'T/D':>7s} {'S1/A':>7s}")
    stage = {}
    ratio_t = {}
    for doc in docs:
        if doc not in REQUIRED and size_of(doc) is None:
            continue
        a = med(per_round(rows, rounds, doc, "A"))
        rta = ratio(rows, rounds, doc, "T", "A")[0]
        rea = ratio(rows, rounds, doc, "E", "A")[0]
        rda = ratio(rows, rounds, doc, "D", "A")[0]
        rtd = ratio(rows, rounds, doc, "T", "D")[0]
        rsa = ratio(rows, rounds, doc, "S1", "A")[0]
        stage[doc] = rsa
        ratio_t[doc] = rta
        out(f"{doc:14s} {size_of(doc) or 0:8d} {a/1000.0:9.2f} {rda:7.3f} "
            f"{rea:7.3f} {rta:7.3f} {rtd:7.3f} {rsa:7.3f}")
    out("")
    out("required documents, per-round range of T/A and D/A")
    out(f"{'document':14s} {'T/A med':>8s} {'T/A min':>8s} {'T/A max':>8s} "
        f"{'D/A med':>8s} {'T/D':>7s} {'stage share':>11s}")
    for doc in REQUIRED:
        if doc not in ratio_t:
            continue
        tm, tlo, thi = ratio(rows, rounds, doc, "T", "A")
        dm, _, _ = ratio(rows, rounds, doc, "D", "A")
        rtd = ratio(rows, rounds, doc, "T", "D")[0]
        out(f"{doc:14s} {tm:8.3f} {tlo:8.3f} {thi:8.3f} {dm:8.3f} "
            f"{rtd:7.3f} {stage.get(doc, float('nan')):11.3f}")

    # The ladder's T/D crossing, per shape.
    out("")
    out("the ladder: T/D by document size, and the crossings")
    crossings = []
    for shape in ("dense", "nested", "escaped"):
        pts_td = []
        pts_ta = []
        for tag, size in sorted(SIZES.items(), key=lambda kv: kv[1]):
            doc = f"{shape}-{tag}"
            if (rounds[0], doc, "A") not in rows:
                continue
            pts_td.append((size, ratio(rows, rounds, doc, "T", "D")[0]))
            pts_ta.append((size, ratio(rows, rounds, doc, "T", "A")[0]))
        if not pts_td:
            continue
        out(f"  {shape}: " + " ".join(f"{s//1024}k={r:.3f}" for s, r in pts_td))
        c1 = interp_cross(pts_td, 1.0)
        c85 = interp_cross(pts_ta, 0.85)
        if c1:
            crossings.append((shape, "T=D", c1))
            out(f"  {shape} T/D=1.0 at {c1:.0f} bytes ({c1/1024:.1f} KiB)")
        if c85:
            crossings.append((shape, "T/A=0.85", c85))
            out(f"  {shape} T/A=0.85 at {c85:.0f} bytes ({c85/1024:.1f} KiB)")
        else:
            out(f"  {shape} T/A does not reach 0.85 in the ladder")

    # Policy: D below the T/D crossing, T above it.  Use the geometric mean of
    # the shape crossings as the threshold, and report each shape's own value.
    thr = None
    vals = [c for (_, k, c) in crossings if k == "T=D"]
    if vals:
        thr = math.exp(sum(math.log(v) for v in vals) / len(vals))
        out("")
        out(f"policy threshold (geometric mean of T/D crossings): {thr:.0f} bytes "
            f"({thr/1024:.1f} KiB)")
        out("policy = D at or below the threshold, T above it")
    else:
        out("")
        out("policy: no T/D crossing in the ladder; T never beats D")

    out("")
    out("the predeclared bar")
    verdicts = []
    for doc in ("dense-1m", "nested-1m"):
        v = ratio_t.get(doc)
        if v is None:
            continue
        ok = v <= 0.85
        verdicts.append(ok)
        out(f"  {doc}: T/A {v:.3f} (bar <= 0.85) {'PASS' if ok else 'MISS'}")
    if thr is not None:
        for doc in ("config-16k",):
            size = size_of(doc)
            arm = "D" if size <= thr else "T"
            v = ratio(rows, rounds, doc, arm, "A")[0]
            ok = v <= 1.05
            verdicts.append(ok)
            out(f"  {doc}: policy {arm}/A {v:.3f} (bar <= 1.05) "
                f"{'PASS' if ok else 'MISS'}")
    out("")
    out("policy ratios for every required document")
    for doc in REQUIRED:
        size = size_of(doc)
        if size is None or thr is None:
            continue
        arm = "D" if size <= thr else "T"
        v, lo, hi = ratio(rows, rounds, doc, arm, "A")
        out(f"  {doc:14s} {size:8d} {arm}/A {v:.3f} [{lo:.3f}, {hi:.3f}]")

    text = "\n".join(lines) + "\n"
    print(text)
    with open(os.path.join(path, "analysis.txt"), "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
