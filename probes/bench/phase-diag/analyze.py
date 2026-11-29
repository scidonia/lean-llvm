#!/usr/bin/env python3
"""Reduce the phase probe's per-round TSVs into the report's tables.

    python3 analyze.py <work dir>

Rows are medians across rounds of each round's median over the 21 samples; the
spread column is (max-min)/median over the rounds.  Phase differences are
computed per document from the ablations' treatment totals, each of which was
measured in the same rotation as P.
"""
import csv
import glob
import math
import os
import statistics
import sys

D = sys.argv[1] if len(sys.argv) > 1 else "."


def load(pattern):
    rows = {}
    for path in sorted(glob.glob(os.path.join(D, pattern))):
        lines = [l for l in open(path).read().splitlines()
                 if l and not l.startswith("TSC_GHZ")]
        r = csv.DictReader(lines, delimiter="\t")
        for x in r:
            if x.get("doc") in (None, "doc"):
                continue
            rows.setdefault((x["doc"], x["treatment"]), []).append(x)
    return rows


def med(rows, key, treat, field="total_ns"):
    xs = [float(x[field]) for x in rows[(key, treat)]]
    return statistics.median(xs)


def spread(rows, key, treat, field="total_ns"):
    xs = [float(x[field]) for x in rows[(key, treat)]]
    m = statistics.median(xs)
    return (max(xs) - min(xs)) / m * 100.0 if m else 0.0


def order(rows):
    seen = []
    for (doc, _t) in rows:
        if doc not in seen:
            seen.append(doc)
    return seen


def main():
    nat = load("native-r*.tsv")
    sim = load("simdjson-r*.tsv")
    docs = order(nat)
    heldout = [d for d in docs if d.endswith("-64k.json") or
               d in ("config-16k.json", "escaped-32k.json",
                     "unicode-32k.json")][:6]
    # The gate's held-out set is the corpus's six `heldout/` documents.
    heldout = ["api-64k.json", "config-16k.json", "escaped-32k.json",
               "geo-64k.json", "log-64k.json", "unicode-32k.json"]
    shapes = ["dense-1m.json", "escaped-1m.json", "nested-1m.json",
              "numeric-1m.json"]

    print("== per-document phases, arm A probe (ns, median of 6 rounds) ==")
    hdr = ("doc\tbytes\ttotal\tP_spread%\tbare\tbare_vs_P%\tcopy\ts1\tesclist"
           "\tutf8\tnonchar\trecord\texpand\twalk_core\tstage_alloc"
           "\tstage_free\tout_alloc\theader\tout_free\tresid\tcount"
           "\tescapes\tstrings\tbody_B\texpanded\texp_B")
    print(hdr)
    def row(d):
        P = lambda f: med(nat, d, "P", f)
        total = P("total_ns")
        nonchar = total - med(nat, d, "NC")
        record = med(nat, d, "NC") - med(nat, d, "REC")
        rec_walk = med(nat, d, "REC", "walk")
        expand = float(nat[(d, "P")][0].get("expand_ns", 0.0))
        core = rec_walk - expand
        s1 = P("s1")
        esclist = med(nat, d, "S1", "s1") - med(nat, d, "S1NE", "s1")
        parts = (P("checks") + P("alloc") + P("copy") + s1 + P("utf8") +
                 nonchar + record + rec_walk + P("free") +
                 P("out_alloc") + P("header") + P("out_free"))
        bare = med(nat, d, "BARE")
        p_row = nat[(d, "P")][0]
        return dict(
            doc=d, bytes=p_row["bytes"], total=total,
            spread=spread(nat, d, "P"), bare=bare,
            bare_vs=(bare - total) / total * 100.0,
            copy=P("copy"), s1=s1, esclist=esclist, utf8=P("utf8"),
            nonchar=nonchar, record=record, expand=expand, core=core,
            alloc=P("alloc"), free=P("free"), out_a=P("out_alloc"),
            hdr=P("header"), out_f=P("out_free"), resid=total - parts,
            count=p_row["digest_count"], escapes=p_row.get("escapes", "0"),
            strings=p_row.get("strings", "0"),
            body=p_row.get("body_bytes", "0"),
            expanded=p_row.get("expanded", "0"),
            exp_b=p_row.get("expanded_bytes", "0"))
    per = {d: row(d) for d in docs}
    for d in docs:
        r = per[d]
        print("\t".join(str(x) if not isinstance(x, float) else f"{x:.1f}"
                        for x in [r["doc"], r["bytes"], r["total"], r["spread"],
                                  r["bare"], r["bare_vs"], r["copy"], r["s1"],
                                  r["esclist"], r["utf8"], r["nonchar"],
                                  r["record"], r["expand"], r["core"],
                                  r["alloc"], r["free"], r["out_a"], r["hdr"],
                                  r["out_f"], r["resid"], r["count"],
                                  r["escapes"], r["strings"], r["body"],
                                  r["expanded"], r["exp_b"]]))

    print("\n== shares of P total (%) ==")
    print("doc\ttotal_us\tcopy\ts1\tesclist\tutf8\tnonchar\trecord\texpand"
          "\tcore\talloc+free\tout_alloc+header")
    for d in docs:
        r = per[d]
        t = r["total"]
        sh = lambda v: v / t * 100.0
        print(f"{d:18s}\t{t/1000:9.1f}\t{sh(r['copy']):5.1f}\t{sh(r['s1']):5.1f}"
              f"\t{sh(r['esclist']):5.1f}\t{sh(r['utf8']):5.1f}"
              f"\t{sh(r['nonchar']):6.1f}\t{sh(r['record']):6.1f}"
              f"\t{sh(r['expand']):6.1f}\t{sh(r['core']):6.1f}"
              f"\t{sh(r['alloc']+r['free']+r['out_a']+r['out_f']):6.1f}"
              f"\t{sh(r['hdr']):6.1f}")

    print("\n== reuse delta against P (ns and % of P; negative = retained faster) ==")
    print("doc\tP_ns\tRS\tRO\tRB\tRS%\tRO%\tRB%"
          "\tRB%_round_min\tRB%_round_max\tminflt_P\tminflt_RS")
    for d in docs:
        p = med(nat, d, "P")
        rs, ro, rb = med(nat, d, "RS"), med(nat, d, "RO"), med(nat, d, "RB")
        mf = lambda t: med(nat, d, t, "minflt_per_call")
        pr = [float(x["total_ns"]) for x in nat[(d, "P")]]
        rr = [float(x["total_ns"]) for x in nat[(d, "RB")]]
        rd = [(b - a) / a * 100.0 for a, b in zip(pr, rr)]
        print(f"{d:18s}\t{p:9.1f}\t{rs-p:+9.1f}\t{ro-p:+9.1f}\t{rb-p:+9.1f}"
              f"\t{(rs-p)/p*100:+5.2f}\t{(ro-p)/p*100:+5.2f}"
              f"\t{(rb-p)/p*100:+5.2f}\t{min(rd):+6.2f}\t{max(rd):+6.2f}"
              f"\t{mf('P'):6.2f}\t{mf('RS'):6.2f}")

    print("\n== arm B, copy/parse/walk against A's comparable phases (ns) ==")
    print("doc\ttreat\ttotal\tcopy\tparse\twalk")
    for d in docs:
        for t in ("S", "SF", "PO", "POF"):
            if (d, t) not in sim:
                continue
            print(f"{d:18s}\t{t}\t{med(sim,d,t):9.1f}\t"
                  f"{med(sim,d,t,'copy'):7.1f}\t{med(sim,d,t,'parse'):8.1f}\t"
                  f"{med(sim,d,t,'walk'):8.1f}")

    print("\n== staging vs staging, validate vs validate, walk vs walk ==")
    print("doc\tA_copy\tB_copy\tA_validate\tB_parse\tA_walk\tB_walk"
          "\tcopy_x\tvalidate_x\twalk_x")
    for d in docs:
        if (d, "S") not in sim:
            continue
        a_copy = per[d]["copy"]
        a_val = per[d]["s1"] + per[d]["utf8"]
        a_walk = (per[d]["nonchar"] + per[d]["record"] + per[d]["expand"] +
                  per[d]["core"])
        b_copy = med(sim, d, "S", "copy")
        b_parse = med(sim, d, "S", "parse")
        b_walk = med(sim, d, "S", "walk")
        print(f"{d:18s}\t{a_copy:7.1f}\t{b_copy:7.1f}\t{a_val:10.1f}"
              f"\t{b_parse:8.1f}\t{a_walk:9.1f}\t{b_walk:8.1f}"
              f"\t{a_copy/b_copy:6.2f}\t{a_val/b_parse:9.2f}"
              f"\t{a_walk/b_walk:6.2f}")

    print("\n== held-out aggregates (six documents, equal weight) ==")
    terms = ["copy", "s1", "esclist", "utf8", "nonchar", "record", "expand",
             "core", "alloc", "free", "out_a", "hdr", "out_f", "resid"]
    tot = sum(per[d]["total"] for d in heldout)
    print(f"sum of P totals: {tot/1000:.1f} us")
    for t in terms:
        s = sum(per[d][t] for d in heldout)
        g = math.exp(sum(math.log(max(per[d][t], 1e-9) / per[d]["total"])
                         for d in heldout) / len(heldout)) * 100.0
        print(f"  {t:8s} sum={s/1000:8.2f} us  share={s/tot*100:5.1f}%"
              f"  geomean_share={g:5.1f}%")
    print(f"  nonchar+record+expand+core sum="
          f"{sum(per[d][t] for d in heldout for t in ('nonchar','record','expand','core'))/1000:.2f} us")

    print("\n== escaped-32k ==")
    r = per["escaped-32k.json"]
    for t in terms:
        print(f"  {t:8s} {r[t]/1000:8.3f} us  {r[t]/r['total']*100:5.1f}%")

    print("\n== A parse-only / B parse-only (probe P vs adapter PO) ==")
    print("doc\tA_us\tB_us\tratio")
    rs = []
    for d in docs:
        if (d, "PO") not in sim:
            continue
        a = per[d]["total"] / 1000.0
        b = med(sim, d, "PO") / 1000.0
        rs.append((d, a, b, a / b))
    for d, a, b, q in rs:
        print(f"{d:18s}\t{a:9.3f}\t{b:9.3f}\t{q:6.3f}")


if __name__ == "__main__":
    main()
