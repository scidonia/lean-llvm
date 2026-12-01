#!/usr/bin/env python3
"""Parse-only term decomposition: delivery producer against yyjson.

Every arm is one call that allocates what the product's parse allocates,
parses, and returns a capsule; the free is outside the clock.  The delivery
terms are ablations of the product walk compiled into one extension; the
yyjson terms are the same ablations on the pinned source.  `full` on each
side is the reference, and the product module's `parse_deliver` /
`parse_yyjson` are timed beside it to show the diagnostic objects did not
move the baseline.

Docs: geo-64k, numeric-1m, dense-1m, escaped-1m (the value path with numbers,
records, and escapes).

Protocol: six rounds, arm order rotated per round, documents rotated per
round, rep median within a round, round median as the document figure.
"""
from __future__ import annotations

import argparse
import gc
import os
import hashlib
import json
import math
import platform
import statistics
import sys
import time
from pathlib import Path

DOCS = ("geo-64k.json", "numeric-1m.json", "dense-1m.json", "escaped-1m.json")

OURS = (
    "full",
    "stage1",
    "s1_noutf8",
    "s1_noesc",
    "s1_noentry",
    "s1_masks",
    "noutf8",
    "nostore",
    "nodecode",
    "noconv",
    "skel",
    "noscan",
    "nobody",
    "inlbody",
)
YYS = ("base", "full", "nostore", "nodecode", "noconv", "skel")


def timed_reps(fn, args, reps):
    out = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        v = fn(*args)
        t1 = time.perf_counter_ns()
        out.append(t1 - t0)
        del v
    return out


def median(samples):
    return statistics.median(samples)


def sha256_file(path: Path):
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--module-dir", required=True)
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--reps", type=int, default=11)
    ap.add_argument("--rounds", type=int, default=6)
    args = ap.parse_args(argv)

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    corpus = Path(args.corpus)
    manifest = Path(args.manifest)

    sys.path.insert(0, args.module_dir)
    import pdjson as base
    import pdjson_ablate as abl

    want = {}
    for line in manifest.read_text().splitlines()[1:]:
        if not line.strip():
            continue
        name, nbytes, sha, tags, dig = line.split("\t")
        want[name] = (int(nbytes), sha, int(tags), dig)
    data = {}
    for name in DOCS:
        b = (corpus / name).read_bytes()
        nbytes, sha = want[name][0], want[name][1]
        if len(b) != nbytes or hashlib.sha256(b).hexdigest() != sha:
            raise SystemExit(f"corpus {name} does not match the manifest")
        data[name] = b

    # Acceptance and record-count invariants before any clock runs.
    checks = []
    for name in DOCS:
        d = data[name]
        base.parse_deliver(d)
        base.parse_yyjson(d)
        counts = {}
        for v in OURS:
            caps = abl.parse_ours(d, v)
            counts[v] = abl.tape_count(caps)
            del caps
        for v in YYS:
            caps = abl.parse_yy(d, v)
            del caps
        same = len({counts[v] for v in
                    ("full", "nostore", "nodecode", "noconv", "skel",
                     "noscan", "nobody", "inlbody")}) == 1
        caps_f = abl.parse_ours(d, "full")
        caps_i = abl.parse_ours(d, "inlbody")
        inline_same = (abl.tape_bytes(caps_f) == abl.tape_bytes(caps_i) and
                       abl.arena_bytes(caps_f) == abl.arena_bytes(caps_i))
        del caps_f, caps_i
        checks.append((name, counts["full"], "yes" if same else "NO"))
        if not same:
            raise SystemExit(f"{name}: ablation changed the record count")
        if not inline_same:
            raise SystemExit(f"{name}: inline-body arm changed the tape")

    meta = [
        f"host={platform.node()}",
        f"kernel={platform.release()} {platform.machine()}",
        f"python={sys.version.replace(chr(10), ' ')}",
        f"python_executable={sys.executable}",
        f"base_module={base.__file__}",
        f"base_module_sha256={sha256_file(Path(base.__file__))}",
        f"ablate_module={abl.__file__}",
        f"ablate_module_sha256={sha256_file(Path(abl.__file__))}",
        f"manifest_sha256={sha256_file(manifest)}",
        f"affinity={sorted(os.sched_getaffinity(0))}",
        f"reps={args.reps}",
        f"rounds={args.rounds}",
        f"docs={','.join(DOCS)}",
        "clock=time.perf_counter_ns",
        "gc=disabled-during-timing",
    ]
    for name in DOCS:
        meta.append(f"doc_sha256={want[name][1]} {name}")
        meta.append(f"record_count={dict((n, c[1]) for n, c in
                                       [(x[0], x) for x in checks])[name]} {name}")

    arms = ([("base_deliver", "base")] +
            [("ours:" + v, "ours") for v in OURS] +
            [("setup_ours", "setup_ours")] +
            [("base_yyjson", "base")] +
            [("yy:" + v, "yy") for v in YYS] +
            [("setup_yy", "setup_yy")])

    def call(kind, name):
        if kind == "base":
            return (base.parse_deliver if name == "base_deliver"
                    else base.parse_yyjson), ()
        if kind == "ours":
            return abl.parse_ours, (name.split(":", 1)[1],)
        if kind == "yy":
            return abl.parse_yy, (name.split(":", 1)[1],)
        if kind == "setup_ours":
            return abl.setup_ours, ()
        if kind == "setup_yy":
            return abl.setup_yy, ()
        raise AssertionError(kind)

    gc.disable()
    rounds = []
    rows = []
    t_start = time.time()
    global data_doc
    for r in range(1, args.rounds + 1):
        order = arms[(r - 1) % len(arms):] + arms[:(r - 1) % len(arms)]
        docs = [DOCS[(i + r - 1) % len(DOCS)] for i in range(len(DOCS))]
        r0 = time.time()
        for name in docs:
            data_doc = data[name]
            res = {"round": r, "doc": name, "vals": {}}
            for label, kind in order:
                fn, extra = call(kind, label)
                args_ = (data_doc,) + extra
                med = median(timed_reps(fn, args_, args.reps))
                res["vals"][label] = med
                rows.append(f"{r}\t{name}\t{label}\t{med:.0f}\t{args.reps}")
            rounds.append(res)
        print(f"round {r}: wall {time.time() - r0:.1f}s", flush=True)
    wall = time.time() - t_start

    (out / "rounds.tsv").write_text(
        "# round\tdoc\tarm\tmedian_ns\treps\n" + "\n".join(rows) + "\n"
    )

    def med_of(doc, label):
        return median([r["vals"][label] for r in rounds if r["doc"] == doc])

    terms = {}
    summary_rows = []
    for name in DOCS:
        m = {label: med_of(name, label) for label, _ in arms}
        f_ours = m["ours:full"]
        f_yy = m["yy:full"]
        o_setup = m["setup_ours"]
        y_setup = m["setup_yy"]
        o_stage1 = m["ours:stage1"] - o_setup
        o_walk = m["ours:skel"] - m["ours:stage1"]
        o_stores = f_ours - m["ours:nostore"]
        o_decode = f_ours - m["ours:nodecode"]
        o_conv = f_ours - m["ours:noconv"]
        o_numscan = f_ours - m["ours:noscan"]
        o_body = f_ours - m["ours:nobody"]
        o_inlbody = f_ours - m["ours:inlbody"]
        o_resid = f_ours - (o_setup + o_stage1 + o_walk + o_stores +
                            o_decode + o_conv)
        y_walk = m["yy:skel"] - y_setup
        y_stores = f_yy - m["yy:nostore"]
        y_decode = f_yy - m["yy:nodecode"]
        y_conv = f_yy - m["yy:noconv"]
        y_resid = f_yy - (y_setup + y_walk + y_stores + y_decode + y_conv)
        terms[name] = dict(
            o_full=f_ours, y_full=f_yy,
            base_deliver=m["base_deliver"], base_yyjson=m["base_yyjson"],
            o_setup=o_setup, y_setup=y_setup,
            o_stage1=o_stage1,
            o_walk=o_walk, y_walk=y_walk,
            o_stores=o_stores, y_stores=y_stores,
            o_decode=o_decode, y_decode=y_decode,
            o_conv=o_conv, y_conv=y_conv,
            o_numscan=o_numscan, o_body=o_body, o_inlbody=o_inlbody,
            o_resid=o_resid, y_resid=y_resid,
            s1_noutf8=m["ours:s1_noutf8"] - m["ours:stage1"],
            s1_noesc=m["ours:s1_noesc"] - m["ours:stage1"],
            s1_noentry=m["ours:s1_noentry"] - m["ours:stage1"],
            s1_masks=m["ours:s1_masks"] - m["ours:stage1"],
            noutf8=f_ours - m["ours:noutf8"],
            d_full=f_ours, y_full_yy=m["base_yyjson"],
            calib_deliver=f_ours / m["base_deliver"],
            calib_yy=m["yy:full"] / m["yy:base"],
            product_yy_over_base=m["base_yyjson"] / m["yy:base"],
        )
        for k, v in m.items():
            summary_rows.append(f"{name}\t{k}\t{v:.0f}")

    (out / "summary.tsv").write_text(
        "# doc\tarm\tmedian_ns\n" + "\n".join(summary_rows) + "\n"
    )

    # Terms: our cost, yyjson's comparable cost, and the gap.
    term_rows = []
    for name in DOCS:
        t = terms[name]
        for term, o, y in (
            ("setup/copy", t["o_setup"], t["y_setup"]),
            ("stage1", t["o_stage1"], 0.0),
            ("walk/scan", t["o_walk"], t["y_walk"]),
            ("record/DOM stores", t["o_stores"], t["y_stores"]),
            ("string decode", t["o_decode"], t["y_decode"]),
            ("number conversion", t["o_conv"], t["y_conv"]),
            ("number scan+conv", t["o_numscan"], 0.0),
            ("string body path", t["o_body"], 0.0),
            ("inlined unescaped body", t["o_inlbody"], 0.0),
            ("residual", t["o_resid"], t["y_resid"]),
        ):
            term_rows.append(
                f"{name}\t{term}\t{o:.0f}\t{y:.0f}\t{o - y:.0f}")
        term_rows.append(
            f"{name}\tPARSE TOTAL\t{t['o_full']:.0f}\t{t['y_full']:.0f}"
            f"\t{t['o_full'] - t['y_full']:.0f}")
    (out / "terms.tsv").write_text(
        "# doc\tterm\tours_ns\tyyjson_ns\tgap_ns\n" + "\n".join(term_rows) + "\n"
    )

    # The one-term test: reduce our parse by that term's gap alone.
    one = []
    for name in DOCS:
        t = terms[name]
        gaps = {
            "setup/copy": t["o_setup"] - t["y_setup"],
            "stage1": t["o_stage1"],
            "walk/scan": t["o_walk"] - t["y_walk"],
            "record/DOM stores": t["o_stores"] - t["y_stores"],
            "string decode": t["o_decode"] - t["y_decode"],
            "number conversion": t["o_conv"] - t["y_conv"],
        }
        for term, gap in gaps.items():
            new = t["o_full"] - max(0.0, gap)
            one.append(f"{name}\t{term}\t{gap:.0f}\t{new:.0f}"
                       f"\t{new / t['y_full']:.4f}")
    (out / "one_term.tsv").write_text(
        "# doc\tterm\tgap_ns\tnew_parse_ns\tnew_parse_ratio\n"
        + "\n".join(one) + "\n"
    )

    print("")
    print("calibration: ablate full / product parse, diag yy / module base")
    for name in DOCS:
        t = terms[name]
        print(f"  {name:16s} deliver {t['calib_deliver']:.3f}  "
              f"yyjson {t['calib_yy']:.3f}  "
              f"product/base {t['product_yy_over_base']:.3f}")
    print("")
    print("terms (ns): ours | yyjson | gap")
    for name in DOCS:
        t = terms[name]
        print(f"-- {name}")
        for term, o, y in (
            ("setup", t["o_setup"], t["y_setup"]),
            ("stage1", t["o_stage1"], 0.0),
            ("walk", t["o_walk"], t["y_walk"]),
            ("stores", t["o_stores"], t["y_stores"]),
            ("decode", t["o_decode"], t["y_decode"]),
            ("numconv", t["o_conv"], t["y_conv"]),
            ("residual", t["o_resid"], t["y_resid"]),
        ):
            print(f"  {term:9s} {o:9.0f} {y:9.0f} {o-y:9.0f}")
        print(f"  {'TOTAL':9s} {t['o_full']:9.0f} {t['y_full']:9.0f} "
              f"{t['o_full']-t['y_full']:9.0f}")

    print("")
    print("parse ratio ours/yyjson per doc, geomean:")
    rr = [terms[n]["o_full"] / terms[n]["y_full"] for n in DOCS]
    for n, r in zip(DOCS, rr):
        print(f"  {n:16s} {r:.3f}")
    print(f"  geomean          {geomean(rr):.3f}")

    meta.append(f"parse_ratio_geomean={geomean(rr):.6f}")
    meta.append(f"wall_seconds={wall:.3f}")
    (out / "meta.txt").write_text("\n".join(meta) + "\n")
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
