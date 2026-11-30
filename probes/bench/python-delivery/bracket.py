#!/usr/bin/env python3
"""Construction bracket for the Python delivery builder.

Prices the delivery builder's per-object work before and after the pre-sized
container change, in one diagnostic module and one process:

    legacy   PyList_New(0) + PyList_Append, PyDict_New + PyDict_SetItem,
             PyUnicode_FromStringAndSize for every string
    fast     member vectors, PyList_New(n) + PyList_SET_ITEM,
             _PyDict_NewPresized(n) + PyDict_SetItem, ASCII fast path
    yyjson   the same legacy shape over yyjson's DOM (the incumbent)

Every arm must deliver the same object graph: the counts of lists, dict
members, strings, string bytes, ints, floats and bools are compared across
arms before any figure is reported, and the type-strict digest must agree.

The diagnostic module also exposes the isolated cost of each CPython call the
builders make, at the call shapes the harness uses.  Those costs are what
"CPython's floor" means here: the same C API in both arms, called once per
object.
"""
from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import statistics
import sys
import time
from pathlib import Path

DOCS = (
    "api-64k.json",
    "config-16k.json",
    "escaped-32k.json",
    "geo-64k.json",
    "log-64k.json",
    "unicode-32k.json",
    "dense-1m.json",
    "escaped-1m.json",
    "nested-1m.json",
    "numeric-1m.json",
)

COUNT_NAMES = ("lists", "list_items", "dicts", "dict_members", "strings",
               "str_bytes", "ints", "floats", "bools")


def digest(value):
    out = []

    def feed(v):
        if v is None:
            out.append(b"n")
        elif v is True:
            out.append(b"t")
        elif v is False:
            out.append(b"f")
        elif isinstance(v, int):
            out.append(b"i" + str(v).encode() + b";")
        elif isinstance(v, float):
            out.append(b"d" + __import__("struct").pack(">d", v))
        elif isinstance(v, str):
            body = v.encode()
            out.append(b"s" + len(body).to_bytes(8, "big") + body)
        elif isinstance(v, list):
            out.append(b"[" + len(v).to_bytes(8, "big"))
            for x in v:
                feed(x)
            out.append(b"]")
        elif isinstance(v, dict):
            out.append(b"{" + len(v).to_bytes(8, "big"))
            for k, x in v.items():
                feed(k)
                feed(x)
            out.append(b"}")
        else:
            raise TypeError(type(v).__name__)

    feed(value)
    return hashlib.sha256(b"".join(out)).hexdigest()


def timed(fn, args, reps):
    xs = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        v = fn(*args)
        t1 = time.perf_counter_ns()
        xs.append(t1 - t0)
        del v
    return statistics.median(xs)


def counts(mod, arm):
    return dict(zip(COUNT_NAMES, mod.arm_counts(arm)))


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--module-dir", required=True)
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--reps", type=int, default=11)
    ap.add_argument("--rounds", type=int, default=3)
    args = ap.parse_args(argv)

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    corpus = Path(args.corpus)

    want = {}
    for line in Path(args.manifest).read_text().splitlines()[1:]:
        if line.strip():
            name, nbytes, sha, tags, dig = line.split("\t")
            want[name] = (int(nbytes), sha)

    data = {}
    for name in DOCS:
        b = (corpus / name).read_bytes()
        nbytes, sha = want[name]
        if len(b) != nbytes or hashlib.sha256(b).hexdigest() != sha:
            raise SystemExit(f"corpus {name} does not match the manifest")
        data[name] = b

    sys.path.insert(0, args.module_dir)
    import pdjson as mod

    # The driver's protocol: no cyclic GC during timing.  These builders
    # allocate a container per object, so a collection pass mid-build would
    # price the collector, not the builder.
    gc.collect()
    gc.disable()

    # The isolated calls, at the shapes both arms use and at the shapes the
    # diagnostic builder offers.  One process, one clock.
    micro = mod.micro()

    # Object-graph identity across the three builders, before any timing.
    identity_rows = []
    for name in DOCS:
        d = data[name]
        mod.counts_reset()
        v_leg = mod.build_deliver_legacy(d, mod.parse_deliver(d))
        c_leg = counts(mod, "legacy")
        mod.counts_reset()
        v_fast = mod.build_deliver(d, mod.parse_deliver(d))
        c_fast = counts(mod, "deliver")
        mod.counts_reset()
        v_yy = mod.build_yyjson(mod.parse_yyjson(d))
        c_yy = counts(mod, "yyjson")
        same_counts = c_leg == c_fast == c_yy
        same_digest = digest(v_leg) == digest(v_fast) == digest(v_yy)
        identity_rows.append(
            f"{name}\t{'yes' if same_counts else 'NO'}\t"
            f"{'yes' if same_digest else 'NO'}"
        )
        del v_leg, v_fast, v_yy
    (out / "identity.tsv").write_text(
        "# doc\tcounts_agree\tdigest_agrees\n" + "\n".join(identity_rows) + "\n"
    )
    if any("\tNO" in r for r in identity_rows):
        print("IDENTITY FAILED; see identity.tsv", file=sys.stderr)
        return 3
    print(f"identity: {len(identity_rows)} documents, counts and digests agree",
          flush=True)

    rows = []
    for name in DOCS:
        d = data[name]
        prep = mod.parse_deliver(d)
        yprep = mod.parse_yyjson(d)
        reps = args.reps
        builds = {"legacy": [], "fast": [], "yyjson": []}
        got = {}
        for r in range(args.rounds):
            order = (["legacy", "fast", "yyjson"] if r % 2 == 0
                     else ["yyjson", "fast", "legacy"])
            for arm in order:
                mod.counts_reset()
                if arm == "legacy":
                    t = timed(mod.build_deliver_legacy, (d, prep), reps)
                    c = counts(mod, "legacy")
                elif arm == "fast":
                    t = timed(mod.build_deliver, (d, prep), reps)
                    c = counts(mod, "deliver")
                else:
                    t = timed(mod.build_yyjson, (yprep,), reps)
                    c = counts(mod, "yyjson")
                builds[arm].append(t)
                if arm in got and got[arm] != c:
                    raise SystemExit(f"{name} {arm}: counts changed in a round")
                got[arm] = c
        del prep, yprep
        med = {arm: statistics.median(xs) for arm, xs in builds.items()}
        c = {k: v / reps for k, v in got["fast"].items()}
        objects = c["lists"] + c["dicts"] + c["strings"] + c["ints"] + \
            c["floats"] + c["bools"]
        rows.append({
            "doc": name,
            "bytes": len(d),
            "counts": c,
            "objects": objects,
            "legacy": med["legacy"],
            "fast": med["fast"],
            "yyjson": med["yyjson"],
        })

    header = ("doc\tbytes\tobjects\tlist_items\tdict_members\tstrings"
              "\tstr_bytes\tints\tfloats\tbools"
              "\tbuild_legacy_ns\tbuild_fast_ns\tbuild_yyjson_ns"
              "\tns_per_object_legacy\tns_per_object_fast"
              "\tns_per_object_yyjson")
    lines = []
    for row in rows:
        c = row["counts"]
        o = row["objects"]
        lines.append(
            f"{row['doc']}\t{row['bytes']}\t{o:.0f}"
            f"\t{c['list_items']:.0f}\t{c['dict_members']:.0f}"
            f"\t{c['strings']:.0f}\t{c['str_bytes']:.0f}"
            f"\t{c['ints']:.0f}\t{c['floats']:.0f}\t{c['bools']:.0f}"
            f"\t{row['legacy']:.0f}\t{row['fast']:.0f}\t{row['yyjson']:.0f}"
            f"\t{row['legacy'] / o:.2f}\t{row['fast'] / o:.2f}"
            f"\t{row['yyjson'] / o:.2f}"
        )
    (out / "bracket.tsv").write_text("# " + header + "\n" + "\n".join(lines) + "\n")

    (out / "micro.tsv").write_text(
        "# operation\tns\n"
        + "\n".join(f"{k}\t{v:.3f}" for k, v in sorted(micro.items()))
        + "\n"
    )

    build_ratio_fast_yy = [r["fast"] / r["yyjson"] for r in rows]
    build_ratio_leg_yy = [r["legacy"] / r["yyjson"] for r in rows]
    build_ratio_fast_leg = [r["fast"] / r["legacy"] for r in rows]
    total_legacy = sum(r["legacy"] for r in rows)
    total_fast = sum(r["fast"] for r in rows)
    total_yy = sum(r["yyjson"] for r in rows)
    total_objects = sum(r["objects"] for r in rows)

    summary = [
        f"documents={len(rows)}",
        f"total_objects={total_objects:.0f}",
        f"total_build_legacy_ns={total_legacy:.0f}",
        f"total_build_fast_ns={total_fast:.0f}",
        f"total_build_yyjson_ns={total_yy:.0f}",
        f"build_ratio_fast_over_yyjson_geomean={geomean(build_ratio_fast_yy):.6f}",
        f"build_ratio_legacy_over_yyjson_geomean={geomean(build_ratio_leg_yy):.6f}",
        f"build_ratio_fast_over_legacy_geomean={geomean(build_ratio_fast_leg):.6f}",
        f"aggregate_ns_per_object_legacy={total_legacy / total_objects:.3f}",
        f"aggregate_ns_per_object_fast={total_fast / total_objects:.3f}",
        f"aggregate_ns_per_object_yyjson={total_yy / total_objects:.3f}",
        f"aggregate_objects_per_ns_fast={total_objects / total_fast:.6f}",
    ]
    (out / "meta.txt").write_text("\n".join(summary) + "\n")

    print("")
    print("isolated CPython call cost (ns per call, one process):")
    for k, v in sorted(micro.items()):
        print(f"  {k:26s} {v:8.2f}")
    print("")
    print("builder, ns per delivered object:")
    for row in rows:
        o = row["objects"]
        print(f"  {row['doc']:18s} objects {o:9.0f}  "
              f"legacy {row['legacy'] / o:6.2f}  "
              f"fast {row['fast'] / o:6.2f}  "
              f"yyjson {row['yyjson'] / o:6.2f}")
    print("")
    print(f"aggregate ns/object: legacy {total_legacy / total_objects:.2f}  "
          f"fast {total_fast / total_objects:.2f}  "
          f"yyjson {total_yy / total_objects:.2f}")
    print(f"build ratio fast/yyjson {geomean(build_ratio_fast_yy):.4f}x  "
          f"legacy/yyjson {geomean(build_ratio_leg_yy):.4f}x  "
          f"fast/legacy {geomean(build_ratio_fast_leg):.4f}x")
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
