#!/usr/bin/env python3
"""Paired bytes-to-Python-object benchmark: native tape versus yyjson.

Both arms are one CPython extension (``pdjson``): the same C API, the same
object-construction helpers, the same number rule.  The only difference inside
the clock is the parser and the traversal it dictates.

Protocol
--------

Six rounds, arms alternating the order in which they run, documents rotated
through each round.  Every timed call is one decode of one document; the value
is constructed inside the clock and destroyed outside it.  A round's figure is
the median of ``--reps`` calls; a document's figure is the median of its round
figures.

Rows per document per round:

    full     bytes -> a complete Python object (parse + construct + free the
             parser's own staging), measured through one extension call
    parse    bytes -> the prepared form only (the record tape / yyjson doc);
             its own free happens outside the clock
    build    a prepared form -> a complete Python object; preparation happens
             outside the clock

``json`` (the standard library) is timed as a control, not as a ratio arm.

Every delivered value is checked before any clock runs: the type-strict digest
of the Python object graph must agree between the stdlib, the tape arm and the
yyjson arm on every document, or the run is void.  The digest walks in document
order and includes each string's bytes and each number's exact value (an int's
decimal text, a float's binary64 bits), so a different object shape cannot pass.
"""
from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import os
import platform
import statistics
import struct
import sys
import time
from pathlib import Path

FNV_SEED = 0xCBF29CE484222325
FNV_PRIME = 0x100000001B3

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
HELDOUT = DOCS[:6]
SHAPES = DOCS[6:]


class NotCanonical(ValueError):
    pass


# --------------------------------------------------------------- digest ----


def _feed(value, out):
    if value is None:
        out.append(b"n")
    elif value is True:
        out.append(b"t")
    elif value is False:
        out.append(b"f")
    elif isinstance(value, int):
        out.append(b"i")
        out.append(str(value).encode("ascii"))
        out.append(b";")
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise NotCanonical(f"non-finite float {value!r}")
        out.append(b"d")
        out.append(struct.pack(">d", value))
    elif isinstance(value, str):
        body = value.encode("utf-8")
        out.append(b"s")
        out.append(len(body).to_bytes(8, "big"))
        out.append(body)
    elif isinstance(value, list):
        out.append(b"[")
        out.append(len(value).to_bytes(8, "big"))
        for item in value:
            _feed(item, out)
        out.append(b"]")
    elif isinstance(value, dict):
        out.append(b"{")
        out.append(len(value).to_bytes(8, "big"))
        for key, item in value.items():
            if not isinstance(key, str):
                raise NotCanonical(f"non-string key {key!r}")
            _feed(key, out)
            _feed(item, out)
        out.append(b"}")
    else:
        raise NotCanonical(f"unexpected decoded type {type(value).__name__}")


def digest(value):
    out = []
    _feed(value, out)
    return hashlib.sha256(b"".join(out)).hexdigest()


def structural_digest(value):
    """The manifest's tag-only digest, over the delivered objects.

    Not the comparison digest; it binds the delivered object graph to the
    corpus manifest's tags so a decode cannot pass on a subtree alone.
    """
    count = 0
    h = FNV_SEED
    stack = [value]
    while stack:
        v = stack.pop()
        if isinstance(v, tuple):  # (close, container)
            tag = v[0]
        elif v is None:
            tag = 0x6E
        elif v is True:
            tag = 0x74
        elif v is False:
            tag = 0x66
        elif isinstance(v, (int, float)):
            tag = 0x23
        elif isinstance(v, str):
            tag = 0x22
        elif isinstance(v, list):
            tag = 0x5B
            stack.append((0x5D, None))
            stack.extend(reversed(v))
        elif isinstance(v, dict):
            tag = 0x7B
            stack.append((0x7D, None))
            for key, item in reversed(list(v.items())):
                stack.append(item)
                stack.append((0x6B, None))
        else:
            raise NotCanonical(f"unexpected decoded type {type(v).__name__}")
        count += 1
        h = ((h ^ tag) * FNV_PRIME) & 0xFFFFFFFFFFFFFFFF
    return count, f"{h:016x}"


# ---------------------------------------------------------- measurements ---


def timed_reps(fn, args, reps):
    out = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        v = fn(*args)
        t1 = time.perf_counter_ns()
        out.append(t1 - t0)
        del v
    return out


def summarise(samples):
    return statistics.median(samples), min(samples)


def cpu_totals():
    for line in Path("/proc/stat").read_text().splitlines():
        if line.startswith("cpu "):
            f = [int(x) for x in line.split()[1:]]
            return sum(f[:8]), f[7] if len(f) > 7 else 0
    return 0, 0


def load1():
    return os.getloadavg()[0]


def sha256_file(path: Path):
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def geomean(values):
    return math.exp(sum(math.log(v) for v in values) / len(values))


# ----------------------------------------------------------------- main ----


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--module-dir", required=True)
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--reps", type=int, default=11)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--verify-only", action="store_true")
    args = ap.parse_args(argv)

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    corpus = Path(args.corpus)
    manifest = Path(args.manifest)

    sys.path.insert(0, args.module_dir)
    import pdjson as mod

    # Corpus identity.
    rows = []
    for line in manifest.read_text().splitlines()[1:]:
        if not line.strip():
            continue
        name, nbytes, sha, tags, dig = line.split("\t")
        rows.append((name, int(nbytes), sha, int(tags), dig))
    want = {r[0]: r for r in rows}
    data = {}
    for name in DOCS:
        if name not in want:
            raise SystemExit(f"manifest has no {name}")
        b = (corpus / name).read_bytes()
        nbytes, sha = want[name][1], want[name][2]
        if len(b) != nbytes or hashlib.sha256(b).hexdigest() != sha:
            raise SystemExit(f"corpus {name} does not match the manifest")
        data[name] = b
    manifest_sha = sha256_file(manifest)

    meta = [
        f"host={platform.node()}",
        f"kernel={platform.release()} {platform.machine()}",
        f"cpu_model={cpu_model()}",
        f"nproc={os.cpu_count()}",
        f"affinity={sorted(os.sched_getaffinity(0))}",
        f"python={sys.version.replace(chr(10), ' ')}",
        f"python_executable={sys.executable}",
        f"module_file={mod.__file__}",
        f"module_sha256={sha256_file(Path(mod.__file__))}",
        f"module_number_rule={getattr(mod, 'NUMBER_RULE', '')}",
        f"manifest_sha256={manifest_sha}",
        f"reps={args.reps}",
        f"rounds={args.rounds}",
        f"clock=time.perf_counter_ns",
        f"gc=disabled-during-timing",
    ]
    for name in DOCS:
        meta.append(f"doc_sha256={want[name][2]} {name}")

    # Verification: three actors must deliver the same object graph.
    verify_rows = []
    ok = True
    for name in DOCS:
        d = data[name]
        v_std = json.loads(d)
        v_ours = mod.loads_ours(d)
        v_yy = mod.loads_yyjson(d)
        h_std = digest(v_std)
        h_ours = digest(v_ours)
        h_yy = digest(v_yy)
        c_ours, s_ours = structural_digest(v_ours)
        c_std, s_std = structural_digest(v_std)
        c_yy, s_yy = structural_digest(v_yy)
        agree = h_std == h_ours == h_yy
        tags_ok = (c_ours, s_ours) == (c_std, s_std) == (c_yy, s_yy)
        manifest_ok = (c_ours, s_ours) == (want[name][3], want[name][4])
        ok = ok and agree and tags_ok and manifest_ok
        verify_rows.append(
            "\t".join(
                [
                    name,
                    "yes" if agree else "NO",
                    h_std,
                    h_ours,
                    h_yy,
                    f"{c_ours}:{s_ours}",
                    "yes" if manifest_ok else "NO",
                    "yes" if tags_ok else "NO",
                ]
            )
        )
        del v_std, v_ours, v_yy
    (out / "verify.tsv").write_text(
        "# doc\tobjects_agree\tdigest_stdlib\tdigest_ours\tdigest_yyjson"
        "\tstructural_count:digest\tmanifest_tags\tstructural_agree\n"
        + "\n".join(verify_rows)
        + "\n"
    )
    if not ok:
        (out / "meta.txt").write_text("\n".join(meta) + "\n")
        print("VERIFY FAILED; see verify.tsv", file=sys.stderr)
        return 3
    print(f"verify: {len(verify_rows)} documents, object digests agree", flush=True)
    if args.verify_only:
        (out / "meta.txt").write_text("\n".join(meta) + "\n")
        return 0

    gc.disable()
    rounds = []
    round_rows = []
    t_start = time.time()
    for r in range(1, args.rounds + 1):
        order = ["ours", "yyjson"] if r % 2 == 1 else ["yyjson", "ours"]
        docs = [DOCS[(i + r - 1) % len(DOCS)] for i in range(len(DOCS))]
        total0, steal0 = cpu_totals()
        load0 = load1()
        r0 = time.time()
        for name in docs:
            d = data[name]
            res = {"round": r, "doc": name}

            full = {}
            for arm in order:
                fn = mod.loads_ours if arm == "ours" else mod.loads_yyjson
                med, mn = summarise(timed_reps(fn, (d,), args.reps))
                full[arm] = med
                round_rows.append(
                    f"{r}\t{name}\t{arm}\tfull\t{med}\t{mn}\t{args.reps}"
                )
            # Control arm: not part of any ratio.
            med, mn = summarise(timed_reps(json.loads, (d,), args.reps))
            full["json"] = med
            round_rows.append(
                f"{r}\t{name}\tjson\tfull\t{med}\t{mn}\t{args.reps}"
            )

            prepared = {
                "ours": mod.parse_ours(d),
                "yyjson": mod.parse_yyjson(d),
            }
            parse = {}
            build = {}
            for arm in order:
                pfn = mod.parse_ours if arm == "ours" else mod.parse_yyjson
                bfn = mod.build_ours if arm == "ours" else mod.build_yyjson
                barg = (d, prepared[arm]) if arm == "ours" else (prepared[arm],)
                med, mn = summarise(timed_reps(pfn, (d,), args.reps))
                parse[arm] = med
                round_rows.append(
                    f"{r}\t{name}\t{arm}\tparse\t{med}\t{mn}\t{args.reps}"
                )
                med, mn = summarise(timed_reps(bfn, barg, args.reps))
                build[arm] = med
                round_rows.append(
                    f"{r}\t{name}\t{arm}\tbuild\t{med}\t{mn}\t{args.reps}"
                )
            del prepared
            res.update(full=full, parse=parse, build=build)
            rounds.append(res)
        total1, steal1 = cpu_totals()
        load1a = load1()
        round_rows.append(
            f"{r}\t-\t-\tround\t{int((time.time() - r0) * 1e9)}\t"
            f"{load0:.3f}:{load1a:.3f}\tsteal={steal1 - steal0}"
            f":total={total1 - total0}:load1_before={load0:.3f}"
            f":load1_after={load1a:.3f}"
        )
        print(
            f"round {r}: order {order}, wall {time.time() - r0:.1f}s, "
            f"load1 {load0:.2f}->{load1a:.2f}, "
            f"steal {steal1 - steal0}/{total1 - total0} ticks",
            flush=True,
        )

    (out / "rounds.tsv").write_text(
        "# round\tdoc\tarm\trow\tmedian_ns\tmin_ns\treps\n"
        + "\n".join(round_rows)
        + "\n"
    )

    def med_of(doc, arm, row):
        vals = [
            r[row][arm]
            for r in rounds
            if r["doc"] == doc
        ]
        return statistics.median(vals)

    summary = []
    ratio_full = []
    ratio_parse = []
    ratio_build = []
    ratio_sum = []
    lines = []
    header = (
        "doc\tbytes\tfull_ours_ns\tfull_yyjson_ns\tfull_ratio"
        "\tparse_ours_ns\tparse_yyjson_ns\tparse_ratio"
        "\tbuild_ours_ns\tbuild_yyjson_ns\tbuild_ratio"
        "\tsum_ours_ns\tsum_yyjson_ns\tsum_ratio\tdigest"
    )
    lines.append(header)
    digests = {r.split("\t")[0]: r.split("\t")[3] for r in verify_rows}
    for name in DOCS:
        f_o = med_of(name, "ours", "full")
        f_y = med_of(name, "yyjson", "full")
        p_o = med_of(name, "ours", "parse")
        p_y = med_of(name, "yyjson", "parse")
        b_o = med_of(name, "ours", "build")
        b_y = med_of(name, "yyjson", "build")
        rr = f_o / f_y
        pr = p_o / p_y
        br = b_o / b_y
        sr = (p_o + b_o) / (p_y + b_y)
        ratio_full.append(rr)
        ratio_parse.append(pr)
        ratio_build.append(br)
        ratio_sum.append(sr)
        summary.append(
            "\t".join(
                [
                    name,
                    str(len(data[name])),
                    f"{f_o:.0f}",
                    f"{f_y:.0f}",
                    f"{rr:.4f}",
                    f"{p_o:.0f}",
                    f"{p_y:.0f}",
                    f"{pr:.4f}",
                    f"{b_o:.0f}",
                    f"{b_y:.0f}",
                    f"{br:.4f}",
                    f"{p_o + b_o:.0f}",
                    f"{p_y + b_y:.0f}",
                    f"{sr:.4f}",
                    digests[name],
                ]
            )
        )
    (out / "summary.tsv").write_text(
        "# ours/yyjson ratios are ours divided by yyjson's nanoseconds; "
        ">1 means ours is slower\n"
        + "\n".join(lines + summary)
        + "\n"
    )

    def gm(xs):
        return geomean(xs)

    def block(names, label):
        idx = [DOCS.index(n) for n in names]
        print(
            f"{label}: full {gm([ratio_full[i] for i in idx]):.3f}x  "
            f"parse {gm([ratio_parse[i] for i in idx]):.3f}x  "
            f"build {gm([ratio_build[i] for i in idx]):.3f}x  "
            f"parse+build {gm([ratio_sum[i] for i in idx]):.3f}x"
        )

    print("")
    print("ours/yyjson, >1 means ours is slower:")
    block(DOCS, "all ten")
    block(HELDOUT, "held-out six")
    block(SHAPES, "shapes four")

    meta += [
        f"ratio_full_geomean={gm(ratio_full):.6f}",
        f"ratio_parse_geomean={gm(ratio_parse):.6f}",
        f"ratio_build_geomean={gm(ratio_build):.6f}",
        f"ratio_parse_plus_build_geomean={gm(ratio_sum):.6f}",
        f"ratio_full_geomean_heldout={gm([ratio_full[DOCS.index(n)] for n in HELDOUT]):.6f}",
        f"ratio_full_geomean_shapes={gm([ratio_full[DOCS.index(n)] for n in SHAPES]):.6f}",
        f"wall_seconds={time.time() - t_start:.3f}",
    ]
    (out / "meta.txt").write_text("\n".join(meta) + "\n")

    print("")
    print("per document (median over rounds):")
    print(header)
    for row in summary:
        print(row)
    print("")
    print(f"wrote {out}")
    return 0


def cpu_model():
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return "unknown"


if __name__ == "__main__":
    raise SystemExit(main())
