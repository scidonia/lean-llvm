"""Paired materialised-value benchmark for the native-tape extension.

The question is per document: at equal input, how long does the extension take
to return the same Python value an incumbent returns, and how much of that is
the parse versus the object construction?

Arms
----

``yjson``, ``orjson``, ``json``
    Incumbent decoders, each called once per document with the same ``bytes``
    and returning ordinary Python values.

``tape_loads``
    ``tape_native.loads``: validate to the packed tape, then construct Python
    objects from its records.

``tape_parse``
    ``tape_native.parse``: the parse alone, ending when the records are ready.
    This is the row the gate called parse-only.

``tape_build`` (diagnostic)
    ``tape_native.build`` over a tape prepared outside the clock.  This is the
    construction cost alone; it is reported beside the split, not compared to
    the incumbents, because it is not a decoder call.

Protocol
--------

One pinned core, one process.  Every arm is warmed on every document first.
Rounds alternate the arm order and rotate the document order; within a round
each arm runs ``reps`` times per document and the round's figure is the median
of those calls.  A document's figure is the median of its round figures.  The
ratio is computed inside each round from the two arms' round figures and then
taken over rounds (median, min, max), so a drift between rounds cannot make a
ratio that never existed in one.

Values are checked outside the clock: every constructing arm's value goes
through ``bench.canonical`` (type-strict) and must agree with every other arm
and, for the held-out set, with the manifest's pinned digest.  The four 1 MiB
shapes also have their structural record count checked against the gate's
recorded token counts, which binds these bytes to the documents the gate
measured.

Host state (CPU model, affinity, kernel, interpreter, extension and wheel
hashes, per-round load average and steal time) is recorded in the same file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import statistics
import sys
import time
from pathlib import Path
from typing import Any, Callable

from .canonical import canonical_digest, describe
from .corpus import read_manifest

SHAPE_TOKENS = {
    # `probes/bench/structural/run-gate-competitive-01a21253-20261129`'s
    # recorded token counts for the four 1 MiB shapes.  A non-separator record
    # count equal to these is what binds these bytes to the gate's corpus.
    "dense-1m": 279618,
    "escaped-1m": 55190,
    "numeric-1m": 37451,
    "nested-1m": 1040387,
}

CLOCK = time.perf_counter_ns


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def geomean(values: list[float]) -> float:
    return math.exp(sum(math.log(v) for v in values) / len(values))


def median(values: list[float]) -> float:
    return statistics.median(values)


# -------------------------------------------------------------- host state --


def cpu_model() -> str:
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return "unknown"


def stat_totals() -> dict[str, int]:
    """Total jiffies and steal jiffies from the aggregate `cpu` line."""
    for line in Path("/proc/stat").read_text().splitlines():
        if line.startswith("cpu "):
            f = [int(x) for x in line.split()[1:]]
            return {"total": sum(f), "steal": f[8] if len(f) > 8 else 0}
    return {"total": 0, "steal": 0}


def module_identity(name: str) -> dict[str, Any]:
    try:
        mod = __import__(name)
    except Exception as exc:  # noqa: BLE001
        return {"module": name, "import_error": repr(exc)}
    files = []
    f = getattr(mod, "__file__", None)
    if f:
        p = Path(f)
        candidates = sorted(p.parent.rglob("*")) if p.name.startswith("__init__") else [p]
        files = [
            {"file": str(c), "sha256": sha256_file(c)}
            for c in candidates
            if c.is_file()
        ]
    return {
        "module": name,
        "version": getattr(mod, "__version__", None),
        "file": f,
        "files": files,
    }


# -------------------------------------------------------------------- arms --


def import_extension(path: Path):
    sys.path.insert(0, str(path))
    import tape_native  # noqa: PLC0415

    return tape_native


def build_arms(ext) -> list[dict[str, Any]]:
    yjson = None
    orjson = None
    try:
        import yjson as _y  # noqa: PLC0415

        yjson = _y
    except Exception:  # noqa: BLE001
        pass
    try:
        import orjson as _o  # noqa: PLC0415

        orjson = _o
    except Exception:  # noqa: BLE001
        pass
    import json as _json  # noqa: PLC0415

    arms: list[dict[str, Any]] = []

    def add(name, kind, fn, note=""):
        arms.append({"name": name, "kind": kind, "fn": fn, "note": note})

    if yjson is not None:
        add("yjson", "incumbent", yjson.loads)
    if orjson is not None:
        add("orjson", "incumbent", orjson.loads)
    add("json", "incumbent", _json.loads)
    add("tape_parse", "candidate-parse", ext.parse)
    add("tape_loads", "candidate", ext.loads)
    return arms


# ------------------------------------------------------------------ corpus --


def collect_documents(corpus: Path, manifest_path: Path, shapes: Path) -> list[dict[str, Any]]:
    docs: list[dict[str, Any]] = []
    for row in read_manifest(manifest_path):
        if row["set"] != "heldout":
            continue
        p = corpus / row["file"]
        got = sha256_file(p)
        if got != row["sha256"]:
            raise SystemExit(f"{p}: sha256 {got} != manifest {row['sha256']}")
        docs.append(
            {
                "doc": row["file"],
                "set": "heldout",
                "shape": row["shape"],
                "path": p,
                "bytes": int(row["bytes"]),
                "sha256": got,
                "expected": row["value_sha256"],
                "records": int(row["records"]),
            }
        )
    for name in ("dense-1m", "escaped-1m", "numeric-1m", "nested-1m"):
        p = shapes / f"{name}.json"
        docs.append(
            {
                "doc": f"shape/{name}",
                "set": "shape",
                "shape": name.rsplit("-", 1)[0],
                "path": p,
                "bytes": p.stat().st_size,
                "sha256": sha256_file(p),
                "expected": None,
                "records": SHAPE_TOKENS[name],
            }
        )
    return docs


# ------------------------------------------------------------------ checks --


def check_documents(ext, arms, docs) -> list[dict[str, Any]]:
    """Value and record-count checks for every document, outside any clock."""
    out = []
    for d in docs:
        data = d["path"].read_bytes()
        tape = ext.parse(data)
        total, structural = ext.stats(tape)
        if d["set"] == "shape" and structural != d["records"]:
            raise SystemExit(
                f"{d['doc']}: structural count {structural} != gate {d['records']}"
            )
        digests = {}
        for arm in arms:
            if arm["kind"] == "candidate-parse":
                continue
            value = arm["fn"](data)
            digests[arm["name"]] = canonical_digest(value)
        v_build = canonical_digest(ext.build(data, tape))
        digests["tape_build"] = v_build
        unique = sorted(set(digests.values()))
        if len(unique) != 1:
            detail = ", ".join(f"{k}={v[:12]}" for k, v in digests.items())
            raise SystemExit(f"{d['doc']}: arms disagree: {detail}")
        if d["expected"] is not None and unique[0] != d["expected"]:
            sample = ext.loads(data)
            raise SystemExit(
                f"{d['doc']}: digest {unique[0][:12]} != manifest "
                f"{d['expected'][:12]} ({describe(sample)})"
            )
        out.append(
            {
                "doc": d["doc"],
                "records": total,
                "structural": structural,
                "value_sha256": unique[0],
                "agreement": sorted(digests),
            }
        )
    return out


# ------------------------------------------------------------------ timing --


def time_calls(fn: Callable[[bytes], Any], data: bytes, reps: int) -> list[int]:
    ts = []
    for _ in range(reps):
        t0 = CLOCK()
        fn(data)
        t1 = CLOCK()
        ts.append(t1 - t0)
    return ts


def run_session(ext, arms, docs, rounds: int, reps: int, warm: int, log) -> dict[str, Any]:
    # Prepared tapes for the construction-only diagnostic, outside the clock.
    build_tapes = {d["doc"]: ext.parse(d["path"].read_bytes()) for d in docs}
    arms = list(arms)
    arms.append(
        {
            "name": "tape_build",
            "kind": "diagnostic",
            "note": "construction only; tape prepared outside the clock",
            "fn": lambda data: None,
        }
    )
    data = {d["doc"]: d["path"].read_bytes() for d in docs}

    # Warm every arm on every document.
    for d in docs:
        b = data[d["doc"]]
        for arm in arms:
            if arm["name"] == "tape_build":
                for _ in range(warm):
                    ext.build(b, build_tapes[d["doc"]])
            else:
                for _ in range(warm):
                    arm["fn"](b)

    raw: list[dict[str, Any]] = []
    round_medians: list[dict[str, dict[str, float]]] = []
    host_rounds: list[dict[str, Any]] = []
    s0 = stat_totals()
    w0 = CLOCK()
    order = [a["name"] for a in arms]

    for r in range(rounds):
        rotated_arms = order[r % len(order):] + order[: r % len(order)]
        if r % 2 == 1:
            rotated_arms = list(reversed(rotated_arms))
        rotated_docs = docs[r % len(docs):] + docs[: r % len(docs)]
        med: dict[str, dict[str, float]] = {}
        sr0 = stat_totals()
        wr0 = CLOCK()
        for d in rotated_docs:
            b = data[d["doc"]]
            med[d["doc"]] = {}
            for name in rotated_arms:
                if name == "tape_build":
                    tape = build_tapes[d["doc"]]
                    fn = lambda x, _b=b, _t=tape: ext.build(_b, _t)
                else:
                    fn = next(a["fn"] for a in arms if a["name"] == name)
                ts = time_calls(fn, b, reps)
                for rep, ns in enumerate(ts):
                    raw.append({"round": r + 1, "doc": d["doc"], "arm": name,
                                "rep": rep, "ns": ns})
                med[d["doc"]][name] = median(ts)
        sr1 = stat_totals()
        wr1 = CLOCK()
        round_medians.append(med)
        load = os.getloadavg()
        host_rounds.append(
            {
                "round": r + 1,
                "arm_order": rotated_arms,
                "doc_order": [d["doc"] for d in rotated_docs],
                "wall_ms": (wr1 - wr0) / 1e6,
                "steal_ms": (sr1["steal"] - sr0["steal"]) / os.sysconf("SC_CLK_TCK") * 1e3,
                "loadavg": list(load),
                "medians_ms": {
                    dn: {k: v / 1e6 for k, v in m.items()} for dn, m in med.items()
                },
            }
        )
        log(
            f"round {r + 1}/{rounds}: wall={host_rounds[-1]['wall_ms']:.0f}ms "
            f"steal={host_rounds[-1]['steal_ms']:.0f}ms load={load[0]:.2f}"
        )

    s1 = stat_totals()
    w1 = CLOCK()
    docs_names = [d["doc"] for d in docs]
    per_arm: dict[str, dict[str, Any]] = {}
    for name in order:
        per_arm[name] = {}
        for dn in docs_names:
            per_round = [rm[dn][name] for rm in round_medians]
            per_arm[name][dn] = {
                "median_ns": median(per_round),
                "min_ns": min(per_round),
                "max_ns": max(per_round),
                "spread_pct": (max(per_round) / min(per_round) - 1.0) * 100.0,
                "rounds_ns": per_round,
            }

    # Paired ratios, inside each round.
    def paired(num: str, den: str) -> dict[str, Any]:
        out = {}
        for dn in docs_names:
            rs = [rm[dn][num] / rm[dn][den] for rm in round_medians]
            out[dn] = {
                "median": median(rs),
                "min": min(rs),
                "max": max(rs),
                "rounds": rs,
            }
        return out

    ratios = {
        "tape_loads/json": paired("tape_loads", "json"),
        "tape_parse/yjson": paired("tape_parse", "yjson"),
    }
    for other in ("yjson", "orjson"):
        if other in order:
            ratios[f"tape_loads/{other}"] = paired("tape_loads", other)
    if "yjson" in order and "orjson" in order:
        ratios["yjson/orjson"] = paired("yjson", "orjson")
    return {
        "raw": raw,
        "per_arm": per_arm,
        "ratios": ratios,
        "host": {
            "wall_ms": (w1 - w0) / 1e6,
            "steal_ms": (s1["steal"] - s0["steal"]) / os.sysconf("SC_CLK_TCK") * 1e3,
            "rounds": host_rounds,
        },
    }


# ------------------------------------------------------------------ output --


def summarise(ext, arms, docs, session, checks) -> dict[str, Any]:
    heldout = [d["doc"] for d in docs if d["set"] == "heldout"]
    shapes = [d["doc"] for d in docs if d["set"] == "shape"]
    names = [a["name"] for a in arms if a["kind"] != "diagnostic"] + ["tape_build"]
    table = []
    for d in docs:
        dn = d["doc"]
        row = {
            "doc": dn,
            "set": d["set"],
            "bytes": d["bytes"],
            "sha256": d["sha256"],
            "median_ms": {n: session["per_arm"][n][dn]["median_ns"] / 1e6 for n in names},
        }
        row["records"] = checks[dn]["records"]
        row["structural"] = checks[dn]["structural"]
        for other in ("yjson", "orjson", "json"):
            key = f"tape_loads/{other}"
            if other in names and key in session["ratios"]:
                row[f"ratio_{other}"] = session["ratios"][key][dn]["median"]
                row[f"ratio_{other}_min"] = session["ratios"][key][dn]["min"]
                row[f"ratio_{other}_max"] = session["ratios"][key][dn]["max"]
        parse_ms = row["median_ms"]["tape_parse"]
        loads_ms = row["median_ms"]["tape_loads"]
        row["construction_ms"] = loads_ms - parse_ms
        row["construction_share_of_loads"] = (
            (loads_ms - parse_ms) / loads_ms if loads_ms else None
        )
        row["round_spread_pct"] = {
            n: session["per_arm"][n][dn]["spread_pct"] for n in names
        }
        table.append(row)

    held_ratios = [row["ratio_yjson"] for row in table if row["doc"] in heldout]
    shape_ratios = [row["ratio_yjson"] for row in table if row["doc"] in shapes]
    return {
        "table": table,
        "aggregate": {
            "heldout_geomean_ratio_yjson": geomean(held_ratios) if held_ratios else None,
            "shapes_geomean_ratio_yjson": geomean(shape_ratios) if shape_ratios else None,
            "all_geomean_ratio_yjson": geomean(held_ratios + shape_ratios),
            "heldout_geomean_ratio_orjson": (
                geomean([row["ratio_orjson"] for row in table
                         if row["doc"] in heldout and "ratio_orjson" in row])
                if any("ratio_orjson" in row for row in table) else None
            ),
        },
    }


def print_table(summary, session) -> None:
    cols = (
        "doc", "bytes", "records", "tape_parse", "tape_loads", "tape_build",
        "yjson", "orjson", "json", "ratio_yjson", "construct%",
    )
    print("\t".join(cols))
    for row in summary["table"]:
        m = row["median_ms"]
        print(
            "\t".join(
                [
                    row["doc"],
                    str(row["bytes"]),
                    str(row["records"]),
                    f"{m['tape_parse']:.4f}",
                    f"{m['tape_loads']:.4f}",
                    f"{m['tape_build']:.4f}",
                    f"{m['yjson']:.4f}",
                    f"{m['orjson']:.4f}" if "orjson" in m else "na",
                    f"{m['json']:.4f}",
                    f"{row['ratio_yjson']:.4f}",
                    f"{100 * row['construction_share_of_loads']:.1f}",
                ]
            )
        )
    print()
    agg = summary["aggregate"]
    print(f"heldout geomean tape_loads/yjson = {agg['heldout_geomean_ratio_yjson']:.4f}")
    print(f"shapes  geomean tape_loads/yjson = {agg['shapes_geomean_ratio_yjson']:.4f}")
    print(f"all     geomean tape_loads/yjson = {agg['all_geomean_ratio_yjson']:.4f}")
    print(f"heldout geomean tape_loads/orjson = {agg['heldout_geomean_ratio_orjson']:.4f}")
    print(
        f"host wall={session['host']['wall_ms'] / 1e3:.1f}s "
        f"steal={session['host']['steal_ms'] / 1e3:.2f}s"
    )


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--corpus", type=Path, required=True)
    p.add_argument("--manifest", type=Path, required=True)
    p.add_argument("--shapes", type=Path, required=True)
    p.add_argument("--module-dir", type=Path, required=True)
    p.add_argument("--rounds", type=int, default=6)
    p.add_argument("--reps", type=int, default=15)
    p.add_argument("--warm", type=int, default=3)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--raw", type=Path, default=None)
    p.add_argument("--build-info", type=Path, default=None)
    p.add_argument("--check-only", action="store_true")
    args = p.parse_args(argv)

    ext = import_extension(args.module_dir)

    def log(msg):
        print(msg, file=sys.stderr, flush=True)

    # One pinned core, as the gate did.
    try:
        os.sched_setaffinity(0, {0})
    except OSError as exc:
        log(f"warning: could not pin to CPU 0: {exc}")

    docs = collect_documents(args.corpus, args.manifest, args.shapes)
    log(f"{len(docs)} documents, {sum(d['bytes'] for d in docs)} bytes")
    arms = build_arms(ext)
    if not any(a["name"] == "yjson" for a in arms):
        raise SystemExit("yjson did not import; the comparison has no primary arm")
    checks = check_documents(ext, arms, docs)
    for c in checks:
        log(f"check {c['doc']}: records={c['records']} "
            f"structural={c['structural']} digest={c['value_sha256'][:12]}")
    if args.check_only:
        print(json.dumps(checks, indent=2))
        return 0

    session = run_session(ext, arms, docs, args.rounds, args.reps, args.warm, log)
    checks_by_doc = {c["doc"]: c for c in checks}
    summary = summarise(ext, arms, docs, session, checks_by_doc)

    meta = {
        "host": {
            "cpu_model": cpu_model(),
            "nproc": os.cpu_count(),
            "affinity": sorted(os.sched_getaffinity(0)),
            "kernel": platform.release(),
            "machine": platform.machine(),
        },
        "interpreter": {
            "version": sys.version,
            "executable": sys.executable,
            "prefix": sys.prefix,
            "sha256": sha256_file(Path(sys.executable)),
        },
        "extension": {
            "module": ext.__name__,
            "file": ext.__file__,
            "sha256": sha256_file(Path(ext.__file__)) if ext.__file__ else None,
        },
        "incumbents": {n: module_identity(n) for n in ("yjson", "orjson")},
        "harness": {
            "file": __file__,
            "sha256": sha256_file(Path(__file__).resolve()),
        },
        "manifest": {
            "file": str(args.manifest),
            "sha256": sha256_file(args.manifest),
        },
        "build_info": (
            args.build_info.read_text() if args.build_info and args.build_info.exists() else None
        ),
        "build_info_sha256": (
            sha256_file(args.build_info) if args.build_info and args.build_info.exists() else None
        ),
        "corpus": [
            {"doc": d["doc"], "bytes": d["bytes"], "sha256": d["sha256"],
             "expected_value_sha256": d["expected"], "gate_records": d["records"]}
            for d in docs
        ],
        "documents": docs_as_json(docs),
        "protocol": {
            "rounds": args.rounds,
            "reps": args.reps,
            "warm": args.warm,
            "arms": [{"name": a["name"], "kind": a["kind"]} for a in arms]
            + [{"name": "tape_build", "kind": "diagnostic"}],
        },
    }
    result = {
        "meta": meta,
        "checks": checks,
        "session": {k: session[k] for k in ("per_arm", "ratios", "host")},
        "summary": summary,
    }
    args.out.write_text(json.dumps(result, indent=2))
    if args.raw:
        with args.raw.open("w") as fh:
            for row in session["raw"]:
                fh.write(json.dumps(row) + "\n")
    print_table(summary, session)
    print(f"\nwrote {args.out}")
    return 0


def docs_as_json(docs) -> list[dict[str, Any]]:
    return [
        {"doc": d["doc"], "set": d["set"], "shape": d["shape"], "bytes": d["bytes"],
         "sha256": d["sha256"], "expected_value_sha256": d["expected"]}
        for d in docs
    ]


if __name__ == "__main__":
    raise SystemExit(main())
