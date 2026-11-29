"""Paired benchmark over a manifest corpus.

Discipline, all of it recorded in every raw row:

* one core, fixed by ``sched_setaffinity`` before any timing;
* every arm gets one warm pass of every document outside the clock;
* the arm order rotates each round and reverses on alternate rounds, and the
  document order rotates too;
* ``reps`` calls are timed per arm/document/round and reduced to their median;
  the whole set is repeated for ``rounds`` rounds;
* after timing, outside the clock, the returned value is reduced to the
  type-strict digest and compared with the manifest.  That check happens every
  round; a mismatch aborts the session.

The replay arm is diagnostic: it builds Python objects from the portable
record stream and contains no parser or traversal.  It is reported but is not
an incumbent for the funding threshold.
"""

from __future__ import annotations

import gc
import json
import math
import os
import statistics
import time
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Callable

from . import adapters, corpus, env, native, records, sink
from .canonical import NotCanonical, canonical_digest, describe

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


class BenchmarkFailure(RuntimeError):
    pass


@dataclass
class Doc:
    file: str
    set: str
    shape: str
    data: bytes
    expected_digest: str
    records: int
    max_depth: int


@dataclass
class BenchArm:
    name: str
    kind: str
    fn: Callable[[Doc], Any]
    metadata: dict[str, Any] = field(default_factory=dict)


def load_docs(corpus_dir: Path, manifest_path: Path,
              sets: tuple[str, ...]) -> dict[str, list[Doc]]:
    out: dict[str, list[Doc]] = {s: [] for s in sets}
    for row in corpus.read_manifest(manifest_path):
        if row["set"] not in sets:
            continue
        path = corpus_dir / row["file"]
        out[row["set"]].append(Doc(
            file=row["file"],
            set=row["set"],
            shape=row["shape"],
            data=path.read_bytes(),
            expected_digest=row["value_sha256"],
            records=int(row["records"]),
            max_depth=int(row["max_depth"]),
        ))
    for name, docs in out.items():
        if not docs:
            raise BenchmarkFailure(f"no corpus documents in set {name!r}")
    return out


def _replay_arm(docs: list[Doc]) -> BenchArm:
    prepared: dict[str, records.Prepared] = {}
    for doc in docs:
        # Build records from a trusted decode of the valid corpus document.
        # This path is outside every timed region.
        import json as stdlib_json

        value = stdlib_json.loads(doc.data)
        blob = records.encode(value)
        prepared[doc.file] = records.prepare(blob)

    def replay(doc: Doc) -> Any:
        return sink.replay(prepared[doc.file])

    return BenchArm(
        name="diagnostic:replay-sink",
        kind="diagnostic",
        fn=replay,
        metadata={
            "implementation": "bench.sink.ReplaySink",
            "record_format": "PYJSONR1",
            "source_files": [
                {"file": "bench/sink.py",
                 "sha256": adapters.file_sha256(HERE / "sink.py")},
                {"file": "bench/records.py",
                 "sha256": adapters.file_sha256(HERE / "records.py")},
            ],
            "documents_prepared": len(prepared),
        },
    )


def pin_cpu(cpu: int | None) -> dict[str, Any]:
    try:
        before = sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        before = []
    if cpu is None:
        if not before:
            raise BenchmarkFailure(
                "cannot pin a core: sched_getaffinity is unavailable; "
                "run under taskset -c <cpu>"
            )
        cpu = before[0]
    if cpu not in before:
        raise BenchmarkFailure(f"cpu {cpu} is not in the current affinity {before}")
    os.sched_setaffinity(0, {cpu})
    after = sorted(os.sched_getaffinity(0))
    if after != [cpu]:
        raise BenchmarkFailure(f"affinity is {after}, expected [{cpu}]")
    return {"cpu": cpu, "before": before, "after": after}


def timed_block(
    arm: BenchArm,
    doc: Doc,
    reps: int,
) -> tuple[list[int], Any, str | None]:
    times: list[int] = []
    value: Any = None
    clock = time.perf_counter_ns
    fn = arm.fn
    try:
        for _ in range(reps):
            t0 = clock()
            value = fn(doc)
            t1 = clock()
            times.append(t1 - t0)
    except Exception as exc:  # noqa: BLE001 - a decoder error is a failure here
        return times, None, f"{type(exc).__name__}: {exc}"
    return times, value, None


def measure_document(
    arm: BenchArm,
    doc: Doc,
    reps: int,
    round_index: int,
    session: str,
    group: str,
    raw_fh,
) -> dict[str, Any]:
    times, value, error = timed_block(arm, doc, reps)
    digest_ok = False
    actual_digest = None
    detail = ""
    if error is None:
        try:
            actual_digest = canonical_digest(value)
        except NotCanonical as exc:
            error = f"value is not canonical: {exc}"
        if actual_digest is not None:
            digest_ok = actual_digest == doc.expected_digest
            if not digest_ok:
                detail = describe(value)
                error = (f"digest mismatch for {doc.file}: expected "
                         f"{doc.expected_digest}, got {actual_digest} ({detail})")
    row = {
        "session": session,
        "round": round_index,
        "group": group,
        "set": doc.set,
        "file": doc.file,
        "shape": doc.shape,
        "bytes": len(doc.data),
        "arm": arm.name,
        "kind": arm.kind,
        "reps": reps,
        "times_ns": times,
        "median_ns": int(statistics.median(times)) if times else None,
        "min_ns": min(times) if times else None,
        "max_ns": max(times) if times else None,
        "digest_ok": digest_ok,
        "digest": actual_digest,
        "expected_digest": doc.expected_digest,
        "detail": detail,
        "error": error,
    }
    raw_fh.write(json.dumps(row, sort_keys=True) + "\n")
    raw_fh.flush()
    if error is not None:
        raise BenchmarkFailure(error)
    return row


def rotate(seq: list, n: int) -> list:
    if not seq:
        return []
    n %= len(seq)
    return seq[n:] + seq[:n]


def geomean(values: list[float]) -> float:
    if not values:
        raise ValueError("geomean of no values")
    if any(v <= 0 for v in values):
        raise ValueError("geomean needs positive values")
    return math.exp(sum(math.log(v) for v in values) / len(values))


def summarize(rows: list[dict[str, Any]], metric_set: str) -> dict[str, Any]:
    main_all = [r for r in rows if r["group"] == "main"]
    main = [r for r in main_all if r["set"] == metric_set]
    arms = sorted({r["arm"] for r in main})
    docs = sorted({r["file"] for r in main})
    all_docs = sorted({r["file"] for r in main_all})

    # Per arm/document: the median of the per-round medians.  The metric uses
    # only the predeclared held-out set; every synthetic shape is still
    # published in the same table.
    per_round: dict[str, dict[str, dict[int, float]]] = {}
    for row in main_all:
        per_round.setdefault(row["arm"], {}).setdefault(row["file"], {})[
            row["round"]
        ] = float(row["median_ns"])
    doc_ms: dict[str, dict[str, float]] = {}
    for arm in arms:
        doc_ms[arm] = {}
        for doc in all_docs:
            values = list(per_round.get(arm, {}).get(doc, {}).values())
            if values:
                doc_ms[arm][doc] = statistics.median(values)

    arm_geomean = {
        arm: geomean([doc_ms[arm][doc] for doc in docs if doc in doc_ms[arm]])
        for arm in arms
        if all(doc in doc_ms[arm] for doc in docs)
    }

    incumbents = [
        a for a in arm_geomean if a.startswith("incumbent:")
    ]
    best_incumbent = min(incumbents, key=arm_geomean.get) if incumbents else None
    candidate = "candidate" if "candidate" in arm_geomean else None
    ratio = None
    passes = None
    per_incumbent = {}
    if candidate and best_incumbent:
        ratio = arm_geomean[candidate] / arm_geomean[best_incumbent]
        passes = ratio <= 0.90
        for inc in incumbents:
            per_incumbent[inc] = arm_geomean[candidate] / arm_geomean[inc]

    round_ratios: dict[str, dict[int, float]] = {}
    if candidate and best_incumbent:
        for inc in incumbents:
            vals: dict[int, float] = {}
            first_doc = docs[0]
            rounds = sorted({r for r in per_round.get(candidate, {}).get(first_doc, {})})
            for rnd in rounds:
                ratios = []
                ok = True
                for doc in docs:
                    c = per_round.get(candidate, {}).get(doc, {}).get(rnd)
                    i = per_round.get(inc, {}).get(doc, {}).get(rnd)
                    if c is None or i is None:
                        ok = False
                        break
                    ratios.append(c / i)
                if ok:
                    vals[rnd] = geomean(ratios)
            round_ratios[inc] = vals

    small: dict[str, dict[str, float]] = {}
    for row in rows:
        if row["group"] != "small":
            continue
        small.setdefault(row["arm"], {}).setdefault(row["file"], []).append(
            float(row["median_ns"])
        )
    small_med = {
        arm: {doc: statistics.median(vals) for doc, vals in by_doc.items()}
        for arm, by_doc in small.items()
    }

    return {
        "metric_set": metric_set,
        "documents": docs,
        "arm_geomean_ns": arm_geomean,
        "per_document_ns": doc_ms,
        "best_incumbent": best_incumbent,
        "candidate": candidate,
        "candidate_ratio_to_best_incumbent": ratio,
        "candidate_ratio_to_each_incumbent": per_incumbent,
        "round_ratio_to_each_incumbent": round_ratios,
        "threshold": 0.90,
        "passes_threshold": passes,
        "small_message_ns": small_med,
    }


def run_session(
    corpus_dir: Path,
    manifest_path: Path,
    session: str,
    sets: tuple[str, ...] = ("bench", "heldout"),
    rounds: int = 7,
    reps: int = 15,
    small_rounds: int = 3,
    small_reps: int = 500,
    cpu: int | None = None,
    candidate_module: str | None = None,
    candidate_path: str | None = None,
    with_stdlib: bool = False,
    native_driver: Path | None = None,
    build_metadata_path: Path | None = None,
    raw_path: Path | None = None,
    summary_path: Path | None = None,
    measure_small: bool = True,
) -> dict[str, Any]:
    if rounds < 1 or reps < 1:
        raise BenchmarkFailure("rounds and reps must be positive")
    docs_by_set = load_docs(corpus_dir, manifest_path, sets + (("small",) if measure_small else ()))

    arm_specs = adapters.resolve_arm_specs(candidate_module, candidate_path, with_stdlib)
    arms: list[BenchArm] = [
        BenchArm(a.name, a.kind, lambda doc, _load=a.load: _load(doc.data), a.metadata)
        for a in arm_specs
    ]
    all_docs = [doc for name in sets for doc in docs_by_set.get(name, [])]
    arms.append(_replay_arm(all_docs + docs_by_set.get("small", [])))
    candidate_build: dict[str, Any] = {"provided": False}
    if build_metadata_path is not None:
        if not build_metadata_path.is_file():
            raise BenchmarkFailure(f"absent build metadata {build_metadata_path}")
        try:
            metadata = json.loads(build_metadata_path.read_text())
        except json.JSONDecodeError as exc:
            raise BenchmarkFailure(
                f"build metadata {build_metadata_path} is not JSON: {exc}"
            ) from None
        candidate_build = {
            "provided": True,
            "file": str(build_metadata_path),
            "sha256": adapters.file_sha256(build_metadata_path),
            "metadata": metadata,
        }
    affinity = pin_cpu(cpu)
    native_result: dict[str, Any]
    if native_driver is not None:
        native_result = native.run(
            driver=native_driver,
            corpus_dir=corpus_dir,
            manifest_path=manifest_path,
            reps=reps,
            sets=sets,
        )
    else:
        native_result = {
            "available": False,
            "reason": "no --native-driver supplied; see bench/native.py",
        }

    if raw_path is None:
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        raw_path = ROOT / "baseline" / "raw" / f"{stamp}-{session}.jsonl"
    raw_path.parent.mkdir(parents=True, exist_ok=True)
    if raw_path.exists():
        raw_path.unlink()

    main_docs = [doc for name in sets for doc in docs_by_set.get(name, [])]
    rows: list[dict[str, Any]] = []
    with raw_path.open("w", encoding="utf-8") as raw_fh:
        # Warm every arm on every document outside the clock, and establish
        # that every arm agrees before the first timed round.
        for arm in arms:
            for doc in main_docs + docs_by_set.get("small", []):
                try:
                    value = arm.fn(doc)
                except Exception as exc:  # noqa: BLE001
                    raise BenchmarkFailure(
                        f"{arm.name} cannot decode {doc.file}: "
                        f"{type(exc).__name__}: {exc}"
                    ) from exc
                if canonical_digest(value) != doc.expected_digest:
                    raise BenchmarkFailure(
                        f"{arm.name} disagrees with the manifest on {doc.file} "
                        "before timing"
                    )
        for rnd in range(rounds):
            order = rotate(arms, rnd)
            if rnd % 2:
                order = list(reversed(order))
            doc_order = rotate(main_docs, rnd)
            for arm in order:
                for doc in doc_order:
                    gc.collect()
                    rows.append(measure_document(
                        arm, doc, reps, rnd, session, "main", raw_fh
                    ))
        if measure_small and docs_by_set.get("small"):
            small_docs = docs_by_set["small"]
            for rnd in range(small_rounds):
                order = rotate(arms, rnd)
                if rnd % 2:
                    order = list(reversed(order))
                for arm in order:
                    for doc in rotate(small_docs, rnd):
                        gc.collect()
                        rows.append(measure_document(
                            arm, doc, small_reps, rnd, session, "small", raw_fh
                        ))

    arms_meta = [
        {"arm": arm.name, "kind": arm.kind, **arm.metadata} for arm in arms
    ]
    environment = env.collect(
        session=session,
        corpus_manifest=manifest_path,
        arms_metadata=arms_meta,
        affinity=affinity,
        extra={
            "candidate_build": candidate_build,
            "comparison_basis": "same-session incumbents; baseline is provenance only",
            "parameters": {
                "sets": list(sets),
                "rounds": rounds,
                "reps": reps,
                "small_rounds": small_rounds,
                "small_reps": small_reps,
                "measure_small": measure_small,
            },
            "raw_rows": {
                "file": str(raw_path),
                "rows": len(rows),
                "sha256": adapters.file_sha256(raw_path),
            },
        },
    )
    metric_set = "heldout" if "heldout" in sets else sets[0]
    summary = {
        "session": session,
        "environment": environment,
        "params": environment["parameters"],
        "raw_rows": environment["raw_rows"],
        "native": native_result,
        "candidate_build": candidate_build,
        "summary": summarize(rows, metric_set),
    }
    if summary_path is not None:
        summary_path.parent.mkdir(parents=True, exist_ok=True)
        summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return summary


def print_summary(summary: dict[str, Any]) -> None:
    s = summary["summary"]
    print(f"session {summary['session']}  raw {summary['raw_rows']['file']}")
    print(f"metric set {s['metric_set']}: {len(s['documents'])} documents")
    print("arm\tgeomean_ms")
    for arm, ns in sorted(s["arm_geomean_ns"].items(), key=lambda kv: kv[1]):
        print(f"{arm}\t{ns / 1e6:.4f}")
    if s["candidate"] and s["best_incumbent"]:
        print(
            f"candidate / best incumbent ({s['best_incumbent']}): "
            f"{s['candidate_ratio_to_best_incumbent']:.4f}  "
            f"threshold {s['threshold']:.2f}  "
            f"{'PASS' if s['passes_threshold'] else 'FAIL'}"
        )
        for inc, ratio in sorted(s["candidate_ratio_to_each_incumbent"].items()):
            print(f"candidate / {inc}: {ratio:.4f}")
    print("per-document median ms")
    for arm in sorted(s["per_document_ns"]):
        parts = [f"{Path(doc).stem}={ns / 1e6:.4f}"
                 for doc, ns in sorted(s["per_document_ns"][arm].items())]
        print(f"{arm}\t" + " ".join(parts))
    if s["small_message_ns"]:
        print("small messages median ns")
        for arm in sorted(s["small_message_ns"]):
            parts = [f"{Path(doc).stem}={ns:.0f}"
                     for doc, ns in sorted(s["small_message_ns"][arm].items())]
            print(f"{arm}\t" + " ".join(parts))
    native_result = summary.get("native", {})
    if native_result.get("available") is False:
        print(f"native traversal: unavailable ({native_result.get('reason')})")
    else:
        print("native traversal median ms")
        for row in native_result.get("rows", []):
            print(f"{row['file']}\t{row['traversal_median_ns'] / 1e6:.4f}")
