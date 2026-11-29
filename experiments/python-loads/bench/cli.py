"""Command line for the Python ``loads`` benchmark harness.

    python -m bench.cli manifest generate --out corpus --manifest manifest.tsv
    python -m bench.cli manifest verify   --out corpus --manifest manifest.tsv
    python -m bench.cli check   --corpus-dir corpus --manifest manifest.tsv \
        --candidate-module my_loads --candidate-path /path/to/built/wheel
    python -m bench.cli bench   --corpus-dir corpus --manifest manifest.tsv \
        --set all --sessions 2 --session candidate --summary-out ...
    python -m bench.cli native  --corpus-dir corpus --manifest manifest.tsv \
        --driver /path/to/native-driver
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from . import correctness, corpus, env, native

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def _sets(name: str) -> tuple[str, ...]:
    if name == "all":
        return ("bench", "heldout")
    if name == "heldout":
        return ("heldout",)
    return ("bench",)


def _verify_or_exit(corpus_dir: Path, manifest: Path, skip: bool) -> None:
    if skip:
        return
    corpus.verify(corpus_dir, manifest)


def cmd_manifest(args) -> int:
    if args.action == "generate":
        digest = corpus.generate(args.out, args.manifest, force=args.force)
        print(f"manifest sha256 {digest}")
        return 0
    rows = corpus.verify(args.out, args.manifest)
    print(f"verified {len(rows)} documents")
    return 0


def cmd_check(args) -> int:
    _verify_or_exit(args.corpus_dir, args.manifest, args.skip_corpus_verify)
    candidate = None
    if args.candidate_module:
        candidate = correctness.candidate_spec(
            args.candidate_module, args.candidate_path
        )
    if candidate is None and args.no_incumbents:
        raise SystemExit("check: no decoder selected")
    result = correctness.run(
        candidate=candidate,
        corpus_dir=args.corpus_dir,
        manifest_path=args.manifest,
        include_incumbents=not args.no_incumbents,
        leak_iterations=args.leak_iterations,
    )
    correctness.print_report(result)
    if args.json_out:
        correctness.write_report(result, args.json_out)
        print(f"report {args.json_out}")
    return 0 if result["ok"] else 1


def _derive(path: Path | None, label: str) -> Path | None:
    if path is None:
        return None
    return path.with_name(f"{path.stem}-{label}{path.suffix}")


def _child_bench_argv(args, label: str, raw: Path | None,
                      summary_out: Path | None) -> list[str]:
    argv = [
        sys.executable, "-m", "bench.cli", "bench",
        "--sessions", "1",
        "--session", label,
        "--set", args.set,
        "--rounds", str(args.rounds),
        "--reps", str(args.reps),
        "--small-rounds", str(args.small_rounds),
        "--small-reps", str(args.small_reps),
        "--corpus-dir", str(args.corpus_dir),
        "--manifest", str(args.manifest),
        "--skip-corpus-verify",
        "--paired-child",
    ]
    if args.cpu is not None:
        argv += ["--cpu", str(args.cpu)]
    if args.candidate_module:
        argv += ["--candidate-module", args.candidate_module]
    if args.candidate_path:
        argv += ["--candidate-path", args.candidate_path]
    if args.with_stdlib:
        argv.append("--with-stdlib")
    if args.native_driver:
        argv += ["--native-driver", str(args.native_driver)]
    if args.build_metadata:
        argv += ["--build-metadata", str(args.build_metadata)]
    if args.no_small:
        argv.append("--no-small")
    if raw is not None:
        argv += ["--raw", str(raw)]
    if summary_out is not None:
        argv += ["--summary-out", str(summary_out)]
    return argv


NOISE_GATE = 1.02


def _build_attested(summary: dict[str, Any]) -> bool:
    record = summary.get("candidate_build") or {}
    if not record.get("provided"):
        return False
    metadata = record.get("metadata") or {}
    mode = str(metadata.get("mode", "")).lower()
    counters = metadata.get("counters")
    disabled = counters is False or str(counters).lower() in (
        "disabled", "off", "none", "false", "0"
    )
    return mode == "release" and disabled


def _noise(summaries: list[dict[str, Any]]) -> dict[str, Any]:
    first = summaries[0]["summary"]
    docs = list(first["documents"])
    incumbent_arms = sorted({
        arm
        for summary in summaries
        for arm in summary["summary"]["arm_geomean_ns"]
        if arm.startswith("incumbent:")
    })
    geomean_spread: dict[str, float] = {}
    for arm in incumbent_arms:
        values = [
            summary["summary"]["arm_geomean_ns"][arm]
            for summary in summaries
            if arm in summary["summary"]["arm_geomean_ns"]
        ]
        if len(values) == len(summaries) and min(values) > 0:
            geomean_spread[arm] = max(values) / min(values)

    fixed: dict[str, dict[str, float]] = {}
    for doc in docs:
        per_arm: dict[str, float] = {}
        for arm in incumbent_arms:
            values = [
                summary["summary"]["per_document_ns"].get(arm, {}).get(doc)
                for summary in summaries
            ]
            if all(v is not None and v > 0 for v in values):
                per_arm[arm] = max(values) / min(values)
        fixed[doc] = per_arm

    max_fixed = max(
        (ratio for per_arm in fixed.values() for ratio in per_arm.values()),
        default=None,
    )
    max_geomean = max(geomean_spread.values(), default=None)
    # The threshold is an aggregate effect, so the adjudication gate is the
    # incumbent's own held-out geomean across sessions.  Per-document spread
    # is reported; a single small document can move more than the aggregate
    # without making a 10% aggregate effect unreadable.
    adjudicable = max_geomean is not None and max_geomean <= NOISE_GATE
    return {
        "incumbent_geomean_session_spread": geomean_spread,
        "fixed_document_session_spread": fixed,
        "max_incumbent_geomean_spread": max_geomean,
        "max_fixed_document_spread": max_fixed,
        "gate": NOISE_GATE,
        "adjudicable": adjudicable,
        "basis": "same arm, two sessions; geomean over the predeclared "
                 "held-out documents and each document separately",
    }


def _combine(summaries: list[dict[str, Any]]) -> dict[str, Any]:
    hosts = {
        (
            summary["environment"]["host"]["hostname"],
            summary["environment"]["host"]["cpu"],
            summary["environment"]["host"]["machine"],
        )
        for summary in summaries
    }
    if len(hosts) != 1:
        raise SystemExit(
            f"bench: sessions ran on different hosts: {sorted(hosts)!r}; "
            "a pair must be measured on one host"
        )
    manifests = {
        summary["environment"]["corpus_manifest"]["sha256"]
        for summary in summaries
    }
    if len(manifests) != 1:
        raise SystemExit("bench: sessions used different corpus manifests")
    sources = {
        tuple((row["file"], row["sha256"])
              for row in summary["environment"]["sources"])
        for summary in summaries
    }
    if len(sources) != 1:
        raise SystemExit("bench: sessions used different harness sources")

    arms = sorted({
        arm
        for summary in summaries
        for arm in summary["summary"]["arm_geomean_ns"]
    })
    spread: dict[str, float] = {}
    for arm in arms:
        values = [
            summary["summary"]["arm_geomean_ns"][arm]
            for summary in summaries
            if arm in summary["summary"]["arm_geomean_ns"]
        ]
        if len(values) == len(summaries) and min(values) > 0:
            spread[arm] = max(values) / min(values)
    candidates = [s for s in summaries if s["summary"]["candidate"]]
    passes = [s["summary"]["passes_threshold"] for s in candidates]
    ratios = [
        s["summary"]["candidate_ratio_to_best_incumbent"]
        for s in candidates
    ]
    ratio_spread = None
    if ratios and min(ratios) > 0:
        ratio_spread = max(ratios) / min(ratios)
    noise = _noise(summaries)
    build_attested = bool(candidates) and all(
        _build_attested(s) for s in candidates
    )
    if not candidates:
        adjudication = "no-candidate"
        passes_all = None
    elif not noise["adjudicable"]:
        adjudication = "inconclusive-by-measurement"
        passes_all = None
    elif not build_attested:
        adjudication = "candidate-build-not-attested"
        passes_all = None
    elif all(passes):
        adjudication = "pass"
        passes_all = True
    else:
        adjudication = "fail"
        passes_all = False
    return {
        "experiment": "python-loads benchmark",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "base_commit": summaries[0]["environment"]["git"]["head"]
        if summaries else None,
        "host": summaries[0]["environment"]["host"] if summaries else None,
        "comparison_basis": (
            "incumbents and candidate measured in the same session on the "
            "same host, one core, rotating arm order; the recorded baseline "
            "is provenance only and is never a denominator"
        ),
        "threshold": {
            "value": 0.90,
            "definition": (
                "candidate geometric-mean elapsed time over the predeclared "
                "held-out documents is at most 0.90 times the best single "
                "incumbent's, in every session"
            ),
            "candidate_present": bool(candidates),
            "passes_each_session": passes,
            "passes_all_sessions": passes_all,
            "adjudication": adjudication,
            "candidate_ratios": ratios,
            "candidate_ratio_spread": ratio_spread,
            "build_attested": build_attested,
        },
        "noise": noise,
        "reproducibility": {
            "session_arm_geomean_ns": {
                arm: [
                    s["summary"]["arm_geomean_ns"].get(arm) for s in summaries
                ]
                for arm in arms
            },
            "max_over_min_geomean": spread,
        },
        "sessions": summaries,
    }


def cmd_bench(args) -> int:
    corpus_dir: Path = args.corpus_dir
    manifest: Path = args.manifest
    _verify_or_exit(corpus_dir, manifest, args.skip_corpus_verify)
    sets = _sets(args.set)

    if (args.candidate_module and args.sessions < 2
            and not args.paired_child):
        raise SystemExit(
            "bench: a candidate comparison requires --sessions >= 2; "
            "incumbents are re-measured in the candidate's own sessions"
        )

    if args.sessions == 1:
        from .benchrun import print_summary, run_session

        summary = run_session(
            corpus_dir=corpus_dir,
            manifest_path=manifest,
            session=args.session,
            sets=sets,
            rounds=args.rounds,
            reps=args.reps,
            small_rounds=args.small_rounds,
            small_reps=args.small_reps,
            cpu=args.cpu,
            candidate_module=args.candidate_module,
            candidate_path=args.candidate_path,
            with_stdlib=args.with_stdlib,
            native_driver=args.native_driver,
            build_metadata_path=args.build_metadata,
            raw_path=args.raw,
            summary_path=args.summary_out,
            measure_small=not args.no_small,
        )
        print_summary(summary)
        if args.summary_out:
            print(f"summary {args.summary_out}")
        return 0

    if args.summary_out is None:
        raise SystemExit("bench: --sessions > 1 requires --summary-out")
    summaries = []
    for index in range(args.sessions):
        label = f"{args.session}-s{index + 1}"
        raw = _derive(args.raw, label)
        summary_out = _derive(args.summary_out, label)
        argv = _child_bench_argv(args, label, raw, summary_out)
        proc = subprocess.run(argv, cwd=ROOT)
        if proc.returncode != 0:
            raise SystemExit(f"bench: session {label} failed")
        summaries.append(json.loads(summary_out.read_text()))
    combined = _combine(summaries)
    if args.combined_out:
        args.combined_out.parent.mkdir(parents=True, exist_ok=True)
        args.combined_out.write_text(
            json.dumps(combined, indent=2, sort_keys=True) + "\n"
        )
        print(f"combined {args.combined_out}")
    print(json.dumps({
        "threshold": combined["threshold"],
        "reproducibility": combined["reproducibility"],
    }, indent=2, sort_keys=True))
    threshold = combined["threshold"]
    adjudication = threshold["adjudication"]
    if adjudication in ("pass", "no-candidate"):
        return 0
    if adjudication == "fail":
        return 1
    return 2
    return 0


def cmd_native(args) -> int:
    driver = args.driver
    if driver is None or not driver.is_file():
        unavailable = {
            "available": False,
            "reason": "no native driver supplied; the producer owns it "
                      "(see bench/native.py for the contract)",
            "driver": str(driver) if driver else None,
            "base_commit": env._git("rev-parse", "HEAD"),
        }
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(
                json.dumps(unavailable, indent=2, sort_keys=True) + "\n"
            )
        print(json.dumps(unavailable, indent=2))
        return 0
    result = native.run(
        driver=driver,
        corpus_dir=args.corpus_dir,
        manifest_path=args.manifest,
        reps=args.reps,
        sets=_sets(args.set),
    )
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for row in result["rows"]:
        print(
            f"{row['file']}\t{row['traversal_median_ns']} ns\t"
            f"records {row['records']}"
        )
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="bench.cli", description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    manifest = sub.add_parser("manifest", help="generate or verify the corpus")
    manifest.add_argument("action", choices=("generate", "verify"))
    manifest.add_argument("--out", type=Path, required=True)
    manifest.add_argument("--manifest", type=Path, required=True)
    manifest.add_argument("--force", action="store_true")
    manifest.set_defaults(func=cmd_manifest)

    check = sub.add_parser("check", help="run correctness cases")
    check.add_argument("--corpus-dir", type=Path, default=ROOT / "corpus")
    check.add_argument("--manifest", type=Path, default=ROOT / "manifest.tsv")
    check.add_argument("--candidate-module")
    check.add_argument("--candidate-path")
    check.add_argument("--no-incumbents", action="store_true")
    check.add_argument("--leak-iterations", type=int, default=0)
    check.add_argument("--json-out", type=Path)
    check.add_argument("--skip-corpus-verify", action="store_true")
    check.set_defaults(func=cmd_check)

    bench = sub.add_parser("bench", help="run the paired benchmark")
    bench.add_argument("--corpus-dir", type=Path, default=ROOT / "corpus")
    bench.add_argument("--manifest", type=Path, default=ROOT / "manifest.tsv")
    bench.add_argument("--set", choices=("bench", "heldout", "all"), default="heldout")
    bench.add_argument("--rounds", type=int, default=7)
    bench.add_argument("--reps", type=int, default=15)
    bench.add_argument("--small-rounds", type=int, default=3)
    bench.add_argument("--small-reps", type=int, default=500)
    bench.add_argument("--cpu", type=int, default=None)
    bench.add_argument("--candidate-module")
    bench.add_argument("--candidate-path")
    bench.add_argument("--with-stdlib", action="store_true")
    bench.add_argument("--native-driver", type=Path)
    bench.add_argument("--build-metadata", type=Path)
    bench.add_argument("--no-small", action="store_true")
    bench.add_argument("--session", default="session")
    bench.add_argument("--sessions", type=int, default=1)
    bench.add_argument("--raw", type=Path)
    bench.add_argument("--summary-out", type=Path)
    bench.add_argument("--combined-out", type=Path)
    bench.add_argument("--skip-corpus-verify", action="store_true")
    bench.add_argument("--paired-child", action="store_true",
                       help=argparse.SUPPRESS)
    bench.set_defaults(func=cmd_bench)

    nat = sub.add_parser("native", help="time a native traversal driver")
    nat.add_argument("--corpus-dir", type=Path, default=ROOT / "corpus")
    nat.add_argument("--manifest", type=Path, default=ROOT / "manifest.tsv")
    nat.add_argument("--driver", type=Path)
    nat.add_argument("--set", choices=("bench", "heldout", "all"), default="all")
    nat.add_argument("--reps", type=int, default=15)
    nat.add_argument("--json-out", type=Path)
    nat.set_defaults(func=cmd_native)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
