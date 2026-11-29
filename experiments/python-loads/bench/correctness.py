"""Type-sensitive correctness runner.

A value case passes only when the child's type-strict digest equals the
expected digest.  A rejection case passes only when the decoder raised.  A
child that crashes, aborts or times out is a failure, including for malformed
input after a partially built container.

Incumbents run the universal cases.  Cases that depend on the declared integer
or depth policy run against the candidate only; the incumbents' differing edge
answers are not silently accepted as the reference.
"""

from __future__ import annotations

import base64
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

from . import cases as case_module
from .canonical import canonical_digest
from .corpus import read_manifest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def run_child(request: dict[str, Any], timeout: float = 30.0) -> dict[str, Any]:
    try:
        proc = subprocess.run(
            [sys.executable, "-m", "bench.case_runner"],
            cwd=ROOT,
            input=json.dumps(request).encode(),
            capture_output=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        return {
            "status": "timeout",
            "returncode": None,
            "stderr": f"timeout after {exc.timeout}s",
        }
    if proc.returncode != 0:
        return {
            "status": "crash",
            "returncode": proc.returncode,
            "stderr": proc.stderr.decode("utf-8", "replace")[-800:],
        }
    lines = proc.stdout.decode("utf-8", "replace").strip().splitlines()
    if not lines:
        return {"status": "crash", "returncode": 0, "stderr": "empty stdout"}
    try:
        return json.loads(lines[-1])
    except json.JSONDecodeError:
        return {
            "status": "crash",
            "returncode": 0,
            "stderr": "unparseable stdout: " + lines[-1][:200],
        }


def _spec(kind: str, module: str, path: str | None = None) -> dict[str, Any]:
    return {"kind": kind, "module": module, "path": path}


def incumbent_specs() -> list[dict[str, Any]]:
    return [
        _spec("incumbent", "orjson"),
        _spec("incumbent", "msgspec"),
        _spec("incumbent", "yjson"),
    ]


def candidate_spec(module: str, path: str | None) -> dict[str, Any]:
    return _spec("candidate", module, path)


def _label(spec: dict[str, Any]) -> str:
    if spec["kind"] == "candidate":
        return f"candidate:{spec['module']}"
    return f"incumbent:{spec['module']}"


def _run_cases(
    spec: dict[str, Any],
    policy: case_module.Policy,
    universal_only: bool,
) -> list[dict[str, Any]]:
    built = case_module.build(policy)
    selected = built.universal() if universal_only else built.cases
    rows: list[dict[str, Any]] = []
    for case in selected:
        expected = None
        expected_desc = ""
        if not case.reject:
            expected = canonical_digest(case.expect)
            expected_desc = case.expected_desc or type(case.expect).__name__
        request = {
            "spec": spec,
            "data": base64.b64encode(case.data).decode("ascii"),
        }
        observed = run_child(request)
        status = observed.get("status")
        ok = False
        actual = ""
        if case.reject:
            ok = status == "reject"
            actual = f"{status}:{observed.get('error', '')}"
        else:
            ok = status == "value" and observed.get("digest") == expected
            actual = f"{status}:{observed.get('digest', observed.get('error', ''))}"
        rows.append({
            "decoder": _label(spec),
            "case": case.id,
            "tags": list(case.tags),
            "universal": case.universal,
            "expected": "reject" if case.reject else expected_desc,
            "actual": actual,
            "ok": ok,
            "note": case.note,
        })
    return rows


def _run_corpus(
    spec: dict[str, Any],
    corpus_dir: Path,
    manifest_path: Path,
    sets: tuple[str, ...] = ("heldout", "small"),
) -> list[dict[str, Any]]:
    rows = []
    for row in read_manifest(manifest_path):
        if row["set"] not in sets:
            continue
        path = corpus_dir / row["file"]
        data = path.read_bytes()
        request = {
            "spec": spec,
            "data": base64.b64encode(data).decode("ascii"),
        }
        observed = run_child(request)
        ok = (
            observed.get("status") == "value"
            and observed.get("digest") == row["value_sha256"]
        )
        rows.append({
            "decoder": _label(spec),
            "case": f"corpus:{row['file']}",
            "tags": ["corpus", row["set"], row["shape"]],
            "universal": True,
            "expected": row["value_sha256"],
            "actual": f"{observed.get('status')}:"
                      f"{observed.get('digest', observed.get('error', ''))}",
            "ok": ok,
            "note": "",
        })
    return rows


def leak_stress(
    spec: dict[str, Any],
    corpus_dir: Path,
    manifest_path: Path,
    iterations: int = 200,
) -> dict[str, Any]:
    malformed = [
        c for c in case_module.build().cases if c.reject
    ][:20]
    payload = [base64.b64encode(c.data).decode("ascii") for c in malformed]
    request = {
        "spec": spec,
        "mode": "leak",
        "data": payload,
        "iterations": iterations,
    }
    return run_child(request, timeout=120.0)


def run(
    candidate: dict[str, Any] | None,
    corpus_dir: Path,
    manifest_path: Path,
    include_incumbents: bool = True,
    leak_iterations: int = 0,
) -> dict[str, Any]:
    policy = case_module.EXACT
    arms: list[dict[str, Any]] = []
    if candidate is not None:
        candidate_rows = _run_cases(candidate, policy, universal_only=False)
        candidate_rows += _run_corpus(candidate, corpus_dir, manifest_path)
        arms.append({
            "decoder": _label(candidate),
            "spec": candidate,
            "rows": candidate_rows,
            "failures": [r for r in candidate_rows if not r["ok"]],
        })
    if include_incumbents:
        for spec in incumbent_specs():
            rows = _run_cases(spec, policy, universal_only=True)
            rows += _run_corpus(spec, corpus_dir, manifest_path)
            arms.append({
                "decoder": _label(spec),
                "spec": spec,
                "rows": rows,
                "failures": [r for r in rows if not r["ok"]],
            })
    result: dict[str, Any] = {
        "policy": policy.__dict__,
        "arms": arms,
        "ok": all(not arm["failures"] for arm in arms),
    }
    if candidate is not None and leak_iterations:
        result["leak"] = leak_stress(
            candidate, corpus_dir, manifest_path, leak_iterations
        )
    return result


def print_report(result: dict[str, Any]) -> None:
    print(f"policy {result['policy']}")
    for arm in result["arms"]:
        failures = arm["failures"]
        print(f"{arm['decoder']}: {len(arm['rows'])} checks, "
              f"{len(failures)} failure(s)")
        for row in failures:
            print(
                f"  FAIL {row['case']} [{','.join(row['tags'])}] "
                f"expected={row['expected']} actual={row['actual']}"
                + (f" note={row['note']}" if row["note"] else "")
            )
    if "leak" in result:
        leak = result["leak"]
        if leak.get("status") == "leak":
            delta = leak["rss_after_kib"] - leak["rss_before_kib"]
            print(f"leak stress: rss {leak['rss_before_kib']} -> "
                  f"{leak['rss_after_kib']} KiB (delta {delta:+d} KiB over "
                  f"{leak['iterations']} rounds); diagnostic only")
        else:
            print(f"leak stress did not run: {leak}")


def write_report(result: dict[str, Any], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
