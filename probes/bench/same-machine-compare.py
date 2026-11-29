#!/usr/bin/env python3
"""Same-machine, same-bytes comparison of the shipped Lean entry with the
pinned Python incumbents.

One host, one process, one corpus.  Every document is read once and handed to
each arm as the same bytes: the Python arms decode the file's bytes in this
process, and the Lean arm is a child process that loaded the same path and
records the FNV-1a digest of what it read, which this driver checks against its
own digest of the file.

Arms alternate inside every round: the arm order rotates per round (and
reverses on alternate rounds), and the document order rotates too.  Each arm is
warmed once per document per round, then `--reps` calls are timed.  Timing
values are monotonic nanoseconds from the same clock domain on both sides:
`time.perf_counter_ns` for the Python arms and `IO.monoNanosNow` for the Lean
arm.  The Lean arm's reply carries its own per-call times, so its region is the
parse call plus the force and nothing else.

The observation difference is not hidden: the Lean tape arm returns a token
tape and the Lean decode arm is that tape decoded to `Value`; the Python arms
return language values.  Per-document medians are reported for every arm and
the two Lean rows are separate.
"""

from __future__ import annotations

import argparse
import csv
import gc
import hashlib
import importlib.util
import json
import math
import os
import platform
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

FNV_OFFSET = 14695981039346656037
FNV_PRIME = 1099511628211
MASK64 = (1 << 64) - 1
INT_COLUMNS = {"target_bytes", "bytes", "records", "max_depth", "ensure_ascii"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def fnv1a(data: bytes) -> int:
    h = FNV_OFFSET
    for b in data:
        h = ((h ^ b) * FNV_PRIME) & MASK64
    return h


def read_manifest(path: Path) -> list[dict]:
    with path.open(newline="") as fh:
        reader = csv.DictReader(fh, delimiter="\t")
        rows = []
        for row in reader:
            rows.append({
                k: (int(v) if k in INT_COLUMNS else v) for k, v in row.items()
            })
    return rows


def load_canonical(path: Path):
    spec = importlib.util.spec_from_file_location("smc_canonical", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.canonical_digest


# -- the Lean child -----------------------------------------------------------


class LeanProcess:
    def __init__(self, exe: Path, cpu: int, stderr_path: Path):
        self.stderr = stderr_path.open("w")
        # The Python arms may need a library directory on LD_LIBRARY_PATH (the
        # yjson extension links libstdc++).  The Lean binary has its own
        # runtime path and must not inherit that directory: an older
        # libstdc++ there does not satisfy it.
        child_env = {k: v for k, v in os.environ.items() if k != "LD_LIBRARY_PATH"}
        self.p = subprocess.Popen(
            ["taskset", "-c", str(cpu), str(exe)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self.stderr,
            text=True,
            bufsize=1,
            env=child_env,
        )

    def command(self, line: str) -> str:
        assert self.p.stdin is not None and self.p.stdout is not None
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        reply = self.p.stdout.readline()
        if reply == "":
            raise RuntimeError(f"lean process closed after {line!r}")
        reply = reply.rstrip("\n")
        if reply.startswith("ERR"):
            raise RuntimeError(f"lean refused {line!r}: {reply}")
        return reply

    def load(self, index: int, path: Path) -> tuple[int, int]:
        reply = self.command(f"load {index} {path}")
        parts = reply.split()
        if parts[0] != "OK" or int(parts[1]) != index:
            raise RuntimeError(f"unexpected load reply {reply!r}")
        return int(parts[2]), int(parts[3], 16)

    def rep(self, index: int, arm: str, reps: int) -> tuple[list[int], int]:
        reply = self.command(f"rep {index} {arm} {reps}")
        parts = reply.split()
        if parts[0] != "NS" or int(parts[1]) != index or parts[2] != arm:
            raise RuntimeError(f"unexpected rep reply {reply[:80]!r}")
        times = [int(x) for x in parts[3:-1]]
        return times, int(parts[-1])

    def render(self, index: int) -> str:
        reply = self.command(f"render {index}")
        if not reply.startswith("VAL "):
            raise RuntimeError(f"unexpected render reply {reply[:80]!r}")
        return reply[4:]

    def close(self) -> None:
        try:
            self.command("quit")
        except Exception:
            pass
        try:
            assert self.p.stdin is not None
            self.p.stdin.close()
        except Exception:
            pass
        self.p.wait(timeout=60)
        self.stderr.close()


# -- reading Lean's rendering back into a Python value ------------------------


class NotARendering(ValueError):
    pass


def _lexeme_value(lex: bytes):
    text = lex.decode("ascii")
    if "." in text or "e" in text or "E" in text:
        return float(text)
    return int(text)


class RenderingReader:
    """Read `LeanLLVM.JSON.Render.renderValue`'s output.

    `null`, `true`, `false`; `#` + hexadecimal lexeme bytes for a number (the
    lexeme decides int vs float by the same rule the corpus policy uses);
    `"` + space-separated decimal code points + `"` for a string; `[a,b]` and
    `{"k":v}` for containers.  It is unambiguous by construction, which is why
    the oracle format needed no escaping.
    """

    def __init__(self, text: str):
        self.text = text
        self.i = 0

    def parse(self):
        value = self.value()
        if self.i != len(self.text):
            raise NotARendering(f"trailing text at {self.i}")
        return value

    def value(self):
        text, i = self.text, self.i
        if i >= len(text):
            raise NotARendering("end of rendering")
        if text.startswith("null", i):
            self.i = i + 4
            return None
        if text.startswith("true", i):
            self.i = i + 4
            return True
        if text.startswith("false", i):
            self.i = i + 5
            return False
        c = text[i]
        if c == "#":
            j = i + 1
            k = j
            while k < len(text) and text[k] in "0123456789abcdef":
                k += 1
            self.i = k
            return _lexeme_value(bytes.fromhex(text[j:k]))
        if c == '"':
            j = i + 1
            k = j
            while k < len(text) and text[k] != '"':
                k += 1
            body = text[j:k]
            self.i = k + 1
            cps = [int(x) for x in body.split()] if body else []
            return "".join(chr(cp) for cp in cps)
        if c == "[":
            self.i = i + 1
            out = []
            if self.text[self.i] == "]":
                self.i += 1
                return out
            while True:
                out.append(self.value())
                ch = self.text[self.i]
                if ch == ",":
                    self.i += 1
                    continue
                if ch == "]":
                    self.i += 1
                    return out
                raise NotARendering(f"expected , or ] at {self.i}")
        if c == "{":
            self.i = i + 1
            out = {}
            if self.text[self.i] == "}":
                self.i += 1
                return out
            while True:
                key = self.value()
                if self.text[self.i] != ":":
                    raise NotARendering(f"expected : at {self.i}")
                self.i += 1
                out[key] = self.value()
                ch = self.text[self.i]
                if ch == ",":
                    self.i += 1
                    continue
                if ch == "}":
                    self.i += 1
                    return out
                raise NotARendering(f"expected , or }} at {self.i}")
        raise NotARendering(f"unexpected {c!r} at {self.i}")


# -- statistics ---------------------------------------------------------------


def describe(samples: list[int]) -> dict:
    xs = sorted(samples)
    def quantile(p: int) -> int:
        return xs[min(len(xs) - 1, (p * (len(xs) - 1)) // 100)]
    return {
        "n": len(xs),
        "median_ns": quantile(50),
        "p25_ns": quantile(25),
        "p75_ns": quantile(75),
        "min_ns": xs[0],
        "max_ns": xs[-1],
        "spread_ns": xs[-1] - xs[0],
        "mean_ns": int(round(statistics.fmean(xs))),
        "stdev_ns": int(round(statistics.pstdev(xs))) if len(xs) > 1 else 0,
    }


def geomean(values: list[float]) -> float:
    return math.exp(sum(math.log(v) for v in values) / len(values))


def rotate(seq: list, by: int) -> list:
    if not seq:
        return seq
    by %= len(seq)
    return seq[by:] + seq[:by]


# -- driver -------------------------------------------------------------------


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--lean-bin", required=True)
    ap.add_argument("--canonical-py", required=True)
    ap.add_argument("--wheels-dir", default=None)
    ap.add_argument("--cpu", type=int, default=0)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--reps", type=int, default=9)
    ap.add_argument("--raw", required=True)
    ap.add_argument("--summary", required=True)
    ap.add_argument("--label", default="same-machine")
    args = ap.parse_args()

    corpus_dir = Path(args.corpus)
    manifest_path = Path(args.manifest)
    lean_bin = Path(args.lean_bin)
    raw_path = Path(args.raw)
    summary_path = Path(args.summary)

    canonical_digest = load_canonical(Path(args.canonical_py))

    before_affinity = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {args.cpu})
    after_affinity = sorted(os.sched_getaffinity(0))
    if after_affinity != [args.cpu]:
        raise SystemExit(f"affinity is {after_affinity}, expected [{args.cpu}]")

    load_before = os.getloadavg()

    rows = read_manifest(manifest_path)
    documents: list[dict] = []
    for row in rows:
        path = corpus_dir / row["file"]
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if len(data) != row["bytes"]:
            raise SystemExit(f"{row['file']}: {len(data)} bytes, manifest says {row['bytes']}")
        if digest != row["sha256"]:
            raise SystemExit(f"{row['file']}: sha256 {digest}, manifest says {row['sha256']}")
        documents.append({"row": row, "path": path, "data": data})

    lean = LeanProcess(lean_bin, args.cpu, raw_path.with_suffix(".lean-stderr.log"))
    doc_checks = []
    for i, doc in enumerate(documents):
        length, fnv = lean.load(i, doc["path"])
        local_fnv = fnv1a(doc["data"])
        ok = length == len(doc["data"]) and fnv == local_fnv
        doc_checks.append({
            "file": doc["row"]["file"],
            "bytes": len(doc["data"]),
            "lean_bytes": length,
            "fnv64": f"{fnv:016x}",
            "driver_fnv64": f"{local_fnv:016x}",
            "same_bytes": ok,
        })
        if not ok:
            raise SystemExit(f"{doc['row']['file']}: Lean read different bytes ({length} vs {len(doc['data'])})")

    python_arms: list[tuple[str, object]] = []
    for name, loader in (
        ("orjson", lambda: __import__("orjson").loads),
        ("msgspec", lambda: __import__("msgspec").json.decode),
        ("yjson", lambda: __import__("yjson").loads),
    ):
        try:
            python_arms.append((name, loader()))
        except Exception as exc:  # noqa: BLE001 - report the reason, keep the rest
            doc_checks.append({"arm": name, "available": False, "error": f"{type(exc).__name__}: {exc}"})

    lean_arms = [("lean-tape", "tape"), ("lean-decode", "decode")]
    arm_names = [name for name, _ in lean_arms] + [name for name, _ in python_arms]
    dispatch: dict[str, tuple[str, object]] = {}
    for name, sub in lean_arms:
        dispatch[name] = ("lean", sub)
    for name, fn in python_arms:
        dispatch[name] = ("python", fn)

    def time_python(fn, data: bytes, reps: int) -> list[int]:
        # Same shape as the experiment harness's timed_block: one warmup, then
        # the call bracketed by two clock reads, with the previous value
        # released when the result is stored.
        fn(data)
        out = []
        value = None
        clock = time.perf_counter_ns
        for _ in range(reps):
            t0 = clock()
            value = fn(data)
            t1 = clock()
            out.append(t1 - t0)
        return out

    raw_rows = []
    raw_path.parent.mkdir(parents=True, exist_ok=True)
    started = datetime.now(timezone.utc)
    with raw_path.open("w") as raw:
        raw.write(json.dumps({
            "kind": "session",
            "label": args.label,
            "started_utc": started.isoformat(),
            "rounds": args.rounds,
            "reps": args.reps,
            "cpu": args.cpu,
            "arms": arm_names,
            "documents": [d["row"]["file"] for d in documents],
            "manifest_sha256": sha256_file(manifest_path),
            "lean_bin_sha256": sha256_file(lean_bin),
            "interpreter": sys.version,
        }) + "\n")
        raw.flush()
        for rnd in range(args.rounds):
            order = rotate(arm_names, rnd)
            if rnd % 2 == 1:
                order = list(reversed(order))
            doc_order = rotate(list(range(len(documents))), rnd)
            for di in doc_order:
                doc = documents[di]
                for name in order:
                    gc.collect()
                    kind, target = dispatch[name]
                    if kind == "lean":
                        times, force = lean.rep(di, target, args.reps)
                        force_value = force
                    else:
                        times = time_python(target, doc["data"], args.reps)
                        force_value = 0
                    for rep, ns in enumerate(times):
                        row = {
                            "kind": "row",
                            "round": rnd,
                            "document": doc["row"]["file"],
                            "set": doc["row"]["set"],
                            "arm": name,
                            "rep": rep,
                            "ns": ns,
                            "force": force_value,
                        }
                        raw.write(json.dumps(row) + "\n")
                        raw_rows.append(row)
                    raw.flush()
    finished = datetime.now(timezone.utc)
    load_after = os.getloadavg()

    # Verification outside every timed region.
    checks = []
    for i, doc in enumerate(documents):
        expected = doc["row"]["value_sha256"]
        for name, fn in python_arms:
            try:
                got = canonical_digest(fn(doc["data"]))
                checks.append({"file": doc["row"]["file"], "arm": name,
                               "value_sha256": got, "expected": expected,
                               "ok": got == expected})
            except Exception as exc:  # noqa: BLE001
                checks.append({"file": doc["row"]["file"], "arm": name,
                               "ok": False, "error": f"{type(exc).__name__}: {exc}"})
        text = lean.render(i)
        try:
            got = canonical_digest(RenderingReader(text).parse())
            checks.append({"file": doc["row"]["file"], "arm": "lean-decode",
                           "value_sha256": got, "expected": expected,
                           "ok": got == expected})
        except Exception as exc:  # noqa: BLE001
            checks.append({"file": doc["row"]["file"], "arm": "lean-decode",
                           "ok": False, "error": f"{type(exc).__name__}: {exc}",
                           "rendering_head": text[:160]})
    lean.close()

    # Per-document, per-arm statistics.
    per_document: dict[str, dict[str, dict]] = {}
    per_round: dict[str, dict[str, dict]] = {}
    for doc in documents:
        name = doc["row"]["file"]
        per_document[name] = {}
        per_round[name] = {}
        for arm in arm_names:
            samples = [r["ns"] for r in raw_rows if r["document"] == name and r["arm"] == arm]
            if samples:
                per_document[name][arm] = describe(samples)
            round_samples = {}
            for rnd in range(args.rounds):
                rs = [r["ns"] for r in raw_rows
                      if r["document"] == name and r["arm"] == arm and r["round"] == rnd]
                if rs:
                    round_samples[str(rnd)] = describe(rs)["median_ns"]
            if round_samples:
                per_round[name][arm] = round_samples
                per_document[name][arm]["median_of_round_medians_ns"] = int(
                    statistics.median(list(round_samples.values()))
                )

    def aggregate(doc_set: str) -> dict:
        subset = [d["row"]["file"] for d in documents if d["row"]["set"] == doc_set]
        out = {}
        for arm in arm_names:
            medians = [per_document[f][arm]["median_of_round_medians_ns"]
                       for f in subset if arm in per_document[f]]
            if len(medians) == len(subset) and medians:
                out[arm] = {
                    "documents": subset,
                    "geomean_ns": geomean([float(m) for m in medians]),
                    "sum_median_ns": sum(medians),
                }
        if "lean-tape" in out and "yjson" in out:
            out["ratio_lean_tape_over_yjson"] = out["lean-tape"]["geomean_ns"] / out["yjson"]["geomean_ns"]
        if "lean-decode" in out and "yjson" in out:
            out["ratio_lean_decode_over_yjson"] = out["lean-decode"]["geomean_ns"] / out["yjson"]["geomean_ns"]
        if "lean-tape" in out and "lean-decode" in out:
            out["ratio_lean_decode_over_tape"] = out["lean-decode"]["geomean_ns"] / out["lean-tape"]["geomean_ns"]
        return out

    governor = None
    for candidate in ("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor",
                      f"/sys/devices/system/cpu/cpu{args.cpu}/cpufreq/scaling_governor"):
        try:
            governor = Path(candidate).read_text().strip()
            break
        except OSError:
            continue

    cpu_model = None
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass

    wheels = []
    if args.wheels_dir:
        for path in sorted(Path(args.wheels_dir).glob("*.whl")):
            wheels.append({"file": path.name, "sha256": sha256_file(path)})

    summary = {
        "label": args.label,
        "started_utc": started.isoformat(),
        "finished_utc": finished.isoformat(),
        "host": {
            "cpu_model": cpu_model,
            "logical_cpus": os.cpu_count(),
            "kernel": platform.release(),
            "governor": governor,
            "affinity_before": before_affinity,
            "affinity_after": after_affinity,
            "pinned_cpu": args.cpu,
            "loadavg_before": list(load_before),
            "loadavg_after": list(load_after),
            "platform": platform.platform(),
            "machine": platform.machine(),
        },
        "interpreter": {
            "executable": sys.executable,
            "executable_sha256": sha256_file(Path(sys.executable).resolve()),
            "version": sys.version,
            "version_info": list(sys.version_info[:3]),
            "implementation": platform.python_implementation(),
            "prefix": sys.prefix,
            "gc_enabled": gc.isenabled(),
        },
        "lean": {
            "binary": str(lean_bin),
            "sha256": sha256_file(lean_bin),
            "bytes": lean_bin.stat().st_size,
            "source_revision": "origin/main 071fac6210bc67ac752889096db5fe7c5b124a1f",
            "entry": "parseBytes Limits.default",
        },
        "corpus": {
            "manifest": str(manifest_path),
            "manifest_sha256": sha256_file(manifest_path),
            "documents": len(documents),
            "bytes": sum(len(d["data"]) for d in documents),
        },
        "wheels": wheels,
        "protocol": {
            "rounds": args.rounds,
            "reps": args.reps,
            "warmup": "one call per arm/document/round, inside the batch",
            "arm_order": "rotation by round index, reversed on odd rounds",
            "document_order": "rotation by round index",
            "lockstep": "arms alternate batch by batch within a round",
            "reduction": "per-document median of the per-round medians, as benchrun.py does",
            "gc": "gc.collect() before every arm/document batch",
        },
        "documents": [
            {k: d["row"][k] for k in ("file", "set", "shape", "bytes", "sha256", "value_sha256")}
            for d in documents
        ],
        "per_document": per_document,
        "per_round_median_ns": per_round,
        "aggregates": {
            "heldout": aggregate("heldout"),
            "bench": aggregate("bench"),
        },
        "checks": {
            "lean_same_bytes": doc_checks,
            "value_digests": checks,
            "all_ok": all(c.get("ok", True) for c in checks)
                    and all(d.get("same_bytes", True) for d in doc_checks),
        },
    }
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")

    # Human-readable table.
    print(f"host: {cpu_model} | {os.cpu_count()} logical | governor={governor} | "
          f"load before {load_before} after {load_after}")
    print(f"interpreter: {sys.executable} {platform.python_version()}")
    print(f"lean: {lean_bin} sha256={summary['lean']['sha256'][:16]}")
    print(f"corpus: {len(documents)} docs / {summary['corpus']['bytes']} bytes / "
          f"manifest sha256={summary['corpus']['manifest_sha256']}")
    header = f"{'document':28s} {'bytes':>7s} " + " ".join(f"{a:>12s}" for a in arm_names)
    print(header)
    for doc in documents:
        name = doc["row"]["file"]
        cells = []
        for arm in arm_names:
            st = per_document[name].get(arm)
            cells.append(f"{st['median_of_round_medians_ns']/1000:12.1f}" if st else f"{'-':>12s}")
        print(f"{name:28s} {len(doc['data']):7d} " + " ".join(cells) + "   (median of round medians, µs)")
    print("\nper-document ratio to yjson (median):")
    for doc in documents:
        name = doc["row"]["file"]
        base = per_document[name].get("yjson", {}).get("median_of_round_medians_ns")
        cells = []
        for arm in arm_names:
            st = per_document[name].get(arm)
            if st and base:
                cells.append(f"{arm}={st['median_of_round_medians_ns']/base:.2f}x")
        print(f"  {name:28s} " + " ".join(cells))
    for group in ("heldout", "bench"):
        agg = summary["aggregates"][group]
        print(f"\n{group} geomean (ns): " + " ".join(
            f"{arm}={agg[arm]['geomean_ns']:.0f}" for arm in arm_names if arm in agg))
        for key in ("ratio_lean_tape_over_yjson", "ratio_lean_decode_over_yjson",
                    "ratio_lean_decode_over_tape"):
            if key in agg:
                print(f"  {key} = {agg[key]:.4f}")
    failures = [c for c in checks if not c.get("ok")]
    print(f"\nvalue-digest checks: {len(checks)-len(failures)}/{len(checks)} ok")
    for c in failures:
        print(f"  MISMATCH {c['file']} {c['arm']}: {c.get('value_sha256')} vs {c.get('expected')} {c.get('error','')}")
    print(f"raw: {raw_path}")
    print(f"summary: {summary_path}")
    return 0 if summary["checks"]["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
