#!/usr/bin/env python3
"""Same-machine, same-bytes comparison of the shipped Lean entry's decoded
value with simdjson's materialised DOM and with the pinned Python incumbent.

One host, one process, one corpus.  Every document is read once and handed to
each arm as the same bytes: the Python arm decodes the file's bytes in this
process, and the Lean and simdjson arms are child processes that loaded the
same path and recorded the FNV-1a digest of what they read, which this driver
checks against its own digest of the file.

Reports, kept apart:

  (a) the like-for-like pair: Lean's `decodeTape` tree against a tree built
      from simdjson's DOM (owned strings, exact integers, vectors of children),
      both timed as parse + build + fold;
  (a*) cross-representation decoded rows: Lean's tree against simdjson's flat
      DOM walk (and against `yjson` when it is importable);
  (b) the Lean tape alone (`parseBytes` forced by `tokens.length`), which is
      not a decoded value;
  (b*) continuity: the Lean tape against simdjson's flat DOM tape, neither
      side materialising a tree;
  (c) simdjson's stage 1 alone, a classification pass with no decoded value.

A ratio is printed only between arms that agree on the manifest's value digest
for every timed document.  It is a like-for-like claim only inside (a); every
other quotient is labelled cross-representation or carries no quotient.

Arms alternate inside every round: the arm order rotates per round (and
reverses on alternate rounds), and the document order rotates too.  Each arm is
warmed once per document per round, then `--reps` calls are timed.  Timing
values are monotonic nanoseconds from the same clock domain on all three
sides: `time.perf_counter_ns` for the Python arm, `IO.monoNanosNow` for the
Lean child, `CLOCK_MONOTONIC_RAW` for the simdjson child.  Each child's reply
carries its own per-call times, so its region is the timed call alone.

Per round the driver samples the pinned core's `/proc/stat` steal and irq
counters and the load average, and aborts without printing a ratio when steal
exceeds 1% of the round's wall time or the load average exceeds 0.5.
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
import urllib.request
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


class SimdjsonProcess:
    """The C++ DOM arm, spoken to over the same protocol as the Lean child.

    It owns both `simdjson-dom` and `simdjson-stage1`; the two share a parser
    but their timed regions do different work, and only `simdjson-dom` is a
    decoded representation.
    """

    def __init__(self, exe: Path, cpu: int, stderr_path: Path):
        self.stderr = stderr_path.open("w")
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
            raise RuntimeError(f"simdjson process closed after {line!r}")
        reply = reply.rstrip("\n")
        if reply.startswith("ERR"):
            raise RuntimeError(f"simdjson refused {line!r}: {reply}")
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
        return [int(x) for x in parts[3:-1]], int(parts[-1])

    def render(self, index: int, arm: str = "dom") -> bytes:
        """The decoded value's canonical bytes, computed outside every clock."""
        reply = self.command(f"render {index} {arm}")
        if not reply.startswith("VAL "):
            raise RuntimeError(f"unexpected render reply {reply[:80]!r}")
        return bytes.fromhex(reply[4:])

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


# -- contention ---------------------------------------------------------------


def cpu_counters(cpu: int) -> dict | None:
    """The pinned core's cumulative ticks from `/proc/stat`.

    The fields after the label are user, nice, system, idle, iowait, irq,
    softirq, steal.  A kernel that reports fewer fields yields None for the
    last ones rather than a fabricated zero.
    """
    try:
        line = Path("/proc/stat").read_text().splitlines()[cpu + 1]
    except (OSError, IndexError):
        return None
    parts = line.split()
    if not parts or parts[0] != f"cpu{cpu}":
        return None
    values = [int(x) for x in parts[1:]]
    names = ["user", "nice", "system", "idle", "iowait", "irq", "softirq", "steal"]
    out = {name: (values[i] if i < len(values) else None) for i, name in enumerate(names)}
    out["total"] = sum(v for v in values[:8])
    return out


def contention_delta(before: dict | None, after: dict | None) -> dict | None:
    if before is None or after is None:
        return None
    total = after["total"] - before["total"]
    if total <= 0:
        return None
    out = {"total_ticks": total}
    for key in ("steal", "irq", "softirq", "iowait"):
        b, a = before[key], after[key]
        if b is None or a is None:
            out[key] = None
            out[f"{key}_pct"] = None
        else:
            ticks = a - b
            out[key] = ticks
            out[f"{key}_pct"] = 100.0 * ticks / total
    return out


def machine_metadata() -> dict:
    """The instance's own declaration of what it is, where the metadata server
    answers; absent fields stay None rather than becoming a guess."""
    out: dict = {"machine_type": None, "scheduling": None, "cpu_platform": None}
    base = "http://metadata.google.internal/computeMetadata/v1"
    headers = {"Metadata-Flavor": "Google"}
    for key, path in (
        ("machine_type", "/instance/machine-type"),
        ("scheduling", "/instance/scheduling/on-host-maintenance"),
        ("cpu_platform", "/instance/cpu-platform"),
    ):
        try:
            req = urllib.request.Request(base + path, headers=headers)
            with urllib.request.urlopen(req, timeout=2) as fh:
                out[key] = fh.read().decode().strip()
        except Exception:  # noqa: BLE001 - metadata is optional provenance
            pass
    try:
        req = urllib.request.Request(base + "/instance/scheduling/preemptible",
                                     headers=headers)
        with urllib.request.urlopen(req, timeout=2) as fh:
            out["preemptible"] = fh.read().decode().strip()
    except Exception:  # noqa: BLE001
        out["preemptible"] = None
    return out


# -- driver -------------------------------------------------------------------


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--lean-bin", required=True)
    ap.add_argument("--simdjson-bin", required=True)
    ap.add_argument("--canonical-py", required=True)
    ap.add_argument("--wheels-dir", default=None)
    ap.add_argument("--revision", default="unknown")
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
    simdjson_bin = Path(args.simdjson_bin)
    simdjson = SimdjsonProcess(
        simdjson_bin, args.cpu, raw_path.with_suffix(".simdjson-stderr.log")
    )
    doc_checks = []
    for i, doc in enumerate(documents):
        length, fnv = lean.load(i, doc["path"])
        sj_length, sj_fnv = simdjson.load(i, doc["path"])
        local_fnv = fnv1a(doc["data"])
        ok = (length == len(doc["data"]) and fnv == local_fnv
              and sj_length == len(doc["data"]) and sj_fnv == local_fnv)
        doc_checks.append({
            "file": doc["row"]["file"],
            "bytes": len(doc["data"]),
            "lean_bytes": length,
            "simdjson_bytes": sj_length,
            "fnv64": f"{fnv:016x}",
            "simdjson_fnv64": f"{sj_fnv:016x}",
            "driver_fnv64": f"{local_fnv:016x}",
            "same_bytes": ok,
        })
        if not ok:
            raise SystemExit(
                f"{doc['row']['file']}: a child read different bytes "
                f"(lean {length}/{fnv:016x}, simdjson {sj_length}/{sj_fnv:016x}, "
                f"driver {len(doc['data'])}/{local_fnv:016x})"
            )

    python_arms: list[tuple[str, object]] = []
    for name, loader in (("yjson", lambda: __import__("yjson").loads),):
        try:
            python_arms.append((name, loader()))
        except Exception as exc:  # noqa: BLE001 - report the reason, keep the rest
            doc_checks.append({"arm": name, "available": False, "error": f"{type(exc).__name__}: {exc}"})

    lean_arms = [("lean-tape", "tape"), ("lean-decode", "decode")]
    simdjson_arms = [
        ("simdjson-dom", "dom"),
        ("simdjson-tree", "tree"),
        ("simdjson-stage1", "stage1"),
    ]
    arm_names = ([name for name, _ in lean_arms] + [name for name, _ in simdjson_arms]
                 + [name for name, _ in python_arms])
    dispatch: dict[str, tuple[str, object]] = {}
    for name, sub in lean_arms:
        dispatch[name] = ("lean", sub)
    for name, sub in simdjson_arms:
        dispatch[name] = ("simdjson", sub)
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

    # Verification outside every timed region, and before any row is timed: a
    # document enters the timing only when every available decoded-value arm
    # produces the manifest's pinned value digest.  A document whose arms
    # disagree is dropped with its reason; it is never timed as a pair.
    checks = []
    for i, doc in enumerate(documents):
        expected = doc["row"]["value_sha256"]
        arm_ok: dict[str, bool] = {}
        for name, fn in python_arms:
            try:
                got = canonical_digest(fn(doc["data"]))
                ok = got == expected
                checks.append({"file": doc["row"]["file"], "arm": name,
                               "value_sha256": got, "expected": expected, "ok": ok})
            except Exception as exc:  # noqa: BLE001
                ok = False
                checks.append({"file": doc["row"]["file"], "arm": name, "ok": False,
                               "error": f"{type(exc).__name__}: {exc}"})
            arm_ok[name] = ok

        text = lean.render(i)
        try:
            got = canonical_digest(RenderingReader(text).parse())
            ok = got == expected
            checks.append({"file": doc["row"]["file"], "arm": "lean-decode",
                           "value_sha256": got, "expected": expected, "ok": ok})
        except Exception as exc:  # noqa: BLE001
            ok = False
            checks.append({"file": doc["row"]["file"], "arm": "lean-decode", "ok": False,
                           "error": f"{type(exc).__name__}: {exc}",
                           "rendering_head": text[:160]})
        arm_ok["lean-decode"] = ok

        try:
            body = simdjson.render(i)
            got = hashlib.sha256(body).hexdigest()
            ok = got == expected
            checks.append({"file": doc["row"]["file"], "arm": "simdjson-dom",
                           "value_sha256": got, "expected": expected, "ok": ok})
        except Exception as exc:  # noqa: BLE001
            ok = False
            checks.append({"file": doc["row"]["file"], "arm": "simdjson-dom", "ok": False,
                           "error": f"{type(exc).__name__}: {exc}"})
        arm_ok["simdjson-dom"] = ok

        try:
            body = simdjson.render(i, "tree")
            got = hashlib.sha256(body).hexdigest()
            ok = got == expected
            checks.append({"file": doc["row"]["file"], "arm": "simdjson-tree",
                           "value_sha256": got, "expected": expected, "ok": ok})
        except Exception as exc:  # noqa: BLE001
            ok = False
            checks.append({"file": doc["row"]["file"], "arm": "simdjson-tree",
                           "ok": False, "error": f"{type(exc).__name__}: {exc}"})
        arm_ok["simdjson-tree"] = ok

        failed = [name for name, ok in arm_ok.items() if not ok]
        doc["timed"] = not failed
        doc["drop_reason"] = None if not failed else (
            "value digest differs from the manifest for: " + ", ".join(failed))

    # Each pair in report (a) needs both of its arms to agree on the document,
    # which the manifest check above already establishes when both are present.
    timed_indices = [i for i, d in enumerate(documents) if d["timed"]]
    timed_names = {documents[i]["row"]["file"] for i in timed_indices}
    if not timed_indices:
        raise SystemExit("no document's decoded values agree with the manifest; nothing to time")

    machine = machine_metadata()
    raw_rows = []
    round_gates = []
    aborted = None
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
            "timed_documents": [documents[i]["row"]["file"] for i in timed_indices],
            "dropped_documents": [
                {"file": d["row"]["file"], "reason": d["drop_reason"]}
                for d in documents if not d["timed"]
            ],
            "manifest_sha256": sha256_file(manifest_path),
            "lean_bin_sha256": sha256_file(lean_bin),
            "simdjson_bin_sha256": sha256_file(simdjson_bin),
            "revision": args.revision,
            "interpreter": sys.version,
        }) + "\n")
        raw.flush()
        for rnd in range(args.rounds):
            stat_before = cpu_counters(args.cpu)
            load_round_before = os.getloadavg()
            order = rotate(arm_names, rnd)
            if rnd % 2 == 1:
                order = list(reversed(order))
            doc_order = rotate(list(timed_indices), rnd)
            for di in doc_order:
                doc = documents[di]
                for name in order:
                    gc.collect()
                    kind, target = dispatch[name]
                    if kind == "lean":
                        times, force = lean.rep(di, target, args.reps)
                        force_value = force
                    elif kind == "simdjson":
                        times, force = simdjson.rep(di, target, args.reps)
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
            stat_after = cpu_counters(args.cpu)
            load_round_after = os.getloadavg()
            delta = contention_delta(stat_before, stat_after)
            steal_pct = delta["steal_pct"] if delta else None
            irq_pct = delta["irq_pct"] if delta else None
            max_load = max(load_round_before[0], load_round_after[0])
            reason = None
            if delta is None:
                reason = "pinned core's /proc/stat counters are unavailable"
            elif steal_pct is not None and steal_pct > 1.0:
                reason = f"steal {steal_pct:.3f}% of round wall time exceeds 1%"
            elif max_load > 0.5:
                reason = f"1-minute load average {max_load:.3f} exceeds 0.5"
            gate = {
                "kind": "round-gate",
                "round": rnd,
                "stat_before": stat_before,
                "stat_after": stat_after,
                "steal_ticks": delta["steal"] if delta else None,
                "steal_pct": steal_pct,
                "irq_ticks": delta["irq"] if delta else None,
                "irq_pct": irq_pct,
                "loadavg_before": list(load_round_before),
                "loadavg_after": list(load_round_after),
                "load_max": max_load,
                "ok": reason is None,
                "reason": reason,
            }
            round_gates.append(gate)
            raw.write(json.dumps(gate) + "\n")
            raw.flush()
            if reason is not None:
                aborted = {"round": rnd, "reason": reason, "gate": gate}
                break
    finished = datetime.now(timezone.utc)
    load_after = os.getloadavg()

    lean.close()
    simdjson.close()

    # Per-document, per-arm statistics, over the documents that were timed.
    per_document: dict[str, dict[str, dict]] = {}
    per_round: dict[str, dict[str, dict]] = {}
    for doc in (documents[i] for i in timed_indices):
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

    tree_arms = [a for a in ("lean-decode", "simdjson-tree") if a in arm_names]
    cross_arms = [a for a in ("lean-decode", "simdjson-dom", "yjson") if a in arm_names]
    tape_arms = [a for a in ("lean-tape",) if a in arm_names]
    continuity_arms = [a for a in ("lean-tape", "simdjson-dom") if a in arm_names]
    stage1_arms = [a for a in ("simdjson-stage1",) if a in arm_names]

    def aggregate(arms: list[str], doc_set: str) -> dict:
        subset = [d["row"]["file"] for d in documents
                  if d["timed"] and d["row"]["set"] == doc_set]
        out = {}
        for arm in arms:
            medians = [per_document[f][arm]["median_of_round_medians_ns"]
                       for f in subset if arm in per_document[f]]
            if len(medians) == len(subset) and medians:
                out[arm] = {
                    "documents": subset,
                    "geomean_ns": geomean([float(m) for m in medians]),
                    "sum_median_ns": sum(medians),
                    "min_document_median_ns": min(medians),
                    "max_document_median_ns": max(medians),
                }
        return out

    def ratios(agg: dict) -> dict:
        out = {}
        if "lean-decode" in agg and "simdjson-tree" in agg:
            out["lean_decode_over_simdjson_tree"] = (
                agg["lean-decode"]["geomean_ns"] / agg["simdjson-tree"]["geomean_ns"])
        if "simdjson-tree" in agg and "simdjson-dom" in agg:
            out["simdjson_tree_over_simdjson_dom"] = (
                agg["simdjson-tree"]["geomean_ns"] / agg["simdjson-dom"]["geomean_ns"])
        if "lean-decode" in agg and "simdjson-dom" in agg:
            out["lean_decode_over_simdjson_dom"] = (
                agg["lean-decode"]["geomean_ns"] / agg["simdjson-dom"]["geomean_ns"])
        if "yjson" in agg and "simdjson-dom" in agg:
            out["simdjson_dom_over_yjson"] = (
                agg["simdjson-dom"]["geomean_ns"] / agg["yjson"]["geomean_ns"])
        if "lean-decode" in agg and "yjson" in agg:
            out["lean_decode_over_yjson"] = (
                agg["lean-decode"]["geomean_ns"] / agg["yjson"]["geomean_ns"])
        return out

    def tape_ratios(agg: dict) -> dict:
        if "lean-tape" in agg and "simdjson-dom" in agg:
            return {"lean_tape_over_simdjson_dom":
                    agg["lean-tape"]["geomean_ns"] / agg["simdjson-dom"]["geomean_ns"]}
        return {}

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
            "hostname": platform.node(),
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
            "instance": machine,
            "round_gates": round_gates,
            "aborted": aborted,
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
            "revision": args.revision,
            "entry": "parseBytes Limits.default",
        },
        "simdjson": {
            "binary": str(simdjson_bin),
            "sha256": sha256_file(simdjson_bin),
            "bytes": simdjson_bin.stat().st_size,
            "release": "5.0.5",
            "entry": "dom::parser::parse, then (dom arm) a cursor walk or "
                     "(tree arm) an owned tree plus a fold",
        },
        "corpus": {
            "manifest": str(manifest_path),
            "manifest_sha256": sha256_file(manifest_path),
            "documents": len(documents),
            "timed_documents": len(timed_indices),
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
        "same_output": {
            "definition":
                "a decoded JSON value, fully forced on both sides: Lean's "
                "parseBytes + decodeTape + a fold over every node, and "
                "simdjson's dom::parser::parse DOM + a traversal of every node. "
                "A token tape is not a decoded value and simdjson's stage 1 is "
                "not a decoded value.",
            "representation_difference":
                "`simdjson-tree` builds an owned C++ tree from the DOM - "
                "std::string per string and key, exact 64-bit integers, "
                "doubles, vectors of children - and folds it; that is the "
                "like-for-like arm against Lean's decodeTape tree.  `simdjson-"
                "dom` is the flat 8-byte-node tape with strings borrowed from "
                "the input, walked by cursors, with no second value tree; the "
                "row against it is cross-representation continuity.",
            "comparison":
                "a ratio is printed only between arms that agree on the "
                "manifest's value_sha256 for every timed document.  The "
                "like-for-like ratio is lean-decode over simdjson-tree; the "
                "tape-over-DOM and tree-over-DOM quotients are labelled "
                "cross-representation continuity.",
        },
        "reports": {
            "a_like_for_like_tree": {
                "comparable": True,
                "why":
                    "both arms materialise an owned tree of the same shape - "
                    "copied strings, exact integers, doubles, vectors of "
                    "children - and both time parse + build + fold.  The C++ "
                    "tree's nodes are cheaper than Lean's boxed ones, so this "
                    "is like-for-like in object graph, not in bytes per node.",
                "arms": tree_arms,
                "sets": {
                    s: {"aggregates": agg,
                        "ratios": {k: v for k, v in ratios(agg).items()
                                   if k == "lean_decode_over_simdjson_tree"}}
                    for s in ("heldout", "bench")
                    for agg in [aggregate(tree_arms, s)]
                },
            },
            "a_decoded_value": {
                "comparable": True,
                "arms": cross_arms,
                "sets": {
                    s: {"aggregates": agg,
                        "ratios": ratios(agg)}
                    for s in ("heldout", "bench")
                    for agg in [aggregate(cross_arms, s)]
                },
            },
            "b_lean_tape_only": {
                "comparable_to_a": False,
                "why": "a token tape with its spine forced; no decoded value is built",
                "arms": tape_arms,
                "sets": {
                    s: {"aggregates": aggregate(tape_arms, s)}
                    for s in ("heldout", "bench")
                },
            },
            "b_continuity_tape_vs_dom": {
                "comparable_to_tree": False,
                "why":
                    "our tape is spans and kinds; simdjson's DOM is a flat tape "
                    "of 8-byte nodes with strings borrowed from the input, "
                    "walked by cursors.  Neither side materialises a tree, so "
                    "this is continuity for the earlier cross-representation "
                    "row, not the like-for-like one.",
                "arms": continuity_arms,
                "sets": {
                    s: {"aggregates": agg, "ratios": tape_ratios(agg)}
                    for s in ("heldout", "bench")
                    for agg in [aggregate(continuity_arms, s)]
                },
            },
            "c_simdjson_stage1": {
                "comparable_to_a": False,
                "why": "classification and structural indexes only; no DOM and no decoded value",
                "arms": stage1_arms,
                "sets": {
                    s: {"aggregates": aggregate(stage1_arms, s)}
                    for s in ("heldout", "bench")
                },
            },
        },
        "checks": {
            "same_bytes": doc_checks,
            "value_digests": checks,
            "timed_ok": all(c.get("ok", True) for c in checks
                            if c["file"] in timed_names),
            "bytes_ok": all(d.get("same_bytes", True) for d in doc_checks),
            "dropped": [{"file": d["row"]["file"], "reason": d["drop_reason"]}
                        for d in documents if not d["timed"]],
        },
    }
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")

    # Human-readable report.  The three observations are printed as three
    # sections and only report (a) carries quotients.
    print(f"host: {cpu_model} | {os.cpu_count()} logical | governor={governor} | "
          f"load before {load_before} after {load_after}")
    print(f"instance: type={machine.get('machine_type')} platform={machine.get('cpu_platform')} "
          f"preemptible={machine.get('preemptible')}")
    print(f"interpreter: {sys.executable} {platform.python_version()}")
    print(f"lean: {lean_bin} sha256={summary['lean']['sha256'][:16]}")
    print(f"simdjson: {simdjson_bin} sha256={summary['simdjson']['sha256'][:16]} release=5.0.5")
    print(f"corpus: {len(documents)} docs / {summary['corpus']['bytes']} bytes / "
          f"{len(timed_indices)} timed / manifest sha256={summary['corpus']['manifest_sha256']}")
    for gate in round_gates:
        print(f"round {gate['round']}: steal={gate['steal_pct']}% irq={gate['irq_pct']}% "
              f"load_max={gate['load_max']:.3f} ok={gate['ok']}"
              + (f" ({gate['reason']})" if gate["reason"] else ""))
    dropped = [d for d in documents if not d["timed"]]
    for d in dropped:
        print(f"dropped {d['row']['file']}: {d['drop_reason']}")

    if aborted is not None:
        print(f"\nABORTED round {aborted['round']}: {aborted['reason']}")
        print("no ratio is printed from a contended run")
        print(f"raw: {raw_path}")
        print(f"summary: {summary_path}")
        return 4

    def print_report(title: str, arms: list[str], sets: dict, quotients: bool) -> None:
        print(f"\n{title}")
        header = f"  {'document':26s} {'bytes':>7s} " + " ".join(
            f"{a:>26s}" for a in arms)
        print(header)
        for i in timed_indices:
            doc = documents[i]
            name = doc["row"]["file"]
            cells = []
            for arm in arms:
                st = per_document[name].get(arm)
                if st:
                    cells.append(
                        f"{st['median_of_round_medians_ns']/1000:9.1f} "
                        f"({st['min_ns']/1000:.1f}-{st['max_ns']/1000:.1f})")
                else:
                    cells.append(f"{'-':>26s}")
            print(f"  {name:26s} {len(doc['data']):7d} " + " ".join(cells)
                  + "  us (median, min-max)")
        for group in ("heldout", "bench"):
            block = sets.get(group, {})
            agg = block.get("aggregates", {})
            if not agg:
                continue
            print(f"  {group} geomean us: " + " ".join(
                f"{arm}={agg[arm]['geomean_ns']/1000:.1f}" for arm in arms if arm in agg))
            if quotients:
                for key, value in block.get("ratios", {}).items():
                    print(f"    {key} = {value:.4f}")

    print_report("(a) materialised tree, same object graph — LIKE-FOR-LIKE",
                 tree_arms, summary["reports"]["a_like_for_like_tree"]["sets"], True)
    print_report("(a*) decoded value, cross-representation: Lean tree vs simdjson's "
                 "flat DOM vs yjson — NOT like-for-like",
                 cross_arms, summary["reports"]["a_decoded_value"]["sets"], True)
    print_report("(b) Lean tape only — no decoded value, no quotient",
                 tape_arms, summary["reports"]["b_lean_tape_only"]["sets"], False)
    print_report("(b*) continuity: Lean tape vs simdjson's flat DOM tape — "
                 "NOT the same object graph",
                 continuity_arms, summary["reports"]["b_continuity_tape_vs_dom"]["sets"], True)
    print_report("(c) simdjson stage 1 — NOT comparable with any row above",
                 stage1_arms, summary["reports"]["c_simdjson_stage1"]["sets"], False)

    hard_failures = [c for c in checks
                     if c["file"] in timed_names and not c.get("ok")]
    print(f"\ntimed documents: {len(timed_indices)}/{len(documents)}; "
          f"timed value-digest failures: {len(hard_failures)}; dropped: {len(dropped)}")
    for c in hard_failures:
        print(f"  MISMATCH {c['file']} {c['arm']}: {c.get('value_sha256')} vs "
              f"{c.get('expected')} {c.get('error','')}")
    print(f"raw: {raw_path}")
    print(f"summary: {summary_path}")
    return 0 if (summary["checks"]["timed_ok"] and summary["checks"]["bytes_ok"]
                 and not hard_failures) else 1


if __name__ == "__main__":
    raise SystemExit(main())
