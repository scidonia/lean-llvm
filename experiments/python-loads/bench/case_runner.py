"""Run one decoder call in a child process.

The parent uses this so a segfault, abort or leaked interpreter in a malformed
input is a recorded failure rather than a dead measurement session.  The child
reads one JSON request from stdin and writes one JSON result to stdout.
"""

from __future__ import annotations

import base64
import json
import os
import sys
from pathlib import Path

from .canonical import NotCanonical, canonical_digest


def _load(spec: dict):
    kind = spec["kind"]
    if kind == "candidate":
        path = spec.get("path")
        if path:
            sys.path.insert(0, str(Path(path).resolve()))
        import importlib

        module = importlib.import_module(spec["module"])
        load = getattr(module, "loads", None)
        if not callable(load):
            raise RuntimeError(f"{spec['module']} has no callable loads")
        return load
    if kind == "incumbent":
        name = spec["module"]
        if name == "orjson":
            import orjson

            return orjson.loads
        if name == "msgspec":
            import msgspec

            return msgspec.json.decode
        if name == "yjson":
            import yjson

            return yjson.loads
        raise RuntimeError(f"unknown incumbent {name}")
    if kind == "stdlib":
        import json as stdlib_json

        return stdlib_json.loads
    raise RuntimeError(f"unknown decoder kind {kind}")


def _rss_kib() -> int:
    try:
        with open("/proc/self/statm", "r", encoding="ascii") as fh:
            pages = int(fh.read().split()[1])
        return pages * (os.sysconf("SC_PAGE_SIZE") // 1024)
    except (OSError, ValueError):
        return -1


def main() -> int:
    request = json.loads(sys.stdin.buffer.read())
    load = _load(request["spec"])
    if request.get("mode") == "leak":
        blobs = [base64.b64decode(x) for x in request["data"]]
        iterations = int(request.get("iterations", 1000))
        for blob in blobs:
            load(blob)  # warm
        start = _rss_kib()
        for _ in range(iterations):
            for blob in blobs:
                try:
                    load(blob)
                except Exception:
                    pass
        end = _rss_kib()
        print(json.dumps({"status": "leak", "rss_before_kib": start,
                          "rss_after_kib": end, "iterations": iterations}))
        return 0
    data = base64.b64decode(request["data"])
    try:
        value = load(data)
    except Exception as exc:  # noqa: BLE001 - the class and message are evidence
        print(json.dumps({
            "status": "reject",
            "error": type(exc).__name__,
            "message": str(exc)[:500],
        }))
        return 0
    try:
        digest = canonical_digest(value)
    except NotCanonical as exc:
        print(json.dumps({"status": "bad-value", "error": str(exc)}))
        return 0
    print(json.dumps({"status": "value", "digest": digest}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
