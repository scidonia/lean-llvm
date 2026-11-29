"""Native traversal arm: a driver contract.

The producer owns the native traversal.  At ``fb9124e`` no driver exists, so
this module reports the arm unavailable; when a driver is supplied it is timed
without changing the harness.

Driver contract (version 1)::

    <driver> run --input FILE --records OUT --stats OUT --reps N

* ``OUT`` is a ``PYJSONR1`` record stream (see :mod:`bench.records`) for FILE.
* ``STATS`` is a JSON object::

      {"traversal_ns": [int, ...], "records_sha256": "<hex>",
       "input_sha256": "<hex>", "implementation": "..."}

  ``traversal_ns`` holds the driver's own internal timings of the native
  traversal alone, one entry per repetition, with record emission excluded if
  the producer can separate it.  Reporting internal timings keeps process
  startup and record writing out of the native row.  The harness never times
  the subprocess itself.
* ``records_sha256`` is the sha256 of the record file the driver wrote.  The
  harness re-reads the records, checks the digest, and replays them through
  the Python sink; the replayed value must match the manifest.

A driver that cannot separate record emission reports both numbers and says so
in ``implementation``; the row keeps the driver's own label.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from . import records, sink
from .canonical import canonical_digest
from .corpus import read_manifest


def available(driver: Path | None) -> bool:
    return driver is not None and driver.is_file()


def run(
    driver: Path,
    corpus_dir: Path,
    manifest_path: Path,
    reps: int = 15,
    sets: tuple[str, ...] = ("bench", "heldout"),
) -> dict[str, Any]:
    rows = []
    for row in read_manifest(manifest_path):
        if row["set"] not in sets:
            continue
        input_path = corpus_dir / row["file"]
        with tempfile.TemporaryDirectory(prefix="native-") as tmp:
            rec_path = Path(tmp) / "records.bin"
            stats_path = Path(tmp) / "stats.json"
            command = [
                str(driver),
                "run",
                "--input", str(input_path),
                "--records", str(rec_path),
                "--stats", str(stats_path),
                "--reps", str(reps),
            ]
            proc = subprocess.run(command, capture_output=True, text=True)
            if proc.returncode != 0:
                raise RuntimeError(
                    f"native driver failed on {row['file']}: "
                    f"{proc.stderr[-800:]}"
                )
            stats = json.loads(stats_path.read_text())
            blob = rec_path.read_bytes()
            digest = hashlib.sha256(blob).hexdigest()
            if digest != stats["records_sha256"]:
                raise RuntimeError(
                    f"{row['file']}: driver reported {stats['records_sha256']}, "
                    f"file is {digest}"
                )
            prepared = records.prepare(blob)
            value = sink.replay(prepared)
            if canonical_digest(value) != row["value_sha256"]:
                raise RuntimeError(
                    f"{row['file']}: replayed native records disagree with manifest"
                )
            times = stats["traversal_ns"]
            if len(times) != reps:
                raise RuntimeError(
                    f"{row['file']}: driver returned {len(times)} timings, "
                    f"expected {reps}"
                )
            rows.append({
                "file": row["file"],
                "set": row["set"],
                "shape": row["shape"],
                "bytes": int(row["bytes"]),
                "records": prepared.count,
                "traversal_ns": times,
                "traversal_median_ns": sorted(times)[len(times) // 2],
                "records_sha256": digest,
                "replay_digest": canonical_digest(value),
                "implementation": stats.get("implementation", "unnamed"),
            })
    return {"ok": True, "driver": str(driver), "rows": rows}
