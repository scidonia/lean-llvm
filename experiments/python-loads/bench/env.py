"""Host, interpreter and source identity for a measurement session.

Every row is reproducible only with this record: the interpreter bytes, the
affinity it ran under, the CPU it ran on, the corpus manifest and the sources
that produced the numbers.
"""

from __future__ import annotations

import gc
import hashlib
import os
import platform
import subprocess
import sys
import sysconfig
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

from .adapters import file_sha256


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def _cpu_info() -> dict[str, Any]:
    model = None
    flags = None
    try:
        text = Path("/proc/cpuinfo").read_text()
    except OSError:
        text = ""
    for line in text.splitlines():
        if model is None and line.startswith("model name"):
            model = line.split(":", 1)[1].strip()
        if flags is None and line.startswith("flags"):
            flags = line.split(":", 1)[1].strip()
        if model is not None and flags is not None:
            break
    return {"model": model, "flags": flags}


def _affinity() -> list[int]:
    try:
        return sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return []


def _git(*args: str) -> str | None:
    try:
        out = subprocess.run(
            ["git", *args],
            cwd=ROOT,
            check=True,
            capture_output=True,
            text=True,
        )
        return out.stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def _source_digests(paths: Iterable[Path]) -> list[dict[str, str]]:
    rows = []
    for path in sorted(set(paths)):
        if path.exists() and path.is_file():
            rows.append(
                {
                    "file": str(path.relative_to(ROOT)),
                    "sha256": file_sha256(path),
                }
            )
    return rows


def source_files() -> list[Path]:
    files = list((ROOT / "bench").glob("*.py"))
    for name in ("requirements.txt", "requirements.in", "manifest.tsv",
                 "decision-record.md", "README.md"):
        files.append(ROOT / name)
    return files


def interpreter_identity() -> dict[str, Any]:
    executable = Path(sys.executable).resolve()
    return {
        "executable": str(executable),
        "executable_sha256": file_sha256(executable) if executable.exists() else None,
        "version": sys.version,
        "version_info": list(sys.version_info[:3]),
        "implementation": platform.python_implementation(),
        "prefix": sys.prefix,
        "base_prefix": sys.base_prefix,
        "flags": str(sys.flags),
        "build": {
            "platform": sysconfig.get_platform(),
            "cflags": sysconfig.get_config_var("CFLAGS"),
            "opt": sysconfig.get_config_var("OPT"),
            "ldflags": sysconfig.get_config_var("LDFLAGS"),
            "libc": list(platform.libc_ver()),
        },
        "gc_enabled": gc.isenabled(),
    }


def collect(
    session: str,
    corpus_manifest: Path,
    arms_metadata: list[dict[str, Any]],
    affinity: dict[str, Any] | None = None,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    cpu = _cpu_info()
    data: dict[str, Any] = {
        "session": session,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "host": {
            "hostname": platform.node(),
            "system": platform.system(),
            "release": platform.release(),
            "machine": platform.machine(),
            "cpu": cpu["model"],
            "cpu_flags": cpu["flags"],
            "nproc": os.cpu_count(),
            "affinity_at_start": _affinity(),
        },
        "python": interpreter_identity(),
        "git": {
            "head": _git("rev-parse", "HEAD"),
            "branch": _git("rev-parse", "--abbrev-ref", "HEAD"),
        },
        "corpus_manifest": {
            "file": str(corpus_manifest.relative_to(ROOT)),
            "sha256": file_sha256(corpus_manifest),
        },
        "sources": _source_digests(source_files()),
        "arms": arms_metadata,
        "affinity": affinity,
        "requirements": {
            "file": "requirements.txt",
            "sha256": file_sha256(ROOT / "requirements.txt")
            if (ROOT / "requirements.txt").exists() else None,
        },
    }
    if extra:
        data.update(extra)
    return data


def digest_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()
