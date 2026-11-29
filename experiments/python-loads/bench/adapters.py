"""Arms for the paired benchmark.

An arm is a callable ``loads(bytes) -> object`` plus the identity of the code
that was measured.  The incumbents are ``orjson``, untyped ``msgspec`` and
``yjson`` at the versions pinned in ``requirements.txt``.  The candidate is any
importable module with a module-level ``loads``.

Every arm records its version and the sha256 of the files that implement it.
The wheel hashes are pinned by ``requirements.txt``; the installed-file digests
here bind the actual bytes the process imported.
"""

from __future__ import annotations

import hashlib
import importlib
import importlib.metadata as importlib_metadata
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


class AdapterError(RuntimeError):
    pass


@dataclass
class Arm:
    name: str
    kind: str  # "incumbent", "candidate", "diagnostic"
    load: Callable[[bytes], Any]
    metadata: dict[str, Any] = field(default_factory=dict)


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _display_path(path: Path) -> str:
    path = path.resolve()
    for base in (Path(sys.prefix).resolve(), ROOT):
        try:
            return str(path.relative_to(base))
        except ValueError:
            continue
    return path.name


def _module_files(module) -> list[Path]:
    location = getattr(module, "__file__", None)
    if not location:
        return []
    path = Path(location).resolve()
    if path.name == "__init__.py":
        return sorted(p for p in path.parent.rglob("*") if p.is_file())
    return [path]


def _package_metadata(dist_name: str, module) -> dict[str, Any]:
    try:
        dist = importlib_metadata.distribution(dist_name)
        version = dist.version
        dist_files = []
        for entry in dist.files or []:
            candidate = dist.locate_file(entry)
            try:
                p = Path(candidate)
            except TypeError:
                continue
            if p.suffix in (".so", ".pyd") or p.name == "__init__.py":
                dist_files.append(
                    {"file": str(entry), "sha256": file_sha256(p)}
                )
    except importlib_metadata.PackageNotFoundError:
        version = getattr(module, "__version__", "unknown")
        dist_files = []
    files = _module_files(module)
    return {
        "version": version,
        "module": getattr(module, "__name__", dist_name),
        "module_file": _display_path(files[0]) if files else None,
        "source_files": [
            {"file": _display_path(p), "sha256": file_sha256(p)} for p in files
        ],
        "distribution_files": dist_files,
    }


def _incumbent(name: str, dist_name: str, load: Callable[[bytes], Any]) -> Arm:
    try:
        module = importlib.import_module(name)
    except Exception as exc:  # noqa: BLE001 - report the actual import failure
        raise AdapterError(f"cannot import incumbent {name}: {exc}") from exc
    metadata = _package_metadata(dist_name, module)
    metadata["module"] = name
    return Arm(name=f"incumbent:{name}", kind="incumbent", load=load, metadata=metadata)


def orjson_arm() -> Arm:
    module = importlib.import_module("orjson")
    return _incumbent("orjson", "orjson", module.loads)


def msgspec_arm() -> Arm:
    module = importlib.import_module("msgspec")
    return _incumbent(
        "msgspec", "msgspec", lambda data: module.json.decode(data)
    )


def yjson_arm() -> Arm:
    module = importlib.import_module("yjson")
    return _incumbent("yjson", "yjson", module.loads)


def stdlib_arm() -> Arm:
    import json

    return Arm(
        name="diagnostic:stdlib-json",
        kind="diagnostic",
        load=json.loads,
        metadata={
            "version": sys.version.split()[0],
            "module": "json",
            "source_files": [],
        },
    )


def incumbent_arms() -> list[Arm]:
    return [orjson_arm(), msgspec_arm(), yjson_arm()]


def candidate_arm(module_name: str, path: str | None = None) -> Arm:
    if not module_name:
        raise AdapterError("candidate module name is empty")
    if path:
        sys.path.insert(0, str(Path(path).resolve()))
    try:
        module = importlib.import_module(module_name)
    except Exception as exc:  # noqa: BLE001
        raise AdapterError(f"cannot import candidate {module_name}: {exc}") from exc
    load = getattr(module, "loads", None)
    if not callable(load):
        raise AdapterError(f"candidate {module_name} has no callable loads")
    metadata = _package_metadata(module_name, module)
    metadata["module"] = module_name
    metadata["candidate_path"] = _display_path(Path(path)) if path else None
    return Arm(name="candidate", kind="candidate", load=load, metadata=metadata)


def resolve_arm_specs(
    candidate_module: str | None,
    candidate_path: str | None,
    with_stdlib: bool,
) -> list[Arm]:
    arms = incumbent_arms()
    if with_stdlib:
        arms.append(stdlib_arm())
    if candidate_module:
        arms.append(candidate_arm(candidate_module, candidate_path))
    return arms


def version_table(arms: list[Arm]) -> list[dict[str, Any]]:
    return [
        {"arm": arm.name, "kind": arm.kind, **arm.metadata}
        for arm in arms
    ]
