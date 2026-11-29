"""Deterministic corpus for the Python ``loads`` experiment.

The generator owns both the bytes and the expected decoded value.  A manifest
row pins the file's size and sha256 and the type-strict digest of the value
the file must decode to, so no incumbent is the reference for correctness.

Three sets are generated:

``bench``
    Synthetic dense, escaped, numeric, nested, unicode and mixed documents at
    several sizes.  These are for development-time profiling; they are not the
    held-out set.

``heldout``
    Six representative documents predeclared in ``decision-record.md``.  The
    funding threshold is computed over exactly these files.  They use a
    different seed and different builders from ``bench``.

``small``
    The tiny-message rows.  They are published separately and are not part of
    the aggregate.

All values stay inside the comparison policy declared in the decision record:
integral numbers without a fraction or exponent are Python ``int`` and are at
most ``2**63 - 1`` in magnitude; numbers with a fraction or exponent are finite
Python ``float``; strings are Unicode scalar values; object keys are unique.

Usage::

    python -m bench.corpus generate --out corpus --manifest manifest.tsv
    python -m bench.corpus verify   --out corpus --manifest manifest.tsv
    python -m bench.corpus digest   --out corpus --manifest manifest.tsv
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Iterable

from .canonical import canonical_digest, NotCanonical

BASE_BENCH_SEED = 0x50594A534F4E  # "PYJSON"
BASE_HELDOUT_SEED = 0x48454C444F5554  # "HELDOUT"
MASK = (1 << 64) - 1

MANIFEST_COLUMNS = (
    "file",
    "set",
    "shape",
    "target_bytes",
    "bytes",
    "sha256",
    "records",
    "max_depth",
    "value_sha256",
    "ensure_ascii",
    "seed",
)


class SplitMix64:
    """The generator's only randomness: stable across Python versions."""

    def __init__(self, seed: int) -> None:
        self.state = seed & MASK

    def next(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return (z ^ (z >> 31)) & MASK

    def below(self, n: int) -> int:
        if n <= 0:
            raise ValueError("bound must be positive")
        return self.next() % n

    def choice(self, seq):
        return seq[self.below(len(seq))]

    def uniform(self, lo: float, hi: float) -> float:
        unit = (self.next() >> 11) / float(1 << 53)
        return lo + (hi - lo) * unit

    def bits(self, n: int) -> int:
        value = 0
        for _ in range(n):
            value = (value << 1) | (self.next() & 1)
        return value


@dataclass(frozen=True)
class DocSpec:
    set: str
    shape: str
    name: str
    target_bytes: int
    ensure_ascii: bool
    seed: int
    build: Callable[[SplitMix64, int], Any]

    @property
    def file(self) -> str:
        return f"{self.set}/{self.name}.json"


# --- value statistics -------------------------------------------------------


def value_stats(value: Any) -> tuple[int, int]:
    """Return ``(records, max_depth)`` for a decoded value.

    ``records`` counts every value and every object key; containers are values.
    ``max_depth`` is the number of nested containers on the deepest path, so a
    scalar document has depth 0 and ``[0]`` has depth 1.
    """

    records = 0
    max_depth = 0

    def walk(item: Any, depth: int) -> None:
        nonlocal records, max_depth
        records += 1
        if depth > max_depth:
            max_depth = depth
        if isinstance(item, dict):
            for key, child in item.items():
                records += 1  # the key
                walk(child, depth + 1)
        elif isinstance(item, list):
            for child in item:
                walk(child, depth + 1)

    walk(value, 0)
    return records, max_depth


def _grow_list(
    make_item: Callable[[int], Any],
    rng: SplitMix64,
    target_bytes: int,
    encode: Callable[[Any], bytes],
    chunk: int = 16,
) -> list[Any]:
    items: list[Any] = []
    while True:
        for _ in range(chunk):
            items.append(make_item(len(items)))
        if len(encode(items)) >= target_bytes:
            return items


# --- synthetic builders -----------------------------------------------------

KINDS = ("alpha", "beta", "gamma", "delta", "epsilon", "zeta")
TAGS = ("red", "green", "blue", "slow", "fast", "edge", "utf8", "num", "nested")
UNICODE = (
    "café",
    "naïve",
    "Ελλάδα",
    "日本語",
    "🙂",
    "Ω",
    "Привет",
    "مرحبا",
    "한국어",
    "e\u0301",
)
ESCAPED_TEXT = (
    'row: "quoted" \\ back\nline\ttab',
    "control \u0001 \u001f end",
    "slash / and solidus \\/",
    "nul \u0000 inside",
    'both \'" and \\ in one',
    "carriage\rreturn\bbackspace\fformfeed",
    "café with an accent",
    "emoji 🙂 and a tab\t",
)
NUMERIC_FLOATS = (
    1.5,
    -3.25e12,
    6.022e23,
    2.5e-9,
    1.0e300,
    -4.75e-100,
    0.1,
    123456789.125,
    -0.0,
    1e-7,
)


def _dense_item(i: int, rng: SplitMix64) -> Any:
    return {
        "id": i,
        "ok": bool(rng.bits(1)),
        "n": rng.below(1000),
        "kind": rng.choice(KINDS),
    }


def _escaped_item(i: int, rng: SplitMix64) -> Any:
    return {
        "id": i,
        "text": rng.choice(ESCAPED_TEXT),
        "unicode": rng.choice(UNICODE),
        "path": f"/v1/items/{i}/detail",
    }


def _numeric_item(i: int, rng: SplitMix64) -> Any:
    return [
        i,
        rng.below(1 << 40),
        rng.choice(NUMERIC_FLOATS),
        float(i) + 0.25,
        -float(rng.below(1 << 30)),
    ]


def _nested_chain(i: int, rng: SplitMix64, depth: int) -> Any:
    node: Any = {"leaf": [i, rng.choice(UNICODE), True, None]}
    for d in range(depth):
        node = {
            "level": d,
            "values": [i, d, rng.bits(1), rng.choice(KINDS)],
            "child": node,
        }
    return node


def _nested_item(i: int, rng: SplitMix64) -> Any:
    return _nested_chain(i, rng, 12)


def _unicode_item(i: int, rng: SplitMix64) -> Any:
    return {
        "id": i,
        "city": rng.choice(UNICODE),
        "label": rng.choice(UNICODE) + " / " + rng.choice(UNICODE),
        "note": rng.choice(UNICODE) * 2,
    }


def _mixed_item(i: int, rng: SplitMix64) -> Any:
    return {
        "id": i,
        "name": f"item {i}",
        "ratio": round(rng.uniform(-1.0e6, 1.0e6), 6),
        "count": rng.below(1 << 40),
        "active": bool(rng.bits(1)),
        "missing": None,
        "tags": [rng.choice(TAGS) for _ in range(rng.below(4) + 1)],
        "child": {
            "a": [i, rng.choice(UNICODE)],
            "b": {"c": [bool(rng.bits(1)), None]},
        },
    }


def _bench_specs() -> list[DocSpec]:
    specs: list[DocSpec] = []
    seed = BASE_BENCH_SEED

    def add(shape: str, name: str, target: int, ensure_ascii: bool,
            build: Callable[[SplitMix64, int], Any]) -> None:
        nonlocal seed
        seed = (seed * 0x9E3779B97F4A7C15 + 0xBF58476D1CE4E5B9) & MASK
        specs.append(DocSpec("bench", shape, name, target, ensure_ascii, seed, build))

    add("dense", "dense-4k", 4096, False, _dense_item)
    add("dense", "dense-64k", 65536, False, _dense_item)
    add("dense", "dense-256k", 262144, False, _dense_item)
    add("escaped", "escaped-64k", 65536, True, _escaped_item)
    add("numeric", "numeric-64k", 65536, False, _numeric_item)
    add("nested", "nested-64k", 65536, False, _nested_item)
    add("unicode", "unicode-64k", 65536, False, _unicode_item)
    add("mixed", "mixed-64k", 65536, False, _mixed_item)
    return specs


# --- held-out builders ------------------------------------------------------


def _api_item(i: int, rng: SplitMix64) -> Any:
    return {
        "id": f"usr_{i:06d}",
        "name": rng.choice(UNICODE),
        "email": f"user{i}@example.com",
        "active": bool(rng.bits(1)),
        "score": round(rng.uniform(0.0, 100.0), 3),
        "created": 1_600_000_000 + i,
        "tags": [rng.choice(TAGS) for _ in range(rng.below(3) + 1)],
        "meta": {
            "plan": rng.choice(("free", "pro", "team")),
            "quota": {"used": rng.below(10000), "limit": 10000},
            "region": "eu-west-1",
        },
    }


def _log_item(i: int, rng: SplitMix64) -> Any:
    return {
        "ts": 1_700_000_000_000 + i,
        "level": rng.choice(("DEBUG", "INFO", "WARN", "ERROR")),
        "service": rng.choice(("api", "worker", "scheduler", "gateway")),
        "msg": f'request {i}: "path" \\ ok\nnext',
        "ctx": {
            "trace": f"{rng.next():016x}",
            "status": rng.choice((200, 201, 204, 400, 404, 500)),
            "ms": round(rng.uniform(0.0, 250.0), 3),
        },
    }


def _geo_item(i: int, rng: SplitMix64) -> Any:
    return [
        round(rng.uniform(-180.0, 180.0), 7),
        round(rng.uniform(-90.0, 90.0), 7),
        round(rng.uniform(0.0, 4000.0), 3),
    ]


def _heldout_specs() -> list[DocSpec]:
    seed = BASE_HELDOUT_SEED
    out: list[DocSpec] = []

    def add(shape: str, name: str, target: int, ensure_ascii: bool,
            build: Callable[[SplitMix64, int], Any]) -> None:
        nonlocal seed
        seed = (seed * 0xD1342543DE82EF95 + 0x94D049BB133111EB) & MASK
        out.append(DocSpec("heldout", shape, name, target, ensure_ascii, seed, build))

    add("api", "api-64k", 65536, False, _api_item)
    add("config", "config-16k", 16384, False, None)  # replaced below
    add("geo", "geo-64k", 65536, False, _geo_item)
    add("log", "log-64k", 65536, False, _log_item)
    add("escaped", "escaped-32k", 32768, True, _escaped_item)
    add("unicode", "unicode-32k", 32768, False, _unicode_item)
    return out


def _build_config(rng: SplitMix64, target: int) -> Any:
    root: dict[str, Any] = {
        "version": 3,
        "name": "edge-gateway",
        "enabled": True,
        "regions": ["eu-west-1", "us-east-1", "ap-southeast-2"],
        "listen": {"host": "0.0.0.0", "port": 8443, "tls": True},
        "limits": {"rate": 1200, "burst": 240, "timeout_ms": 2500},
    }
    i = 0
    while True:
        root[f"service_{i:03d}"] = {
            "upstream": f"http://svc-{i}.internal:8080",
            "weight": rng.below(100) + 1,
            "retries": rng.below(6),
            "tags": [rng.choice(TAGS) for _ in range(rng.below(3) + 1)],
            "health": {
                "path": "/healthz",
                "interval_s": round(rng.uniform(1.0, 30.0), 2),
                "expect": rng.choice((200, 204)),
            },
        }
        i += 1
        if i % 8 == 0:
            encoded = json.dumps(root, ensure_ascii=False, separators=(",", ":")).encode()
            if len(encoded) >= target:
                return root


def _small_specs() -> list[DocSpec]:
    rows: list[tuple[str, Any, bool]] = [
        ("empty-object", {}, False),
        ("empty-array", [], False),
        ("true", True, False),
        ("null", None, False),
        ("int", 123, False),
        ("float", 1.5, False),
        ("string", "hello", False),
        ("object", {"a": 1, "ok": True}, False),
        ("array", [1, 2, 3], False),
        ("nested", [{"a": 1}, {"b": [True, None]}], False),
    ]
    return [
        DocSpec("small", "tiny", name, 0, ensure_ascii, BASE_BENCH_SEED + i,
                lambda _rng, _target, value=value: value)
        for i, (name, value, ensure_ascii) in enumerate(rows)
    ]


# --- serialization and generation ------------------------------------------


def encodes(spec: DocSpec, value: Any) -> bytes:
    return json.dumps(
        value,
        ensure_ascii=spec.ensure_ascii,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")


def build_spec(spec: DocSpec) -> Any:
    rng = SplitMix64(spec.seed)
    if spec.set == "small":
        value = spec.build(rng, 0)
    elif spec.shape == "config":
        value = _build_config(rng, spec.target_bytes)
    else:
        encode = lambda items: encodes(spec, items)  # noqa: E731
        value = _grow_list(lambda i: spec.build(i, rng), rng, spec.target_bytes, encode)
    return value


def all_specs() -> list[DocSpec]:
    return _bench_specs() + _heldout_specs() + _small_specs()


def render(spec: DocSpec) -> tuple[Any, bytes]:
    value = build_spec(spec)
    blob = encodes(spec, value)
    return value, blob


def manifest_row(spec: DocSpec, value: Any, blob: bytes) -> dict[str, Any]:
    records, depth = value_stats(value)
    try:
        digest = canonical_digest(value)
    except NotCanonical as exc:
        raise SystemExit(f"{spec.file}: generated value is not canonical: {exc}") from None
    return {
        "file": spec.file,
        "set": spec.set,
        "shape": spec.shape,
        "target_bytes": spec.target_bytes,
        "bytes": len(blob),
        "sha256": hashlib.sha256(blob).hexdigest(),
        "records": records,
        "max_depth": depth,
        "value_sha256": digest,
        "ensure_ascii": int(spec.ensure_ascii),
        "seed": f"0x{spec.seed:016X}",
    }


def generate(out_dir: Path, manifest_path: Path, force: bool = False) -> str:
    out_dir.mkdir(parents=True, exist_ok=True)
    rows: list[dict[str, Any]] = []
    for spec in all_specs():
        path = out_dir / spec.file
        value, blob = render(spec)
        row = manifest_row(spec, value, blob)
        if path.exists() and not force and path.read_bytes() != blob:
            raise SystemExit(
                f"{path} exists with different bytes; pass --force to regenerate"
            )
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(blob)
        rows.append(row)
    text = render_manifest(rows)
    manifest_path.write_text(text)
    return hashlib.sha256(text.encode()).hexdigest()


def render_manifest(rows: Iterable[dict[str, Any]]) -> str:
    lines = ["\t".join(MANIFEST_COLUMNS)]
    for row in rows:
        lines.append("\t".join(str(row[col]) for col in MANIFEST_COLUMNS))
    return "\n".join(lines) + "\n"


def read_manifest(manifest_path: Path) -> list[dict[str, str]]:
    raw = manifest_path.read_text()
    lines = raw.splitlines()
    if not lines:
        raise SystemExit(f"{manifest_path}: empty manifest")
    header = lines[0].split("\t")
    if tuple(header) != MANIFEST_COLUMNS:
        raise SystemExit(
            f"{manifest_path}: unexpected manifest header {header!r}; "
            f"expected {list(MANIFEST_COLUMNS)!r}"
        )
    rows = []
    for lineno, line in enumerate(lines[1:], start=2):
        fields = line.split("\t")
        if len(fields) != len(MANIFEST_COLUMNS):
            raise SystemExit(f"{manifest_path}:{lineno}: {len(fields)} fields")
        rows.append(dict(zip(MANIFEST_COLUMNS, fields)))
    return rows


def verify(out_dir: Path, manifest_path: Path) -> list[dict[str, str]]:
    rows = read_manifest(manifest_path)
    specs = {spec.file: spec for spec in all_specs()}
    errors: list[str] = []
    if len(rows) != len(specs):
        errors.append(f"manifest has {len(rows)} rows, generator has {len(specs)}")
    for row in rows:
        name = row["file"]
        spec = specs.get(name)
        if spec is None:
            errors.append(f"{name}: manifest row has no generator spec")
            continue
        path = out_dir / name
        if not path.exists():
            errors.append(f"{name}: missing file {path}")
            continue
        value, expected = render(spec)
        actual = path.read_bytes()
        if actual != expected:
            errors.append(f"{name}: bytes differ from the generator")
            continue
        want = manifest_row(spec, value, expected)
        for col in MANIFEST_COLUMNS:
            if row[col] != str(want[col]):
                errors.append(f"{name}: {col} is {row[col]!r}, expected {want[col]!r}")
    if errors:
        raise SystemExit("corpus verification failed:\n  " + "\n  ".join(errors))
    return rows


def load_rows(out_dir: Path, manifest_path: Path) -> list[dict[str, Any]]:
    rows = verify(out_dir, manifest_path)
    for row in rows:
        row["bytes"] = int(row["bytes"])
        row["records"] = int(row["records"])
        row["max_depth"] = int(row["max_depth"])
        row["target_bytes"] = int(row["target_bytes"])
    return rows


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="bench.corpus")
    sub = parser.add_subparsers(dest="cmd", required=True)
    for cmd in ("generate", "verify", "digest"):
        p = sub.add_parser(cmd)
        p.add_argument("--out", type=Path, required=True)
        p.add_argument("--manifest", type=Path, required=True)
        if cmd == "generate":
            p.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)
    if args.cmd == "generate":
        digest = generate(args.out, args.manifest, args.force)
        print(f"manifest sha256 {digest}")
        return 0
    if args.cmd == "verify":
        rows = verify(args.out, args.manifest)
        print(f"verified {len(rows)} documents in {args.out}")
        return 0
    rows = read_manifest(args.manifest)
    print(hashlib.sha256(args.manifest.read_bytes()).hexdigest())
    for row in rows:
        print(f"{row['file']}\t{row['bytes']}\t{row['value_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
