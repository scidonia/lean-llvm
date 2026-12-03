#!/usr/bin/env python3
"""The frozen remeasurement corpus: six documents from fixed seeds.

This is the corpus for a competitive re-measurement of the JSON entry.  It is
frozen before any tuning: the bytes are pinned by the manifest this script
writes and by ``FROZEN`` below, so a regeneration that differs is a failure
rather than a new baseline.

The corpus is named ``remeasure-2026-12``.  It is not the historical held-out
ten.  The six held-out documents and four one-MiB shapes the first competitive
gate measured are history -- they stay in that record and are not regenerated
here; this corpus has its own document names, record vocabulary, sizes and
seeds.  No timing, ratio or host claim is part of this file.

Determinism
-----------
Every document is drawn from a splitmix64 stream seeded by a 64-bit constant,
implemented here rather than taken from the host: no wall clock, no process
randomness, no environment, no locale, no directory order.  Documents are JSON
arrays of whole records padded with ASCII spaces inside the array, so each file
is exactly its nominal size and no record is truncated.

Decimal numbers are spliced as fixed text through the ``@@N<units>_<decimals>@@``
token, so no host or interpreter float formatting is involved: the bytes of a
decimal are decided by integer arithmetic.  The one escaped astral character is
spliced the same way, from a placeholder to fixed ``\\uXXXX`` escape text, so the
document stays raw UTF-8 everywhere else.

The manifest records, for each document, its byte count and sha256, both
computed by re-reading the written file.  Regeneration must reproduce the
manifest byte for byte; ``--verify`` compares a materialised directory with
``FROZEN`` and with the manifest's own sha256.

Usage:
    gen.py --out DIR        write the six documents and manifest.tsv
    gen.py --verify DIR     check DIR against FROZEN and the manifest sha256

The output directory is intentionally not the directory holding this script:
the corpus bytes are materialised outside the tree and pinned by hash, while
this generator and the manifest table are what the tree tracks.  Exit status is
0 on success, 2 on a bad argument, an unwritable output or a verification
mismatch.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

MASK = (1 << 64) - 1

CORPUS_NAME = "remeasure-2026-12"

# "N9REMEAS" as a 64-bit constant.  The corpus is a fresh stream, not the
# flat-corpus generator's 0x5EEDF1A7C0DE0000.
SEED_BASE = 0x4E3952454D454153
SEED_STEP = 0x9E3779B97F4A7C15

# The reference release limits (LeanLLVM.JSON.Limits.default).  A document
# outside any of them would be refused before any measurement.
MAX_INPUT = 1048576
MAX_DEPTH = 128
MAX_TOKENS = 1048576

# A decimal spliced as text: the JSON string "@@N1299_2@@" becomes 12.99.
NUM_TOKEN = re.compile(rb'"@@N(-?\d+)_(\d)@@"')

# The raw-UTF-8 placeholder for the one escaped astral character, and the fixed
# escape text that replaces it after rendering.
PAIR_TOKEN = "\ue001astral\ue001"
PAIR_BYTES = b"\\ud83e\\uddcd"

WORDS = (
    "amber", "basalt", "cobalt", "dune", "ember", "fjord", "garnet",
    "harbor", "indigo", "juniper", "kelp", "larch", "marl", "napier",
)
BRANDS = ("northwind", "lumen", "atlas", "verity", "quarry", "orchard")
CATEGORIES = ("hardware", "linen", "optics", "outdoor", "stationery", "lighting")
CURRENCIES = ("EUR", "USD", "GBP", "JPY")
REGIONS = ("eu-west", "eu-north", "us-east", "us-west", "ap-south", "ap-northeast")
SERVICES = ("ingest", "render", "search", "billing", "notify", "archive")
MODES = ("strict", "lenient", "observe")
ESC_FRAGS = (
    'quote " inside',
    "backslash \\ inside",
    "tab\tinside",
    "newline\ninside",
    "return\rinside",
    "bell\x07inside",
    "formfeed\x0cinside",
    "vtab\x0binside",
    "nul\x00inside",
    "del\x7finside",
    "cafe\u0301",
    "omega \u03a9",
)
# Raw UTF-8 vocabulary for the locales document.  It shares no entry with the
# historical unicode document's list.
UNICODE = (
    "Stra\u00dfe", "\u0395\u03bb\u03bb\u03b7\u03bd\u03b9\u03ba\u03ac",
    "\u6f22\u5b57", "\u306b\u307b\u3093\u3054", "\uc870\uc120\uc5b4",
    "\u05e2\u05d1\u05e8\u05d9\u05ea", "\u0641\u0627\u0631\u0633\u06cc",
    "\u0939\u093f\u0928\u094d\u0926\u0940", "\u0e44\u0e17\u0e22",
    "\u10e5\u10d0\u10e0\u10d7\u10e3\u10da\u10d8", "\u16a0\u16a2\u16a6",
    "\U0001f643", "\U0001f9ed", "e\u0301", "\u00f1", "\u00df",
)
LOCALES = (
    "de-DE", "el-GR", "ja-JP", "ko-KR", "he-IL", "fa-IR", "hi-IN",
    "th-TH", "ka-GE",
)


class SplitMix64:
    """The fixed stream every document is drawn from, independent of the host."""

    def __init__(self, seed: int) -> None:
        self.state = seed & MASK

    def next(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return (z ^ (z >> 31)) & MASK

    def below(self, n: int) -> int:
        return self.next() % n

    def choice(self, seq):
        return seq[self.below(len(seq))]


def fixed(units: int, decimals: int) -> str:
    """A decimal from an integer, by integer arithmetic only."""
    sign = "-" if units < 0 else ""
    mag = abs(units)
    scale = 10**decimals
    return "%s%d.%0*d" % (sign, mag // scale, decimals, mag % scale)


def num_token(units: int, decimals: int) -> str:
    """A JSON string the renderer replaces with the decimal ``units``."""
    return "@@N%d_%d@@" % (units, decimals)


def _num_repl(match) -> bytes:
    return fixed(int(match.group(1)), int(match.group(2))).encode("ascii")


def catalog_record(rng: SplitMix64, i: int):
    """A product row: identifiers, a price, dimensions, a category list."""
    return {
        "sku": "SKU-%06d" % (i * 7 + 100003),
        "title": " ".join(rng.choice(WORDS) for _ in range(2 + rng.below(4))),
        "brand": rng.choice(BRANDS),
        "price": num_token(150 + rng.below(900000), 2),
        "currency": rng.choice(CURRENCIES),
        "in_stock": rng.below(4) != 0,
        "stock": 1 + rng.below(600),
        "categories": [rng.choice(CATEGORIES) for _ in range(rng.below(4))],
        "dimensions": {
            "width_mm": 10 + rng.below(900),
            "height_mm": 10 + rng.below(900),
            "depth_mm": 5 + rng.below(400),
        },
    }


def settings_record(rng: SplitMix64, i: int):
    """A service configuration: nested objects, booleans, arrays of routes."""
    return {
        "service": rng.choice(SERVICES),
        "mode": rng.choice(MODES),
        "replicas": 1 + rng.below(12),
        "flags": {
            "cache": rng.below(2) == 0,
            "trace": rng.below(3) == 0,
            "compress": rng.below(2) == 0,
        },
        "limits": {
            "rps": rng.choice((50, 100, 250, 500, 1000, 2000)),
            "burst": rng.choice((10, 25, 50, 100)),
            "timeout_ms": rng.choice((250, 500, 1000, 2000, 5000)),
        },
        "routes": [
            {
                "path": "/v%d/%s" % (1 + rng.below(3), rng.choice(WORDS)),
                "weight": 1 + rng.below(100),
            }
            for _ in range(1 + rng.below(4))
        ],
        "fallbacks": [rng.choice(REGIONS) for _ in range(rng.below(3))],
    }


def escapes_record(rng: SplitMix64, i: int):
    """Strings dense with quote, backslash, control and \\uXXXX escapes."""
    text = " ".join(rng.choice(ESC_FRAGS) for _ in range(3 + rng.below(6)))
    return {
        "pattern": text,
        "replacement": rng.choice(('\\"', "\\\\", "\\n\\t", "\\u00e9", "\\u0000")),
        "note": "row=%d %s" % (i, rng.choice(ESC_FRAGS)),
    }


def coords_record(rng: SplitMix64, i: int):
    """A geographic point: three fixed-decimal numbers in a small object."""
    return {
        "lat": num_token(rng.below(1800001) - 900000, 4),
        "lon": num_token(rng.below(3600001) - 1800000, 4),
        "alt_m": num_token(rng.below(90000) - 40000, 1),
    }


def sessions_record(rng: SplitMix64, i: int):
    """A session event: timestamp, identifiers, status, a duration."""
    return {
        "id": "sess-%012x" % rng.next(),
        "ts": "2026-12-%02dT%02d:%02d:%02dZ"
        % (1 + (i // 28800) % 28, (i // 1200) % 24, (i // 60) % 60, i % 60),
        "user": 100000 + rng.below(900000),
        "route": "/v%d/%s" % (1 + rng.below(3), rng.choice(WORDS)),
        "status": rng.choice(
            (200, 201, 204, 304, 400, 401, 403, 404, 409, 429, 500, 503)
        ),
        "ms": rng.below(60000),
        "retries": rng.below(5),
        "closed": rng.below(5) != 0,
    }


def locales_record(rng: SplitMix64, i: int):
    """Multi-byte and astral strings, written as raw UTF-8."""
    return {
        "id": i,
        "locale": rng.choice(LOCALES),
        "label": rng.choice(UNICODE),
        "message": " ".join(rng.choice(UNICODE) for _ in range(2 + rng.below(5))),
        "escaped_pair": PAIR_TOKEN,
        "combined": "e\u0301",
        "tag": "u-%d" % i,
    }


# name, nominal bytes, record builder, ensure_ascii, post-render substitutions
DOCUMENTS = (
    ("catalog-48k.json", 49152, catalog_record, True, ()),
    ("settings-12k.json", 12288, settings_record, True, ()),
    ("escapes-24k.json", 24576, escapes_record, True, ()),
    ("coords-48k.json", 49152, coords_record, True, ()),
    ("sessions-48k.json", 49152, sessions_record, True, ()),
    ("locales-24k.json", 24576, locales_record, False,
     ((PAIR_TOKEN.encode("utf-8"), PAIR_BYTES),)),
)


def render(builder, target: int, seed: int, ensure_ascii: bool, subs=()) -> bytes:
    """A root array of whole records, exact size, ASCII spaces as the pad."""
    rng = SplitMix64(seed)
    avail = target - 2
    parts = []
    used = 0
    i = 0
    while True:
        record = json.dumps(
            builder(rng, i),
            ensure_ascii=ensure_ascii,
            separators=(",", ":"),
            allow_nan=False,
        ).encode("utf-8")
        for old, new in subs:
            record = record.replace(old, new)
        record = NUM_TOKEN.sub(_num_repl, record)
        extra = len(record) + (1 if parts else 0)
        if used + extra > avail:
            break
        parts.append(record)
        used += extra
        i += 1
    if not parts:
        raise ValueError("%s: no record fits in %d bytes" % (builder.__name__, target))
    doc = b"[" + b",".join(parts) + b" " * (avail - used) + b"]"
    if len(doc) != target:
        raise ValueError(
            "%s: rendered %d bytes, wanted %d" % (builder.__name__, len(doc), target)
        )
    return doc


class _Close:
    __slots__ = ()


class _Key:
    __slots__ = ()


_CLOSE = _Close()
_KEY = _Key()


def _reject_constant(name: str):
    raise ValueError("non-JSON constant %s" % name)


def check_document(data: bytes, name: str) -> None:
    """Validate a written document against the release limits.

    The document is re-parsed with the standard library and walked
    independently of the record builders, so the limits are checked against
    the bytes rather than against the generator's intent.
    """
    try:
        value = json.loads(data.decode("utf-8"), parse_constant=_reject_constant)
    except (UnicodeDecodeError, ValueError) as exc:
        raise ValueError("%s: not JSON: %s" % (name, exc)) from exc
    count = 0
    depth = 0
    max_depth = 0
    stack = [value]
    while stack:
        item = stack.pop()
        if item is _CLOSE:
            depth -= 1
            count += 1
            continue
        if item is _KEY:
            count += 1
            continue
        if isinstance(item, list):
            count += 1
            depth += 1
            if depth > max_depth:
                max_depth = depth
            stack.append(_CLOSE)
            stack.extend(reversed(item))
        elif isinstance(item, dict):
            count += 1
            depth += 1
            if depth > max_depth:
                max_depth = depth
            stack.append(_CLOSE)
            for key, member in reversed(list(item.items())):
                stack.append(member)
                stack.append(_KEY)
        elif item is None or isinstance(item, (bool, int, float, str)):
            # Decimals are parsed as floats only here, after the bytes exist;
            # the generator itself never formats a float.
            count += 1
        else:
            raise ValueError("%s: unexpected value type %r" % (name, type(item).__name__))
    if max_depth > MAX_DEPTH:
        raise ValueError("%s: depth %d exceeds %d" % (name, max_depth, MAX_DEPTH))
    if count > MAX_TOKENS:
        raise ValueError("%s: %d tokens exceeds %d" % (name, count, MAX_TOKENS))


def manifest_text(rows) -> str:
    lines = ["name\tbytes\tsha256"]
    lines.extend("%s\t%d\t%s" % row for row in rows)
    return "\n".join(lines) + "\n"


def corpus_rows(out: Path):
    """Measure each written file by re-reading it, never by trusting the builder."""
    rows = []
    for name, target, _builder, _ascii, _subs in DOCUMENTS:
        path = out / name
        try:
            data = path.read_bytes()
        except OSError as exc:
            raise ValueError("%s: %s" % (name, exc)) from exc
        if len(data) != target:
            raise ValueError(
                "%s: %d bytes, nominal size %d" % (name, len(data), target)
            )
        check_document(data, name)
        rows.append((name, len(data), hashlib.sha256(data).hexdigest()))
    return rows


# The frozen manifest, computed from the first generation and pasted here.
# `--out` must reproduce it exactly; `--verify` reads it back.
FROZEN = (
    ("catalog-48k.json", 49152,
     "0dbd84323fcb76f57818e399e7d44afe8f84574bde2439bd73bf07aecd2f1a14"),
    ("settings-12k.json", 12288,
     "501ffa778d737bc5fc17f5d9431782c05ec177d3539d74621cb118c0d589e36d"),
    ("escapes-24k.json", 24576,
     "b101a803e68b9d43eeb54754e2c21b9582f466f57672dedc7bd9a2c3c657feb1"),
    ("coords-48k.json", 49152,
     "15aea9f44418144ae7f3d6092b4fe89d17ccc6d972e68fe65851347c21de50aa"),
    ("sessions-48k.json", 49152,
     "460a58a00cf80148399a7f86477b65f44234e404841507452211061bb0a79fc5"),
    ("locales-24k.json", 24576,
     "56dcd0b1e05c0ce793eeeadc698fc0b0e7471c3232bdb82b00cdfa4af2bd7ca6"),
)

FROZEN_MANIFEST_SHA256 = (
    "7f78a8242c8c82a5f323421e0b57604def8424639743b8734452090b45fcc9dd"
)


def write_corpus(out: Path) -> int:
    for name, target, _builder, _ascii, _subs in DOCUMENTS:
        if target > MAX_INPUT:
            print(
                "gen: %s: nominal size %d exceeds %d" % (name, target, MAX_INPUT),
                file=sys.stderr,
            )
            return 2
    for index, (name, target, builder, ensure_ascii, subs) in enumerate(DOCUMENTS):
        seed = (SEED_BASE + index * SEED_STEP) & MASK
        doc = render(builder, target, seed, ensure_ascii, subs)
        try:
            (out / name).write_bytes(doc)
        except OSError as exc:
            print("gen: %s" % exc, file=sys.stderr)
            return 2
    try:
        measured = corpus_rows(out)
    except ValueError as exc:
        print("gen: %s" % exc, file=sys.stderr)
        return 2
    manifest = out / "manifest.tsv"
    try:
        manifest.write_bytes(manifest_text(measured).encode("ascii"))
    except OSError as exc:
        print("gen: %s" % exc, file=sys.stderr)
        return 2
    digest = hashlib.sha256(manifest.read_bytes()).hexdigest()
    print("\n".join(manifest_text(measured).splitlines()))
    print("corpus: %s" % CORPUS_NAME)
    print("manifest sha256: %s" % digest)
    if FROZEN and tuple(measured) != FROZEN:
        print("gen: generated rows differ from FROZEN", file=sys.stderr)
        return 2
    if FROZEN and digest != FROZEN_MANIFEST_SHA256:
        print(
            "gen: manifest sha256 %s differs from FROZEN_MANIFEST_SHA256" % digest,
            file=sys.stderr,
        )
        return 2
    return 0


def verify_corpus(out: Path) -> int:
    if not FROZEN or not FROZEN_MANIFEST_SHA256:
        print("gen: the manifest is not frozen", file=sys.stderr)
        return 2
    manifest = out / "manifest.tsv"
    if not manifest.is_file():
        print("gen: %s: no manifest.tsv" % out, file=sys.stderr)
        return 2
    data = manifest.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != FROZEN_MANIFEST_SHA256:
        print(
            "gen: manifest sha256 %s, frozen %s"
            % (digest, FROZEN_MANIFEST_SHA256),
            file=sys.stderr,
        )
        return 2
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError as exc:
        print("gen: manifest is not ASCII: %s" % exc, file=sys.stderr)
        return 2
    expected = manifest_text(FROZEN)
    if text != expected:
        print("gen: manifest rows differ from FROZEN", file=sys.stderr)
        return 2
    expected_names = {row[0] for row in FROZEN}
    for name, size, sha in FROZEN:
        path = out / name
        try:
            got = path.read_bytes()
        except OSError as exc:
            print("gen: %s" % exc, file=sys.stderr)
            return 2
        if len(got) != size:
            print(
                "gen: %s: %d bytes, frozen %d" % (name, len(got), size),
                file=sys.stderr,
            )
            return 2
        got_sha = hashlib.sha256(got).hexdigest()
        if got_sha != sha:
            print("gen: %s: sha256 %s, frozen %s" % (name, got_sha, sha), file=sys.stderr)
            return 2
        print("VERIFY %s bytes=%d sha256=%s ok" % (name, size, sha))
    extra = sorted(p.name for p in out.glob("*.json") if p.name not in expected_names)
    if extra:
        print("gen: unexpected documents: %s" % ", ".join(extra), file=sys.stderr)
        return 2
    print(
        "VERIFIED corpus=%s docs=%d bytes=%d manifest_sha256=%s"
        % (
            CORPUS_NAME,
            len(FROZEN),
            sum(row[1] for row in FROZEN),
            digest,
        )
    )
    return 0


def main(argv) -> int:
    parser = argparse.ArgumentParser(description="materialize and verify the %s corpus" % CORPUS_NAME)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", help="output directory to write")
    group.add_argument("--verify", help="directory to check against the frozen manifest")
    args = parser.parse_args(argv)
    if args.out is not None:
        out = Path(args.out)
        try:
            out.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            print("gen: %s" % exc, file=sys.stderr)
            return 2
        return write_corpus(out)
    return verify_corpus(Path(args.verify))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
