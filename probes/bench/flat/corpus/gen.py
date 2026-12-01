#!/usr/bin/env python3
"""The ten-document corpus the flat structural benchmark measures.

Every document is generated from a fixed seed by a splitmix64 stream, so two
runs on two interpreters produce byte-identical files.  Each document is a JSON
array at its root; records are emitted whole until the next one no longer fits,
and the remaining bytes inside the array are ASCII spaces.  Nothing is ever
truncated, and every file is exactly its nominal size.

The manifest beside the documents records, for each file, its byte count, its
sha256, and the tag count and digest of the shared structural contract, whose
tags are the ASCII bytes the repository's fold uses
(``LeanLLVM/JSON/StructuralSummary.lean``):

    tag        byte
    obj_open   0x7B  {
    obj_close  0x7D  }
    arr_open   0x5B  [
    arr_close  0x5D  ]
    key        0x6B  k
    string     0x22  "
    number     0x23  #
    true       0x74  t
    false      0x66  f
    null       0x6E  n

Tags are emitted in document order, pre-order: an object emits ``obj_open``,
then for each member ``key`` followed by the member's value tags, then
``obj_close``; an array emits ``arr_open``, its values, ``arr_close``; a scalar
emits its own tag.  Strings and numbers contribute their tag only.  The digest
is FNV-1a 64 over the tag bytes, seed 0xcbf29ce484222325, prime
0x100000001b3.  Count includes keys.

The manifest is computed by re-reading each written file and walking the value
the standard library parses from it -- a traversal independent of the
generator's record shapes, and independent of every C arm.

Beside the documents, ``refusals/`` holds the acceptance differential: small
documents whose expected outcome is accept, refuse, or -- for the BOM that RFC
8259 leaves to the implementation -- record, with the expected class in
``refusals/refusals.tsv``.  It is not timed.

Usage:
    gen.py [--out DIR]

The default output directory is the directory holding this script.  Exit status
is 0 on success and 2 on a bad argument or an unwritable output.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

MASK = (1 << 64) - 1

TAG_OBJ_OPEN = 0x7B
TAG_OBJ_CLOSE = 0x7D
TAG_ARR_OPEN = 0x5B
TAG_ARR_CLOSE = 0x5D
TAG_KEY = 0x6B
TAG_STRING = 0x22
TAG_NUMBER = 0x23
TAG_TRUE = 0x74
TAG_FALSE = 0x66
TAG_NULL = 0x6E

FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x100000001B3

# The reference parser's release limits (`LeanLLVM.JSON.Parse.Limits.default`).
# A document outside either bound would be refused before it was compared.
MAX_DEPTH = 128
MAX_TOKENS = 1048576

SEED_BASE = 0x5EEDF1A7C0DE0000
SEED_STEP = 0x9E3779B97F4A7C15

WORDS = (
    "alpha", "bravo", "charlie", "delta", "echo", "foxtrot", "golf",
    "hotel", "india", "juliet", "kilo", "lima", "mike", "november",
)
RESOURCES = ("users", "orders", "invoices", "sessions", "events", "projects")
SERVICES = ("gateway", "auth", "billing", "search", "ingest", "scheduler")
LEVELS = ("trace", "debug", "info", "warn", "error")
ESC_FRAGS = (
    'quote " here',
    "slash \\ here",
    "tab\there",
    "newline\nhere",
    "return\rhere",
    "bell\x07here",
    "backspace\bhere",
    "formfeed\fhere",
    "acute caf\u00e9",
    "omega \u03a9",
    "ctrl \x01\x02\x1f",
)
UNICODE = (
    "caf\u00e9", "na\u00efve", "\u0395\u03bb\u03bb\u03ac\u03b4\u03b1",
    "\u65e5\u672c\u8a9e", "\ud55c\uad6d\uc5b4", "\u041f\u0440\u0438\u0432\u0435\u0442",
    "\u0645\u0631\u062d\u0628\u0627", "\U0001f642", "\U0001f680",
    "\U0001d11e", "e\u0301", "\u03a9", "\u00f1", "\u4e2d\u6587\u6d4b\u8bd5",
)

# A private-use placeholder replaced, after the record is serialized, by the
# JSON escape text of a surrogate pair.  It keeps the Unicode document raw
# UTF-8 everywhere else while still carrying one escaped astral character.
PAIR_TOKEN = "\ue000escaped-pair\ue000"
PAIR_BYTES = b"\\ud83d\\ude00"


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


def api_record(rng: SplitMix64, i: int):
    """A REST-shaped response object: identifiers, strings, numbers, a body."""
    resource = rng.choice(RESOURCES)
    body = None
    if rng.below(4) != 0:
        body = {
            "page": 1 + rng.below(64),
            "limit": rng.choice((10, 25, 50, 100)),
            "sort": rng.choice(("asc", "desc")),
            "fields": [
                rng.choice(("id", "name", "status", "created_at", "owner"))
                for _ in range(1 + rng.below(4))
            ],
        }
    return {
        "id": 1000 + i,
        "resource": resource,
        "method": rng.choice(("GET", "POST", "PUT", "DELETE", "PATCH")),
        "status": rng.choice((200, 201, 204, 304, 400, 401, 404, 409, 422, 500, 503)),
        "path": "/api/v1/%s/%d" % (resource, rng.below(1000000)),
        "latency_ms": rng.below(20000) / 100.0,
        "cached": rng.below(2) == 0,
        "tags": [
            rng.choice(("prod", "staging", "edge", "mobile", "web", "batch"))
            for _ in range(rng.below(4))
        ],
        "body": body,
    }


def config_record(rng: SplitMix64, i: int):
    """A service configuration: nested objects, arrays, booleans and numbers."""
    return {
        "service": rng.choice(SERVICES),
        "enabled": rng.below(2) == 0,
        "listen": {
            "host": rng.choice(("0.0.0.0", "127.0.0.1", "::1")),
            "port": rng.choice((80, 443, 8080, 8443, 9090)),
        },
        "limits": {
            "cpu": rng.choice((0.5, 1, 2, 4, 8)),
            "memory_mb": rng.choice((128, 256, 512, 1024, 2048)),
            "timeout_s": rng.choice((5, 10, 30, 60, 120)),
        },
        "features": [
            rng.choice(("cache", "retry", "tls", "compress", "ratelimit", "audit"))
            for _ in range(rng.below(4))
        ],
        "upstreams": [
            {
                "host": "10.%d.%d.%d" % (rng.below(256), rng.below(256), 1 + rng.below(254)),
                "weight": 1 + rng.below(10),
            }
            for _ in range(1 + rng.below(3))
        ],
        "retry": {
            "attempts": 1 + rng.below(5),
            "backoff_ms": [rng.below(500) for _ in range(rng.below(4))],
        },
    }


def escaped_record(rng: SplitMix64, i: int):
    """Strings dense with quote, backslash, control and \\uXXXX escapes."""
    text = " ".join(rng.choice(ESC_FRAGS) for _ in range(3 + rng.below(6)))
    return {
        "pattern": text,
        "replacement": rng.choice(('\\"', "\\\\", "\\n\\t", "\\u00e9")),
        "note": "id=%d %s" % (i, rng.choice(ESC_FRAGS)),
    }


def geo_record(rng: SplitMix64, i: int):
    """A coordinate pair: two four-decimal numbers."""
    lon = (rng.below(3600000) - 1800000) / 10000.0
    lat = (rng.below(1800000) - 900000) / 10000.0
    return [lon, lat]


def log_record(rng: SplitMix64, i: int):
    """A structured log record: timestamp, message, identifiers, a duration."""
    ts = "2026-11-%02dT%02d:%02d:%02d.%03dZ" % (
        1 + (i // 86400) % 28,
        (i // 3600) % 24,
        (i // 60) % 60,
        i % 60,
        (i * 37) % 1000,
    )
    return {
        "ts": ts,
        "level": rng.choice(LEVELS),
        "service": rng.choice(SERVICES),
        "trace": "%016x" % rng.next(),
        "span": rng.below(100000),
        "msg": " ".join(rng.choice(WORDS) for _ in range(3 + rng.below(6))),
        "dur_ms": rng.below(100000) / 1000.0,
        "ok": rng.below(5) != 0,
        "attempt": 1 + rng.below(3),
    }


def unicode_record(rng: SplitMix64, i: int):
    """Multi-byte and astral strings, written as raw UTF-8."""
    return {
        "id": i,
        "name": rng.choice(UNICODE),
        "text": " ".join(rng.choice(UNICODE) for _ in range(2 + rng.below(5))),
        "emoji": rng.choice(("\U0001f642", "\U0001f680", "\U0001d11e", "\U0001f9ea")),
        "combining": "e\u0301",
        "escaped_pair": PAIR_TOKEN,
        "tag": "u-%d" % i,
    }


def dense_record(rng: SplitMix64, i: int):
    """A small object, repeated many times."""
    return {"id": i, "ok": rng.below(2) == 0, "n": None}


def nested_record(rng: SplitMix64, i: int):
    """A 64-deep array with a number at the leaf; the root array adds one."""
    value = 0
    for _ in range(64):
        value = [value]
    return value


def numeric_record(rng: SplitMix64, i: int):
    """One numeric scalar from a mixed integer/decimal stream."""
    kind = rng.below(5)
    if kind == 0:
        return i * 37 - 5000
    if kind == 1:
        return -i - 1
    if kind == 2:
        return rng.below(1000000) / 8.0
    if kind == 3:
        return 10**15 + i
    return rng.below(255) - 128


# name, nominal bytes, record builder, ensure_ascii, post-render substitutions
DOCUMENTS = (
    ("api-64k", 65536, api_record, True, ()),
    ("config-16k", 16384, config_record, True, ()),
    ("escaped-32k", 32768, escaped_record, True, ()),
    ("geo-64k", 65536, geo_record, True, ()),
    ("log-64k", 65536, log_record, True, ()),
    ("unicode-32k", 32768, unicode_record, False,
     ((PAIR_TOKEN.encode("utf-8"), PAIR_BYTES),)),
    ("dense-1m", 1048576, dense_record, True, ()),
    ("escaped-1m", 1048576, escaped_record, True, ()),
    ("nested-1m", 1048576, nested_record, True, ()),
    ("numeric-1m", 1048576, numeric_record, True, ()),
)


def render(builder, target: int, seed: int, ensure_ascii: bool, subs=()) -> bytes:
    """A root array of whole records, exact size, spaces as the final pad."""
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
        extra = len(record) + (1 if parts else 0)
        if used + extra > avail:
            break
        parts.append(record)
        used += extra
        i += 1
    if not parts:
        raise ValueError("no record fits in %d bytes" % target)
    doc = b"[" + b",".join(parts) + b" " * (avail - used) + b"]"
    if len(doc) != target:
        raise ValueError("%s: rendered %d bytes, wanted %d" % (builder.__name__, len(doc), target))
    return doc


class _Close:
    __slots__ = ("tag",)

    def __init__(self, tag: int) -> None:
        self.tag = tag


class _Key:
    __slots__ = ("text",)

    def __init__(self, text: str) -> None:
        self.text = text


def walk_tags(value):
    """Return (tag count, FNV-1a 64 digest, maximum structural depth)."""
    count = 0
    digest = FNV_OFFSET
    depth = 0
    max_depth = 0
    stack = [value]
    while stack:
        v = stack.pop()
        if isinstance(v, _Close):
            depth -= 1
            tag = v.tag
        elif isinstance(v, _Key):
            tag = TAG_KEY
        else:
            tag = None
        if tag is None:
            if v is None:
                tag = TAG_NULL
            elif v is True:
                tag = TAG_TRUE
            elif v is False:
                tag = TAG_FALSE
            elif isinstance(v, (int, float)):
                tag = TAG_NUMBER
            elif isinstance(v, str):
                tag = TAG_STRING
            elif isinstance(v, list):
                tag = TAG_ARR_OPEN
                depth += 1
                if depth > max_depth:
                    max_depth = depth
                stack.append(_Close(TAG_ARR_CLOSE))
                for item in reversed(v):
                    stack.append(item)
            elif isinstance(v, dict):
                tag = TAG_OBJ_OPEN
                depth += 1
                if depth > max_depth:
                    max_depth = depth
                stack.append(_Close(TAG_OBJ_CLOSE))
                for key, item in reversed(list(v.items())):
                    stack.append(item)
                    stack.append(_Key(key))
            else:
                raise ValueError("unexpected value type %r" % (type(v).__name__,))
        count += 1
        digest = ((digest ^ tag) * FNV_PRIME) & MASK
    return count, digest, max_depth


def _reject_constant(name: str):
    raise ValueError("non-JSON constant %s" % name)


def corpus_row(path: Path, target: int):
    """Measure one written file, re-parsing it rather than trusting the builder."""
    data = path.read_bytes()
    if len(data) != target:
        raise ValueError("%s: %d bytes, manifest target %d" % (path.name, len(data), target))
    value = json.loads(data.decode("utf-8"), parse_constant=_reject_constant)
    count, digest, max_depth = walk_tags(value)
    if max_depth > MAX_DEPTH:
        raise ValueError("%s: depth %d exceeds %d" % (path.name, max_depth, MAX_DEPTH))
    if count > MAX_TOKENS:
        raise ValueError("%s: %d tags exceeds %d" % (path.name, count, MAX_TOKENS))
    return {
        "name": path.name,
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "tags": count,
        "digest": "%016x" % digest,
    }


# The acceptance differential: small documents whose expected outcome is not a
# measurement.  `expected` is accept, refuse, or record; `record` marks a
# document (the BOM) whose verdict RFC 8259 leaves to the implementation, so
# the three actors' answers are compared with each other rather than with a
# predeclared one.
REFUSALS = (
    ("utf8-overlong-2byte", b'["\xc0\xaf"]', "refuse", "bad UTF-8"),
    ("utf8-overlong-3byte", b'["\xe0\x80\x80"]', "refuse", "bad UTF-8"),
    ("utf8-cesu8-pair", b'["\xed\xa0\xbd\xed\xb8\x80"]', "refuse", "bad UTF-8"),
    ("utf8-raw-surrogate", b'["\xed\xa0\x80"]', "refuse", "bad UTF-8"),
    ("utf8-truncated-2byte", b'["\xc3', "refuse", "truncated"),
    ("utf8-truncated-4byte", b'["\xf0\x9f\x99', "refuse", "truncated"),
    ("utf8-lead-f5", b'["\xf5\x80\x80\x80"]', "refuse", "bad UTF-8"),
    ("utf8-lead-ff", b'["\xff"]', "refuse", "bad UTF-8"),
    ("utf8-noncharacter-fdd0", b'["\xef\xb7\x90"]', "refuse", "noncharacter"),
    ("utf8-noncharacter-ffff", b'["\xef\xbf\xbf"]', "refuse", "noncharacter"),
    # A three-byte lead 0xEE followed by two continuations and an ASCII byte:
    # U+E3FF then `~`, clean.  Reading the 0xEE lead as four bytes consumes the
    # next character's first byte and invents a noncharacter.
    ("utf8-ee-clean", b'["\xee\x8f\xbf~"]', "accept", "-"),
    # U+E000 then U+FFFE: the noncharacter's lead is byte 5 of the document.
    # Reading the 0xEE lead as four bytes lands on U+FFFE's first continuation
    # and misses the noncharacter.
    ("utf8-ee-noncharacter", b'["\xee\x80\x80\xef\xbf\xbe"]', "refuse", "noncharacter"),
    ("escape-noncharacter-fdd0", b'["\\uFDD0"]', "refuse", "noncharacter"),
    ("escape-noncharacter-ffff", b'["\\uFFFF"]', "refuse", "noncharacter"),
    ("escape-lone-high", b'["\\uD800"]', "refuse", "lone surrogate"),
    ("escape-lone-low", b'["\\uDC00"]', "refuse", "lone surrogate"),
    ("escape-surrogate-pair", b'["\\uD83D\\uDE00"]', "accept", "-"),
    ("bom-utf8", b'\xef\xbb\xbf{"a":1}', "record", "other"),
)


def write_refusals(out: Path) -> int:
    """Write the refusal documents and their expected outcomes."""
    refusals = out / "refusals"
    try:
        refusals.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        print("gen: %s" % exc, file=sys.stderr)
        return 2
    lines = ["name\texpected\tclass"]
    for name, data, expected, cls in REFUSALS:
        path = refusals / (name + ".json")
        if expected == "accept":
            json.loads(data.decode("utf-8"), parse_constant=_reject_constant)
        try:
            path.write_bytes(data)
        except OSError as exc:
            print("gen: %s" % exc, file=sys.stderr)
            return 2
        lines.append("%s.json\t%s\t%s" % (name, expected, cls))
    try:
        (refusals / "refusals.tsv").write_text("\n".join(lines) + "\n", encoding="ascii")
    except OSError as exc:
        print("gen: %s" % exc, file=sys.stderr)
        return 2
    print("refusals: %d documents" % len(REFUSALS))
    return 0


def main(argv):
    parser = argparse.ArgumentParser(description="generate the flat structural corpus")
    parser.add_argument(
        "--out",
        default=str(Path(__file__).resolve().parent),
        help="output directory (default: the directory holding this script)",
    )
    args = parser.parse_args(argv)
    out = Path(args.out)
    try:
        out.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        print("gen: %s" % exc, file=sys.stderr)
        return 2

    rows = []
    for index, (name, target, builder, ensure_ascii, subs) in enumerate(DOCUMENTS):
        seed = (SEED_BASE + index * SEED_STEP) & MASK
        doc = render(builder, target, seed, ensure_ascii, subs)
        path = out / (name + ".json")
        try:
            path.write_bytes(doc)
        except OSError as exc:
            print("gen: %s" % exc, file=sys.stderr)
            return 2
        rows.append(corpus_row(path, target))

    lines = ["name\tbytes\tsha256\ttags\tdigest"]
    for row in rows:
        lines.append(
            "%s\t%d\t%s\t%d\t%s"
            % (row["name"], row["bytes"], row["sha256"], row["tags"], row["digest"])
        )
    manifest = out / "manifest.tsv"
    try:
        manifest.write_text("\n".join(lines) + "\n", encoding="ascii")
    except OSError as exc:
        print("gen: %s" % exc, file=sys.stderr)
        return 2

    print("\n".join(lines))
    print("manifest sha256: %s" % hashlib.sha256(manifest.read_bytes()).hexdigest())
    return write_refusals(out)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
