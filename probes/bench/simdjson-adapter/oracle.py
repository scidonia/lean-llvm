#!/usr/bin/env python3
"""The independent oracle and corpus builder for the simdjson summary arm.

The summary is defined once, in `ll_simdjson_summary.h`:

  tags in document order   object 0x7B/0x7D, array 0x5B/0x5D, key 0x6B,
                           string 0x22, number 0x23, true 0x74, false 0x66,
                           null 0x6E
  digest                   FNV-1a 64 over the tag bytes, seed 0xcbf29ce484222325
  count                    number of tags

This script derives that summary without simdjson and without the C++ adapter:
it parses with CPython's `json`, whose `object_pairs_hook` keeps duplicate
member occurrences and their order, and walks the resulting value.

  python3 oracle.py build --corpus ROOT --out DIR
      writes DIR/shapes (four 1 MiB shapes, the same bytes as the Lean
      `arrayDoc` corpus), DIR/cases (fixed refusal and acceptance documents),
      DIR/rows.tsv (`name path`) and DIR/expected.tsv (name path status ...).

  python3 oracle.py probe --rows DIR/rows.tsv
      prints name, accept/refuse and count+digest for each document, refusing
      where the JSON text is invalid; used to inspect documents outside the
      agreement set.
"""
import argparse
import json
import os
import sys

TAG_OBJECT_OPEN = 0x7B
TAG_OBJECT_CLOSE = 0x7D
TAG_ARRAY_OPEN = 0x5B
TAG_ARRAY_CLOSE = 0x5D
TAG_KEY = 0x6B
TAG_STRING = 0x22
TAG_NUMBER = 0x23
TAG_TRUE = 0x74
TAG_FALSE = 0x66
TAG_NULL = 0x6E
SEED = 0xCBF29CE484222325
PRIME = 0x100000001B3
MASK = (1 << 64) - 1


class Object:
    __slots__ = ("pairs",)

    def __init__(self, pairs):
        self.pairs = pairs


def _reject_constant(_text):
    raise ValueError("JSON has no NaN or Infinity")


def parse(text):
    return json.loads(
        text,
        object_pairs_hook=Object,
        parse_constant=_reject_constant,
        strict=True,
    )


def tags(value):
    if value is None:
        yield TAG_NULL
    elif value is True:
        yield TAG_TRUE
    elif value is False:
        yield TAG_FALSE
    elif isinstance(value, (int, float)):
        yield TAG_NUMBER
    elif isinstance(value, str):
        yield TAG_STRING
    elif isinstance(value, list):
        yield TAG_ARRAY_OPEN
        for item in value:
            yield from tags(item)
        yield TAG_ARRAY_CLOSE
    elif isinstance(value, Object):
        yield TAG_OBJECT_OPEN
        for key, item in value.pairs:
            yield TAG_KEY
            yield from tags(item)
        yield TAG_OBJECT_CLOSE
    else:  # pragma: no cover - the hook never produces another type
        raise TypeError(type(value).__name__)


def summarize(data):
    try:
        text = data.decode("utf-8")
        value = parse(text)
    except (UnicodeDecodeError, ValueError, RecursionError) as e:
        return None, str(e)
    h = SEED
    n = 0
    for t in tags(value):
        h = ((h ^ t) * PRIME) & MASK
        n += 1
    return (n, h), None


def array_doc(elem, size):
    per = len(elem) + 1
    k = (size - 1) // per
    pad = size - (k * per + 1)
    body = (elem + b",") * (k - 1) + elem + b" " * pad
    out = b"[" + body + b"]"
    assert len(out) == size, (len(out), size)
    return out


def shapes():
    dense = b'{"id":123,"ok":true,"n":null}'
    escaped = b'"a\\u00E9\\n\\t\\"\\\\b"'
    numeric = b"-12345678901234567890.5e-12"
    nested = b"[" * 64 + b"0" + b"]" * 64
    return [
        ("dense-1m", array_doc(dense, 1048576)),
        ("escaped-1m", array_doc(escaped, 1048576)),
        ("numeric-1m", array_doc(numeric, 1048576)),
        ("nested-1m", array_doc(nested, 1048576)),
    ]


def cases():
    return [
        ("bad-utf8", b'["\xff"]'),
        ("trailing-garbage", b'{"a":1} x'),
        ("late-syntax", b"[" + b"0," * 500000 + b"x]"),
        ("bad-escape", b'"\\q"'),
        ("input-too-long", b"[" + b" " * (1048576 - 1) + b"]"),
        ("depth-exceeded", b"[" * 200 + b"0" + b"]" * 200),
        ("empty", b""),
        ("trailing-comma", b"[1,2,]"),
        ("bom", b"\xef\xbb\xbf[1]"),
        ("duplicate-keys", b'{"a":1,"a":2}'),
        ("trailing-whitespace", b"[1] \n\t "),
        ("top-scalar", b"true"),
        ("unicode-key", b'{"\\u00e9":"\\u00e9"}'),
    ]


# Refusals the adapter must produce on the fixed malformed cases.  The error
# code is not pinned (simdjson's choice is not part of the contract).
REFUSALS = {
    "bad-utf8": "invalid",
    "trailing-garbage": "invalid",
    "late-syntax": "invalid",
    "bad-escape": "invalid",
    "input-too-long": "inputTooLong",
    "depth-exceeded": "depthExceeded",
    "empty": "invalid",
    "trailing-comma": "invalid",
    "bom": "invalid",
}


def build(corpus, out):
    shapes_dir = os.path.join(out, "shapes")
    cases_dir = os.path.join(out, "cases")
    heldout_dir = os.path.join(out, "heldout")
    os.makedirs(shapes_dir, exist_ok=True)
    os.makedirs(cases_dir, exist_ok=True)
    os.makedirs(heldout_dir, exist_ok=True)

    def rel(path):
        # Every table entry is relative to `out`, so the directory moves to a
        # worker unchanged and the driver runs from it.
        return os.path.relpath(path, out)

    rows = []
    expected = []

    heldout = sorted(
        os.path.join(corpus, "heldout", name)
        for name in os.listdir(os.path.join(corpus, "heldout"))
        if name.endswith(".json")
    )

    def add(name, path, status=None):
        rows.append((name, path))
        if status is None:
            return
        expected.append((name, path, status))

    for path in heldout:
        raw = open(path, "rb").read()
        summary, why = summarize(raw)
        if summary is None:
            raise SystemExit(f"oracle: held-out document refused: {path}: {why}")
        copy = os.path.join(heldout_dir, os.path.basename(path))
        with open(copy, "wb") as f:
            f.write(raw)
        add(os.path.basename(path)[:-5], rel(copy), summary)

    for name, data in shapes():
        path = os.path.join(shapes_dir, name + ".json")
        with open(path, "wb") as f:
            f.write(data)
        summary, why = summarize(data)
        if summary is None:
            raise SystemExit(f"oracle: shape refused: {name}: {why}")
        add(name, rel(path), summary)

    for name, data in cases():
        path = os.path.join(cases_dir, name + ".json")
        with open(path, "wb") as f:
            f.write(data)
        if name in REFUSALS:
            add(name, rel(path), REFUSALS[name])
        else:
            summary, why = summarize(data)
            if summary is None:
                raise SystemExit(f"oracle: acceptance case refused: {name}: {why}")
            add(name, rel(path), summary)

    with open(os.path.join(out, "rows.tsv"), "w") as f:
        for name, path in rows:
            f.write(f"{name}\t{path}\n")

    with open(os.path.join(out, "expected.tsv"), "w") as f:
        f.write("# name\tpath\tstatus\tcount-or-code\tdigest-or-dash\n")
        for name, path, status in expected:
            if isinstance(status, tuple):
                count, digest = status
                f.write(f"{name}\t{path}\tok\t{count}\t{digest:016x}\n")
            else:
                f.write(f"{name}\t{path}\t{status}\t-\t-\n")


def probe(rows_file):
    with open(rows_file) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            name, path = line.split("\t")
            summary, why = summarize(open(path, "rb").read())
            if summary is None:
                print(f"{name}\trefuse\t{why}")
            else:
                count, digest = summary
                print(f"{name}\tok\t{count}\t{digest:016x}")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--corpus", required=True)
    b.add_argument("--out", required=True)
    p = sub.add_parser("probe")
    p.add_argument("--rows", required=True)
    args = ap.parse_args()
    if args.cmd == "build":
        build(args.corpus, args.out)
    else:
        probe(args.rows)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
