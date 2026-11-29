#!/usr/bin/env python3
"""Independent oracle for the structural benchmark's count and digest.

This does not share code with the Lean harness.  It parses each document with
Python's `json` (a different parser), then derives the tag sequence from the
parsed *tree* -- object open, key, value, object close; array open, elements,
array close; string, number, true, false, null -- rather than from a token
stream.  That is the check on the "a string is a key exactly when it is an
object member name" rule: a tree knows the answer structurally.

Tag bytes and the FNV-1a 64 fold are the harness's definition:

    '{' 0x7B  '}' 0x7D  '[' 0x5B  ']' 0x5D  'k' 0x6B  '"' 0x22
    '#' 0x23  't' 0x74  'f' 0x66  'n' 0x6E

    h = 0xcbf29ce484222325
    h = (h XOR tag) * 0x100000001b3     (modulo 2^64)

Output, one row per document, tab separated:

    name  bytes  count  digest (0x + 16 lowercase hex)

`name` is the manifest's `file` column for corpus documents and
`shape/<stem>` for the emitted one-MiB shapes.  Every manifest row's sha256 and
byte count are verified before it is used; a mismatch exits 2.
"""
import argparse
import glob
import hashlib
import json
import os
import sys

SEED = 0xCBF29CE484222325
PRIME = 0x100000001B3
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


class Obj(list):
    """An object as its ordered (key, value) pairs, duplicates preserved."""


def parse(text):
    def no_constant(c):
        raise ValueError("non-JSON constant %r" % (c,))
    return json.loads(text, object_pairs_hook=Obj, parse_constant=no_constant)


def walk(value, out):
    if isinstance(value, Obj):
        out.append(TAG_OBJ_OPEN)
        for key, member in value:
            if not isinstance(key, str):
                raise TypeError("object key is not a string")
            out.append(TAG_KEY)
            walk(member, out)
        out.append(TAG_OBJ_CLOSE)
    elif isinstance(value, list):
        out.append(TAG_ARR_OPEN)
        for element in value:
            walk(element, out)
        out.append(TAG_ARR_CLOSE)
    elif isinstance(value, str):
        out.append(TAG_STRING)
    elif isinstance(value, bool):
        out.append(TAG_TRUE if value else TAG_FALSE)
    elif value is None:
        out.append(TAG_NULL)
    elif isinstance(value, (int, float)):
        out.append(TAG_NUMBER)
    else:
        raise TypeError("unexpected JSON value %r" % (type(value),))


def summary(text):
    tags = []
    walk(parse(text), tags)
    digest = SEED
    for tag in tags:
        digest = ((digest ^ tag) * PRIME) & MASK
    return len(tags), digest


def summarize_document(name, raw):
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError("%s: not UTF-8: %s" % (name, exc))
    count, digest = summary(text)
    return "%s\t%d\t%d\t0x%016x" % (name, len(raw), count, digest)


def read_manifest(path):
    rows = []
    with open(path, "r", encoding="utf-8") as handle:
        header = handle.readline().rstrip("\n").split("\t")
        if header[:2] != ["file", "set"]:
            raise ValueError("%s: unexpected header %r" % (path, header[:2]))
        for line in handle:
            line = line.rstrip("\n")
            if not line:
                continue
            cols = line.split("\t")
            if len(cols) < 6:
                raise ValueError("%s: short row %r" % (path, line))
            rows.append({
                "file": cols[0],
                "set": cols[1],
                "shape": cols[2],
                "bytes": int(cols[4]),
                "sha256": cols[5],
            })
    return rows


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--shapes", default=None)
    ap.add_argument("--out", default=None)
    args = ap.parse_args(argv)

    lines = []
    failures = 0
    for row in read_manifest(args.manifest):
        path = os.path.join(args.corpus, row["file"])
        with open(path, "rb") as handle:
            raw = handle.read()
        digest = hashlib.sha256(raw).hexdigest()
        if len(raw) != row["bytes"] or digest != row["sha256"]:
            print("ORACLE-SETUP %s bytes=%d sha256=%s result=MISMATCH"
                  % (row["file"], len(raw), digest), file=sys.stderr)
            failures += 1
            continue
        try:
            lines.append(summarize_document(row["file"], raw))
        except Exception as exc:  # noqa: BLE001 - reported as a row, not swallowed
            print("ORACLE-REFUSED %s %s" % (row["file"], exc), file=sys.stderr)
            failures += 1

    if args.shapes:
        for path in sorted(glob.glob(os.path.join(args.shapes, "*.json"))):
            stem = os.path.splitext(os.path.basename(path))[0]
            with open(path, "rb") as handle:
                raw = handle.read()
            try:
                lines.append(summarize_document("shape/" + stem, raw))
            except Exception as exc:  # noqa: BLE001
                print("ORACLE-REFUSED shape/%s %s" % (stem, exc), file=sys.stderr)
                failures += 1

    for line in lines:
        print(line)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as handle:
            for line in lines:
                handle.write(line + "\n")
    return 2 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
