#!/usr/bin/env python3
"""Independent oracle for the yyjson arm's self-test samples.

Python's `json` is a different parser from yyjson; the tag sequence is derived
from the parsed *tree* (object members as ordered key/value pairs, duplicates
preserved), not from a token stream.  The tag table and fold are the contract
in LeanLLVM/JSON/StructuralSummary.lean at 030fa47:

    '{' 0x7B  '}' 0x7D  '[' 0x5B  ']' 0x5D  'k' 0x6B  '"' 0x22
    '#' 0x23  't' 0x74  'f' 0x66  'n' 0x6E

    h = 0xcbf29ce484222325;  h = (h ^ tag) * 0x100000001b3  (mod 2^64)

The ten `structural-oracle.py` goldens are pinned in the Lean file; the
remaining samples below are derived here and embedded in yyjson_arm.c's
self-test table.  Byte counts are the literal UTF-8 encodings.
"""
import json

SEED = 0xCBF29CE484222325
PRIME = 0x100000001B3
MASK = (1 << 64) - 1
TAG = {
    "{": 0x7B, "}": 0x7D, "[": 0x5B, "]": 0x5D, "k": 0x6B,
    '"': 0x22, "#": 0x23, "t": 0x74, "f": 0x66, "n": 0x6E,
}


class Obj(list):
    """An object as its ordered (key, value) pairs, duplicates preserved."""


def walk(value, out):
    if isinstance(value, Obj):
        out.append(TAG["{"])
        for key, member in value:
            out.append(TAG["k"])
            walk(member, out)
        out.append(TAG["}"])
    elif isinstance(value, list):
        out.append(TAG["["])
        for element in value:
            walk(element, out)
        out.append(TAG["]"])
    elif isinstance(value, str):
        out.append(TAG['"'])
    elif isinstance(value, bool):
        out.append(TAG["t"] if value else TAG["f"])
    elif value is None:
        out.append(TAG["n"])
    elif isinstance(value, (int, float)):
        out.append(TAG["#"])
    else:
        raise TypeError("unexpected JSON value %r" % (type(value),))


def summary(text):
    tags = []
    walk(json.loads(text, object_pairs_hook=Obj), tags)
    digest = SEED
    for tag in tags:
        digest = ((digest ^ tag) * PRIME) & MASK
    return len(tags), digest, len(text.encode())


SAMPLES = [
    ("empty-array", "[]"),
    ("empty-object", "{}"),
    ("string", '"hello"'),
    ("int", "123"),
    ("float", "1.5"),
    ("null", "null"),
    ("true", "true"),
    ("array", "[1,2,3]"),
    ("object", '{"a":1,"ok":true}'),
    ("nested", '[{"a":1},{"b":[true,null]}]'),
    ("duplicate-keys", '{"a":1,"a":2}'),
    ("escaped-member", '{"\\u00e9":"x\\n\\t\\"y"}'),
    ("unicode", '{"ключ":[1.5e3,false,null,""]}'),
    ("deep-mixed", '[{"a":[true,false,{}]},{}]'),
    ("mixed-keys", '{"a":{"b":[]},"c":null}'),
    ("numbers", "[0,-1,1e2,1.25,2E-3]"),
    ("pretty", ' { "a" : [ 1 , { } ] } '),
]

if __name__ == "__main__":
    for name, text in SAMPLES:
        count, digest, size = summary(text)
        print('{ "%s", %s, %d, %d, 0x%016xULL },'
              % (name, json.dumps(text, ensure_ascii=False), size, count, digest))
