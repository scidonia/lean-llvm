#!/usr/bin/env python3
"""Derive the structural pair's 8-column driver manifest from the frozen corpus
manifest.

    python3 probes/bench/flat/mkdriver.py <corpus-dir> <frozen-manifest> <out>

The frozen manifest is the three-column file written by
`probes/bench/heldout/run.sh` (`name`, `bytes`, `sha256`).  The pair's
`StructuralCorpus.parseRow` needs `file set shape target_bytes bytes sha256
records max_depth`, so a three-column manifest selects no heldout documents and
the run emits only shape rows.  This producer writes the pair manifest and
re-checks every document's byte count and sha256 against the frozen row before
writing its output row.

`records` is the structural tag count and `max_depth` the container nesting,
computed from the document itself; the pair reads only `file/set/bytes/sha256`,
but the extra columns make the driver manifest self-describing.
"""
import hashlib
import json
import sys
from pathlib import Path


def tag_count(value):
    if isinstance(value, dict):
        return 2 + sum(1 + tag_count(item) for item in value.values())
    if isinstance(value, list):
        return 2 + sum(tag_count(item) for item in value)
    return 1


def max_depth(value, depth=0):
    found = depth
    if isinstance(value, list):
        for item in value:
            found = max(found, max_depth(item, depth + 1))
    elif isinstance(value, dict):
        for item in value.values():
            found = max(found, max_depth(item, depth + 1))
    return found


def rows(manifest):
    for line in manifest.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 3:
            raise SystemExit(f"manifest row is not three columns: {line!r}")
        yield fields
        # The frozen manifest has a header; the first three-column row is it.
        # Accepting it as a document would fail the byte check below.


def main(argv):
    if len(argv) != 4:
        raise SystemExit("usage: mkdriver.py <corpus-dir> <frozen-manifest> <out>")
    corpus, manifest, out = Path(argv[1]), Path(argv[2]), Path(argv[3])
    lines = ["file\tset\tshape\ttarget_bytes\tbytes\tsha256\trecords\tmax_depth"]
    seen = 0
    for name, byte_text, sha in rows(manifest):
        if name in ("name", "file", "document"):
            continue
        path = corpus / name
        raw = path.read_bytes()
        size = int(byte_text)
        digest = hashlib.sha256(raw).hexdigest()
        if len(raw) != size or digest != sha:
            raise SystemExit(
                f"{name}: manifest says {size} bytes / {sha}, "
                f"document is {len(raw)} / {digest}")
        value = json.loads(raw.decode("utf-8"))
        lines.append("\t".join([
            name, "heldout", Path(name).stem, byte_text, byte_text, sha,
            str(tag_count(value)), str(max_depth(value)),
        ]))
        seen += 1
    if seen == 0:
        raise SystemExit("no documents in the frozen manifest")
    out.write_text("\n".join(lines) + "\n")
    print(f"wrote {out}: {seen} heldout documents, "
          f"sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main(sys.argv)
