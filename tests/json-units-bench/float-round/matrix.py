#!/usr/bin/env python3
"""Behaviour matrix for JSON decoders: acceptance, integers, floats, objects.

Every cell is measured on the same host and corpus as the rounding probe.
Each (decoder, case) pair runs in its own child process, so a decoder that
aborts or exhausts the stack is recorded as a crash for that cell instead of
taking the run down.

Defaults measured (no options are passed anywhere):
  json      json.loads(bytes)
  orjson    orjson.loads(bytes)
  msgspec   msgspec.json.decode(bytes), untyped
  yjson     yjson.loads(bytes)
  wheel     leanllvm_json_loads.loads(bytes), its compiled limits (1 MiB input,
            128 container depth, 1 Mi token budget)
  simdjson  dom::parser with library defaults (max_depth 1024); numbers read
            with get_int64/get_uint64/get_double

  matrix.py --jsonl-out records.jsonl [--simdjson-bin path] [--report-out path]

The simdjson rows come from simdjson_matrix.cc; the Python decoders are driven
here.  Output is a markdown report with one table per question.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
import subprocess
import sys
from pathlib import Path

DECODERS = ["json", "orjson", "msgspec", "yjson", "wheel", "simdjson"]
LABELS = {
    "json": "json",
    "orjson": "orjson",
    "msgspec": "msgspec",
    "yjson": "yjson",
    "wheel": "wheel",
    "simdjson": "simdjson",
}
DIST_NAMES = {"wheel": "leanllvm-json-loads"}


def nested(depth: int) -> bytes:
    return b"[" * depth + b"0" + b"]" * depth


CASES = [
    # Acceptance: documents, literals and limits.
    dict(id="bom-leading", group="acceptance", query="status",
         data=b"\xef\xbb\xbf[1]", note="UTF-8 BOM before the document"),
    dict(id="trailing-junk", group="acceptance", query="status",
         data=b"[1]x", note="non-whitespace after the root value"),
    dict(id="trailing-space", group="acceptance", query="status",
         data=b"[1] \n\t\r ", note="whitespace after the root value"),
    dict(id="raw-control", group="acceptance", query="status",
         data=b'["a\x01b"]', note="raw 0x01 inside a string"),
    dict(id="invalid-utf8", group="acceptance", query="status",
         data=b'["\xff"]', note="raw 0xff inside a string"),
    dict(id="lone-surrogate", group="acceptance", query="status",
         data=b'["\\ud800"]', note="lone high surrogate escape"),
    dict(id="noncharacter-ffff", group="acceptance", query="status",
         data=b'["\\uffff"]', note="escaped U+FFFF"),
    dict(id="nan-literal", group="acceptance", query="status",
         data=b"[NaN]", note="bare NaN"),
    dict(id="infinity-literal", group="acceptance", query="status",
         data=b"[Infinity]", note="bare Infinity"),
    dict(id="neginfinity-literal", group="acceptance", query="status",
         data=b"[-Infinity]", note="bare -Infinity"),
    dict(id="leading-zero", group="acceptance", query="status",
         data=b"[01]", note="leading zero"),
    dict(id="plus-sign", group="acceptance", query="status",
         data=b"[+1]", note="leading plus"),
    dict(id="leading-dot", group="acceptance", query="status",
         data=b"[.5]", note="no integer part"),
    dict(id="trailing-dot", group="acceptance", query="status",
         data=b"[1.]", note="no fraction digits"),
    dict(id="bare-exponent", group="acceptance", query="status",
         data=b"[1e]", note="exponent without digits"),
    dict(id="bare-exponent-sign", group="acceptance", query="status",
         data=b"[1e+]", note="exponent sign without digits"),
    dict(id="depth-128", group="acceptance", query="status",
         data=nested(128), note="128 nested arrays"),
    dict(id="depth-129", group="acceptance", query="status",
         data=nested(129), note="129 nested arrays"),
    dict(id="depth-1023", group="acceptance", query="status",
         data=nested(1023), note="1023 nested arrays"),
    dict(id="depth-1024", group="acceptance", query="status",
         data=nested(1024), note="1024 nested arrays"),
    dict(id="depth-1025", group="acceptance", query="status",
         data=nested(1025), note="1025 nested arrays"),
    dict(id="top-scalar", group="acceptance", query="value",
         data=b"1", note="top-level number"),
    dict(id="empty-document", group="acceptance", query="status",
         data=b"", note="zero bytes"),
    dict(id="whitespace-only", group="acceptance", query="status",
         data=b" \n\t\r ", note="whitespace only"),
    # Duplicate keys and key order.
    dict(id="duplicate-keys", group="objects", query="object",
         data=b'{"a":1,"a":2,"b":3}', note='duplicate "a"'),
    dict(id="key-order", group="objects", query="object",
         data=b'{"b":1,"a":2,"c":3}', note="insertion order b,a,c"),
    # Integers.
    dict(id="int-2^53+1", group="integers", query="value",
         data=b"9007199254740993", note="2^53+1"),
    dict(id="int-2^64-1", group="integers", query="value",
         data=b"18446744073709551615", note="2^64-1"),
    dict(id="int-2^64", group="integers", query="value",
         data=b"18446744073709551616", note="2^64"),
    dict(id="int-30-digit", group="integers", query="value",
         data=b"123456789012345678901234567890", note="30 digits"),
    dict(id="int-1000-digit", group="integers", query="value",
         data=b"1" + b"0" * 999, note="10^999"),
    # Floats: the rounding probe carries the full comparison; these are the
    # edge rows it names.
    dict(id="float-0.1", group="floats", query="value",
         data=b"0.1", note="nearest binary64"),
    dict(id="float-max", group="floats", query="value",
         data=b"1.7976931348623158e308", note="above max, rounds to max"),
    dict(id="float-overflow", group="floats", query="value",
         data=b"1.7976931348623159e308", note="above the overflow threshold"),
    dict(id="float-1e400", group="floats", query="value",
         data=b"1e400", note="+inf as a nearest binary64"),
    dict(id="float-neg-1e400", group="floats", query="value",
         data=b"-1e400", note="-inf as a nearest binary64"),
]


def py_type(value) -> str:
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "bool"
    if isinstance(value, int):
        return "int"
    if isinstance(value, float):
        return "double"
    if isinstance(value, str):
        return "string"
    if isinstance(value, list):
        return "array"
    if isinstance(value, dict):
        return "object"
    return type(value).__name__


def bits_hex(value: float) -> str:
    import struct

    return f"{struct.unpack('<Q', struct.pack('<d', value))[0]:016x}"


def describe_value(value) -> dict:
    kind = py_type(value)
    row = {"status": "ok", "type": kind}
    if kind in ("int", "double", "bool", "string", "array", "object", "null"):
        if kind == "int":
            row["value"] = str(value)
            if len(str(value)) > 60:
                row["digits"] = len(str(value))
                row["equals_10_pow_digits_minus_1"] = value == 10 ** (len(str(value)) - 1)
        elif kind == "double":
            row["bits"] = bits_hex(value)
            row["value"] = repr(value)
        elif kind == "bool":
            row["value"] = "true" if value else "false"
        elif kind == "string":
            row["value"] = f"str[{len(value)}]"
        elif kind == "array":
            row["value"] = f"array[{len(value)}]"
        elif kind == "object":
            row["value"] = f"object[{len(value)}]"
    return row


def describe_object(value) -> dict:
    if not isinstance(value, dict):
        return {"status": "ok", "type": py_type(value), "not_object": True,
                "value": py_type(value)}
    def probe(key: str) -> str:
        if key not in value:
            return "<missing>"
        found = value[key]
        return str(found) if isinstance(found, (int, float)) and not isinstance(found, bool) else py_type(found)
    return {"status": "ok", "type": "object",
            "keys": ",".join(str(k) for k in value.keys()),
            "lookup_a": probe("a"), "lookup_b": probe("b")}


def loader(name: str):
    if name == "json":
        import json

        return json.loads
    if name == "orjson":
        import orjson

        return orjson.loads
    if name == "msgspec":
        import msgspec

        return msgspec.json.decode
    if name == "yjson":
        import yjson

        return yjson.loads
    if name == "wheel":
        import leanllvm_json_loads

        return leanllvm_json_loads.loads
    raise SystemExit(f"unknown decoder {name}")


def child(name: str, case_id: str) -> int:
    case = next(c for c in CASES if c["id"] == case_id)
    out = {"id": case_id, "decoder": name}
    try:
        load = loader(name)
    except BaseException as exc:
        out.update(status="unavailable", error=type(exc).__name__, message=str(exc))
        print(json.dumps(out))
        return 0
    try:
        value = load(case["data"])
    except BaseException as exc:
        out.update(status="error", error=type(exc).__name__, message=str(exc))
        reason = getattr(exc, "reason", None)
        if reason is not None:
            out["reason"] = str(reason)
        print(json.dumps(out))
        return 0
    if case["query"] == "status":
        out.update(status="ok", type=py_type(value))
    elif case["query"] == "value":
        out.update(describe_value(value))
    else:
        out.update(describe_object(value))
    print(json.dumps(out))
    return 0


def module_identity() -> dict[str, dict]:
    import importlib.metadata as md

    info: dict[str, dict] = {}
    imports = {
        "json": "json",
        "orjson": "orjson",
        "msgspec": "msgspec",
        "yjson": "yjson",
        "wheel": "leanllvm_json_loads",
    }
    for name, module_name in imports.items():
        entry = {"version": "unknown", "file": "-", "sha256": "-"}
        try:
            module = __import__(module_name)
        except Exception as exc:
            entry.update(version="not installed", file="-", sha256="-",
                         error=repr(exc))
            info[name] = entry
            continue
        version = getattr(module, "__version__", None)
        dist = DIST_NAMES.get(name, name)
        if version is None:
            try:
                version = md.version(dist)
            except Exception:
                version = None
        entry["version"] = str(version) if version is not None else "unknown"
        location = getattr(module, "__file__", None)
        if location:
            path = Path(location).resolve()
            entry["file"] = str(path)
            exts = []
            if path.name == "__init__.py":
                exts = sorted(p for p in path.parent.iterdir()
                              if p.suffix in (".so", ".pyd") and p.is_file())
            if exts:
                h = hashlib.sha256()
                for p in exts:
                    h.update(p.name.encode())
                    h.update(p.read_bytes())
                entry["sha256"] = h.hexdigest() + " (" + ", ".join(p.name for p in exts) + ")"
            elif path.is_file():
                entry["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        info[name] = entry
    return info


def cell(row: dict, case: dict) -> str:
    status = row.get("status", "missing")
    if status == "crash":
        return f"CRASH {row.get('signal', row.get('returncode', '?'))}"
    if status == "unavailable":
        return f"not installed: {row.get('error', '?')}"
    if status == "missing":
        return "missing"
    if status == "error":
        return f"refuse {row.get('error', '?')}"
    if case["query"] == "status":
        return "accept"
    if case["query"] == "object":
        if row.get("not_object"):
            return f"accept {row.get('type')} (not object)"
        return (f"accept a={row.get('lookup_a')} keys={row.get('keys')}")
    kind = row.get("type")
    if kind in ("int", "int64", "uint64"):
        digits = row.get("digits")
        if digits:
            return f"{kind} {digits} digits"
        return f"{kind} {row.get('value')}"
    if kind == "double":
        return f"double {row.get('bits')} {row.get('value')}"
    if kind == "null":
        return "null"
    if kind in ("bool", "string", "array", "object"):
        return f"{kind} {row.get('value', '')}".strip()
    return str(kind)


def render(cases: list[dict], rows: dict[tuple[str, str], dict],
           identity: dict[str, dict], simdjson_note: str,
           corpus_meta: dict) -> str:
    lines: list[str] = []
    lines.append("# JSON decoder behaviour matrix")
    lines.append("")
    lines.append(f"python: {platform.python_version()} ({platform.python_implementation()})")
    lines.append(f"platform: {platform.platform()}")
    lines.append(f"machine: {platform.machine()}, libc: {platform.libc_ver()}")
    lines.append("")
    lines.append("Decoders (no options passed; defaults as documented):")
    lines.append("")
    lines.append("| decoder | version | implementation digest |")
    lines.append("|---|---|---|")
    for name in DECODERS:
        entry = identity.get(name)
        if entry is None:
            continue
        lines.append(f"| {LABELS[name]} | {entry['version']} | `{entry['sha256']}` |")
    lines.append("")
    if simdjson_note:
        lines.append(f"simdjson: {simdjson_note}")
        lines.append("")
    lines.append("Defaults: msgspec is untyped `msgspec.json.decode`; the wheel uses its "
                 "compiled limits (1 MiB input, 128 container depth, 1 Mi token budget); "
                 "simdjson is `dom::parser` with library defaults, numbers read through "
                 "get_int64/get_uint64/get_double.")
    if corpus_meta:
        lines.append("")
        lines.append(f"Corpus shared with the rounding probe: {corpus_meta.get('named_count')} "
                     f"named literals, {corpus_meta.get('generated_count')} generated values, "
                     f"seed {corpus_meta.get('seed')}.")
    lines.append("")

    groups = [
        ("acceptance", "Acceptance", "Document-level acceptance and refusals"),
        ("integers", "Integers", "Type and exact value of integer literals"),
        ("floats", "Floats", "Binary64 conversion at the edges (full corpus in the rounding table)"),
        ("objects", "Objects", "Duplicate-key winner and key order"),
    ]
    for group, title, subtitle in groups:
        subset = [c for c in cases if c["group"] == group]
        lines.append(f"## {title}")
        lines.append("")
        lines.append(subtitle + ".")
        lines.append("")
        header = "| case | " + " | ".join(LABELS[d] for d in DECODERS) + " |"
        lines.append(header)
        lines.append("|---|" + "---|" * len(DECODERS))
        for case in subset:
            cells = [cell(rows[(d, case["id"])], case) for d in DECODERS]
            label = case["id"]
            lines.append(f"| `{label}` | " + " | ".join(c.replace("|", "\\|") for c in cells) + " |")
        lines.append("")
        for case in subset:
            if case.get("note"):
                lines.append(f"- `{case['id']}`: {case['note']}")
        lines.append("")

    lines.append("## Refusal details")
    lines.append("")
    lines.append("Every non-accepting cell above, with the exception class or error code "
                 "and the message the decoder produced.")
    lines.append("")
    for group, _, _ in groups:
        for case in cases:
            if case["group"] != group:
                continue
            for name in DECODERS:
                row = rows[(name, case["id"])]
                if row.get("status") in ("error", "crash", "unavailable", "missing"):
                    message = row.get("message", "")
                    lines.append(f"- `{case['id']}` / {LABELS[name]}: "
                                 f"{row.get('status')} {row.get('error', row.get('signal', ''))}"
                                 + (f": {message}" if message else ""))
    lines.append("")
    lines.append("## Exact integer values returned")
    lines.append("")
    for case in [c for c in cases if c["group"] == "integers"]:
        for name in DECODERS:
            row = rows[(name, case["id"])]
            if row.get("status") != "ok":
                continue
            if row.get("type") == "int":
                if row.get("digits"):
                    lines.append(f"- `{case['id']}` / {LABELS[name]}: int, "
                                 f"{row['digits']} digits, equals 10^{row['digits'] - 1}: "
                                 f"{row.get('equals_10_pow_digits_minus_1')}")
                else:
                    lines.append(f"- `{case['id']}` / {LABELS[name]}: int {row.get('value', '')}")
            elif row.get("type") == "double":
                lines.append(f"- `{case['id']}` / {LABELS[name]}: double "
                             f"{row.get('bits')} {row.get('value')}")
            else:
                lines.append(f"- `{case['id']}` / {LABELS[name]}: {row.get('type')} "
                             f"{row.get('value', '')}".rstrip())
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--child", default="")
    parser.add_argument("--case", default="")
    parser.add_argument("--jsonl-out", default="")
    parser.add_argument("--report-out", default="")
    parser.add_argument("--simdjson-bin", default="")
    parser.add_argument("--corpus-meta", default="")
    args = parser.parse_args(argv)

    if args.child:
        return child(args.child, args.case)

    rows: dict[tuple[str, str], dict] = {}
    all_rows: list[dict] = []
    for name in DECODERS:
        if name == "simdjson":
            continue
        for case in CASES:
            proc = subprocess.run(
                [sys.executable, __file__, "--child", name, "--case", case["id"]],
                capture_output=True, text=True, timeout=120)
            if proc.returncode != 0 or not proc.stdout.strip():
                rows[(name, case["id"])] = {
                    "status": "crash",
                    "returncode": proc.returncode,
                    "signal": proc.returncode,
                    "message": proc.stderr.strip()[-300:],
                }
            else:
                rows[(name, case["id"])] = json.loads(proc.stdout.strip().splitlines()[-1])
            record = {"decoder": name, "case": case["id"], "query": case["query"], **rows[(name, case["id"])]}
            all_rows.append(record)

    simdjson_note = ""
    if args.simdjson_bin:
        cases_path = Path(args.jsonl_out).with_name("matrix-cases.json") if args.jsonl_out \
            else Path("matrix-cases.json")
        cases_path.write_text(json.dumps([
            {"id": c["id"], "data_hex": c["data"].hex(), "query": c["query"]} for c in CASES
        ]), encoding="utf-8")
        proc = subprocess.run([args.simdjson_bin, str(cases_path)],
                              capture_output=True, text=True, timeout=300)
        simdjson_note = proc.stderr.strip().replace("simdjson_matrix: ", "")
        if proc.returncode != 0:
            raise SystemExit(f"simdjson_matrix failed: {proc.stderr[-500:]}")
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            rows[("simdjson", row["id"])] = row
            all_rows.append({"decoder": "simdjson", "case": row["id"], **row})
        for case in CASES:
            rows.setdefault(("simdjson", case["id"]), {"status": "missing"})

    identity = module_identity()
    if args.simdjson_bin:
        identity["simdjson"] = {
            "version": "5.0.5",
            "file": args.simdjson_bin,
            "sha256": "-",
        }
        lib = Path(args.simdjson_bin).parent / "libsimdjson.so.34.0.0"
        if not lib.exists():
            lib = Path("/nix/store/jglxdk9y0yfk3mc9dbr675pfmv42a89y-simdjson-5.0.5/lib/libsimdjson.so.34.0.0")
        if lib.exists():
            identity["simdjson"]["sha256"] = hashlib.sha256(lib.read_bytes()).hexdigest()
    corpus_meta = {}
    if args.corpus_meta and Path(args.corpus_meta).is_file():
        corpus_meta = json.loads(Path(args.corpus_meta).read_text())

    report = render(CASES, rows, identity, simdjson_note, corpus_meta)
    if args.report_out:
        Path(args.report_out).write_text(report + "\n", encoding="utf-8")
    sys.stdout.write(report + "\n")
    if args.jsonl_out:
        Path(args.jsonl_out).write_text(
            "\n".join(json.dumps(r) for r in all_rows) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
