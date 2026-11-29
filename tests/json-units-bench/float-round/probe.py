#!/usr/bin/env python3
"""Compare JSON decoders' binary64 conversion against Python's float().

Oracle: CPython's float(lexeme), i.e. glibc strtod on this platform, which is
correctly rounded under IEEE 754 round-to-nearest, ties-to-even.  A decoder's
value matches when struct.pack('<d', value) is byte-identical to the oracle's;
that comparison is sign-of-zero sensitive.

Each lexeme is decoded as the one-element array `[<lexeme>]` so the number is
constructed rather than left as raw text.  A decoder that raises, or returns a
non-float (the integer literal 9007199254740993 is an int in the Python
decoders), is recorded as such rather than counted as a bit match.

  probe.py --named named.txt --random random.txt \
           --simdjson-jsonl simdjson-named.jsonl,simdjson-random.jsonl \
           --jsonl-out records.jsonl

The simdjson rows are produced by simdjson_probe (DOM, get_double); this script
merges them with the in-process Python decoders and prints the report.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import struct
import sys
from pathlib import Path

NAMED_OVERFLOW = ["1e400", "-1e400", "1.7976931348623159e308"]


def bits_of(value: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def bits_hex(value: float) -> str:
    return f"{bits_of(value):016x}"


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_lexemes(path: Path) -> list[str]:
    return [line.strip() for line in path.read_text(encoding="ascii").splitlines() if line.strip()]


def _parts(lexeme: str) -> tuple[bool, str, int]:
    negative = lexeme.startswith("-")
    body = lexeme[1:] if negative else lexeme
    mantissa, exponent = body.split("e")
    return negative, mantissa.replace(".", ""), int(exponent)


def _naive_mul(lexeme: str) -> float:
    """Significand as an integer, scaled by one binary64 power of ten."""
    negative, digits, exponent = _parts(lexeme)
    value = float(int(digits)) * 10.0 ** (exponent - (len(digits) - 1))
    return -value if negative else value


def _naive_horner(lexeme: str) -> float:
    """Digits accumulated in binary64, then scaled."""
    negative, digits, exponent = _parts(lexeme)
    value = 0.0
    for digit in digits:
        value = value * 10.0 + int(digit)
    value *= 10.0 ** (exponent - (len(digits) - 1))
    return -value if negative else value


def _decoder_identity(module, dist_name: str | None = None) -> dict:
    info = {"name": module.__name__}
    version = getattr(module, "__version__", None)
    if version is None and dist_name:
        try:
            import importlib.metadata as md

            version = md.version(dist_name)
        except Exception:
            version = None
    info["version"] = str(version) if version is not None else "unknown"
    location = getattr(module, "__file__", None)
    info["file"] = location or "?"
    info["sha256"] = "-"
    if location:
        path = Path(location).resolve()
        extensions = []
        if path.name == "__init__.py":
            extensions = sorted(p for p in path.parent.iterdir()
                                if p.suffix in (".so", ".pyd") and p.is_file())
        if extensions:
            info["sha256"] = "; ".join(f"{p.name}:{file_sha256(p)}" for p in extensions)
        elif path.is_file():
            info["sha256"] = file_sha256(path)
    return info


def python_decoders() -> list[dict]:
    import json as stdlib_json

    candidates: list[tuple[str, str | None, object, object]] = []

    candidates.append(("json", None, stdlib_json, stdlib_json.loads))

    try:
        import orjson

        candidates.append(("orjson", "orjson", orjson, orjson.loads))
    except Exception as exc:  # recorded, not silently skipped
        candidates.append(("orjson", "orjson", None, exc))

    try:
        import msgspec

        candidates.append(("msgspec", "msgspec", msgspec, lambda b: msgspec.json.decode(b)))
    except Exception as exc:
        candidates.append(("msgspec", "msgspec", None, exc))

    try:
        import yjson

        candidates.append(("yjson", "yjson", yjson, yjson.loads))
    except Exception as exc:
        candidates.append(("yjson", "yjson", None, exc))

    try:
        import leanllvm_json_loads

        candidates.append(
            ("leanllvm_json_loads", "leanllvm-json-loads", leanllvm_json_loads,
             leanllvm_json_loads.loads)
        )
    except Exception as exc:
        candidates.append(("leanllvm_json_loads", "leanllvm-json-loads", None, exc))

    decoders = []
    for name, dist, module, load in candidates:
        if module is None:
            decoders.append({"name": name, "version": "not installed", "file": "-",
                             "sha256": "-", "load": None, "reason": repr(load)})
        else:
            info = _decoder_identity(module, dist)
            info["load"] = load
            decoders.append(info)
    return decoders


def run_one(load, lexeme: str) -> dict:
    data = ("[" + lexeme + "]").encode("ascii")
    try:
        value = load(data)
    except Exception as exc:
        row = {"status": "error", "error": type(exc).__name__, "message": str(exc)}
        reason = getattr(exc, "reason", None)
        if reason is not None:
            row["reason"] = str(reason)
        return row
    try:
        element = value[0]
    except Exception as exc:
        return {"status": "shape", "message": f"{type(value).__name__}: {exc}"}
    if isinstance(element, float):
        return {"status": "float", "bits": bits_hex(element), "value": repr(element)}
    return {"status": "other", "type": type(element).__name__, "value": repr(element)}


def classify(row: dict, oracle_bits: str) -> str:
    if row["status"] == "float":
        return "match" if row["bits"] == oracle_bits else "differ"
    if row["status"] == "error":
        return "error"
    return "other"


def merge_simdjson(paths: list[Path]) -> dict[str, list[dict]]:
    """section -> rows, already in corpus order."""
    sections: dict[str, list[dict]] = {}
    for path in paths:
        for line in path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            sections.setdefault(row["section"], []).append(row)
    return sections


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--named", required=True)
    parser.add_argument("--random", required=True)
    parser.add_argument("--simdjson-jsonl", default="", help="comma-separated JSONL files")
    parser.add_argument("--jsonl-out", default="")
    parser.add_argument("--simdjson-lib", default="", help="libsimdjson path for the header")
    parser.add_argument("--wheel", default="", help="wheel name for the header")
    parser.add_argument("--wheel-sha256", default="", help="wheel sha256 for the header")
    args = parser.parse_args(argv)

    named = read_lexemes(Path(args.named))
    random_set = read_lexemes(Path(args.random))

    oracle = {lex: bits_hex(float(lex)) for lex in named + random_set}

    decoders = python_decoders()

    simdjson_rows: dict[str, list[dict]] = {}
    if args.simdjson_jsonl:
        simdjson_rows = merge_simdjson([Path(p) for p in args.simdjson_jsonl.split(",") if p])
        if "named" in simdjson_rows:
            decoders.append({
                "name": "simdjson_dom",
                "version": "5.0.5",
                "file": args.simdjson_lib or "libsimdjson.so.34.0.0",
                "sha256": file_sha256(Path(args.simdjson_lib)) if args.simdjson_lib else "-",
                "load": None,
                "external": True,
            })

    all_rows: list[dict] = []
    report: list[str] = []
    summary: dict[str, dict] = {}

    report.append("# binary64 conversion comparison")
    report.append("")
    report.append(f"python: {platform.python_version()} ({platform.python_implementation()})")
    report.append(f"platform: {platform.platform()}")
    report.append(f"machine: {platform.machine()}, libc: {platform.libc_ver()}")
    report.append(f"oracle: CPython float(lexeme) -> glibc strtod, correctly rounded "
                  f"(IEEE 754 round-to-nearest, ties-to-even); compared via struct.pack('<d')")
    if args.wheel:
        report.append(f"wheel: {args.wheel} sha256 {args.wheel_sha256 or '?'}")
    report.append(f"corpus: {len(named)} named, {len(random_set)} generated "
                  f"(17 significant digits, exponent [-323, 307], splitmix64 seed 0x5eedf10a7c0de)")
    report.append("")

    for decoder in decoders:
        name = decoder["name"]
        report.append(f"## {name} {decoder['version']}")
        report.append(f"file: {decoder['file']}")
        if decoder.get("sha256") and decoder["sha256"] != "-":
            report.append(f"sha256: {decoder['sha256']}")
        if decoder.get("reason"):
            report.append(f"not available: {decoder['reason']}")
            report.append("")
            continue

        if decoder.get("external"):
            rows_by_section = {
                section: simdjson_rows.get(section, []) for section in ("named", "random")
            }
            def row_for(lexeme: str, section: str) -> dict:
                for r in rows_by_section[section]:
                    if r["lexeme"] == lexeme:
                        if r["status"] == "ok":
                            if r.get("kind") == "int":
                                return {"status": "other", "type": "int(tape)", "value": r.get("value", "")}
                            return {"status": "float", "bits": r["bits"], "value": r.get("value", "")}
                        return {"status": "error", "error": "simdjson", "message": r.get("message", "")}
                return {"status": "missing", "message": "no row"}
        else:
            def row_for(lexeme: str, section: str) -> dict:
                return run_one(decoder["load"], lexeme)

        counts = {"match": 0, "differ": 0, "error": 0, "other": 0, "missing": 0}
        differ_examples: list[str] = []
        for lexeme in random_set:
            row = row_for(lexeme, "random")
            verdict = classify(row, oracle[lexeme]) if row["status"] != "missing" else "missing"
            counts[verdict] = counts.get(verdict, 0) + 1
            all_rows.append({"decoder": name, "section": "random", "lexeme": lexeme,
                             "oracle_bits": oracle[lexeme], "verdict": verdict, **row})
            if verdict == "differ" and len(differ_examples) < 20:
                differ_examples.append(
                    f"  {lexeme}: oracle {oracle[lexeme]} {float(lexeme)!r}  "
                    f"decoder {row['bits']} {row.get('value')}")

        report.append(
            f"random: bits differ {counts['differ']} / {len(random_set)}; "
            f"exceptions {counts['error']}; non-float {counts['other']}; "
            f"missing {counts['missing']}")
        for line in differ_examples:
            report.append(line)

        named_counts = {"match": 0, "differ": 0, "error": 0, "other": 0}
        report.append("")
        report.append("| lexeme | oracle bits | oracle value | decoder outcome |")
        report.append("|---|---|---|---|")
        for lexeme in named:
            row = row_for(lexeme, "named")
            verdict = classify(row, oracle[lexeme]) if row["status"] != "missing" else "missing"
            named_counts[verdict] = named_counts.get(verdict, 0) + 1
            all_rows.append({"decoder": name, "section": "named", "lexeme": lexeme,
                             "oracle_bits": oracle[lexeme], "verdict": verdict, **row})
            oracle_value = repr(float(lexeme))
            if row["status"] == "float":
                cell = f"{'match' if verdict == 'match' else 'DIFFER'} `{row['bits']}` {row.get('value')}"
            elif row["status"] == "error":
                reason = f" ({row['reason']})" if row.get("reason") else ""
                cell = f"error {row['error']}{reason}: {row['message']}"
            elif row["status"] == "other":
                cell = f"non-float {row['type']} {row.get('value')}"
            else:
                cell = f"{row['status']}: {row.get('message', '')}"
            report.append(f"| `{lexeme}` | `{oracle[lexeme]}` | {oracle_value} | {cell} |")

        overflow_cells = []
        for lexeme in NAMED_OVERFLOW:
            row = row_for(lexeme, "named")
            if row["status"] == "float":
                overflow_cells.append(f"`{lexeme}` -> `{row['bits']}` ({row.get('value')})")
            elif row["status"] == "error":
                overflow_cells.append(f"`{lexeme}` -> {row['error']}")
            else:
                overflow_cells.append(f"`{lexeme}` -> {row.get('type', row['status'])}")
        report.append("")
        report.append("overflow: " + "; ".join(overflow_cells))
        report.append("")
        summary[name] = {
            "version": decoder["version"],
            "random_total": len(random_set),
            "random": counts,
            "named": named_counts,
            "overflow": overflow_cells,
        }

    # Controls, not decoders: two textbook naive conversions, run over the
    # same generated set, to show that the corpus can detect a wrong rounding.
    # A corpus that reported nothing for every decoder would otherwise be
    # evidence about the corpus rather than about the decoders.
    controls = {
        "control:naive_mul": _naive_mul,
        "control:naive_horner": _naive_horner,
    }
    report.append("## controls (not decoders)")
    report.append("")
    for cname, fn in controls.items():
        differ = []
        for lexeme in random_set:
            try:
                value = fn(lexeme)
            except Exception:
                continue
            if bits_hex(value) != oracle[lexeme]:
                differ.append((lexeme, oracle[lexeme], bits_hex(value)))
        report.append(f"{cname}: bits differ {len(differ)} / {len(random_set)}")
        for lexeme, want, got in differ[:5]:
            report.append(f"  `{lexeme}`: oracle `{want}`, control `{got}`")
        summary[cname] = {"random_total": len(random_set), "bits_differ": len(differ)}
    report.append("")

    text = "\n".join(report) + "\n"
    sys.stdout.write(text)

    if args.jsonl_out:
        Path(args.jsonl_out).write_text(
            "\n".join(json.dumps(r) for r in all_rows) + "\n", encoding="utf-8")
    summary_path = Path(args.jsonl_out).with_suffix(".summary.json") if args.jsonl_out else None
    if summary_path:
        summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
