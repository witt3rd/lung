#!/usr/bin/env python3
"""Generate a C header from a machine-readable VBM ABI JSON description (*.abi.json).

Usage: gen_header.py ABI_JSON [--out FILE] [--check FILE]
"""
import argparse
import json
import sys


def render_header(d):
    abi = d["abi"]
    prefix = d["prefix"]
    upper = prefix.rstrip("_").upper()
    guard = f"{upper}_H"
    version = d["abi_version"]

    lines = [
        f"/* {abi}: generated C ABI header (do not edit; regenerated from {abi}.abi.json). */",
        f"#ifndef {guard}",
        f"#define {guard}",
        "#if __STDC_HOSTED__",
        "#include <stddef.h>",
        "#include <stdint.h>",
        "#else",
        "typedef __SIZE_TYPE__ size_t;",
        "typedef __UINTPTR_TYPE__ uintptr_t;",
        "typedef __UINT8_TYPE__ uint8_t;",
        "typedef __UINT64_TYPE__ uint64_t;",
        "#endif",
        "#ifdef __cplusplus",
        'extern "C" {',
        "#endif",
        "",
        f"#define {upper}_ABI_VERSION {version}u",
        "",
    ]

    if d.get("kinds"):
        items = ", ".join(f"{upper}_{k['name']} = {k['value']}" for k in d["kinds"])
        lines.append(f"enum {{ {items} }};")
        lines.append("")

    if d.get("errors"):
        items = ", ".join(f"{upper}_{e['name']} = {e['value']}" for e in d["errors"])
        lines.append(f"enum {{ {items} }};")
        lines.append("")

    for name in d.get("opaque", []):
        lines.append(f"typedef struct {name} {name};")
    if d.get("opaque"):
        lines.append("")

    for s in d.get("structs", []):
        lines.append(f"typedef struct {s['name']} {{")
        for f in s["fields"]:
            lines.append(f"  {f['c']};")
        lines.append(f"}} {s['name']};")
        lines.append("")

    for fn in d.get("functions", []):
        lines.append(f"{fn['c']};")

    lines += [
        "",
        "#ifdef __cplusplus",
        "}",
        "#endif",
        f"#endif /* {guard} */",
        "",
    ]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description="Generate a C header from a VBM ABI JSON file.")
    ap.add_argument("abi_json", help="Path to *.abi.json")
    ap.add_argument("--out", help="Write generated header to FILE (default: stdout)")
    ap.add_argument("--check", help="Verify FILE matches the generated header")
    args = ap.parse_args()

    with open(args.abi_json, encoding="utf-8") as fh:
        desc = json.load(fh)
    rendered = render_header(desc)

    if args.check:
        with open(args.check, encoding="utf-8") as fh:
            existing = fh.read()
        if existing != rendered:
            print(f"gen_header: drift detected against {args.check}", file=sys.stderr)
            sys.exit(1)
        print(f"gen_header: ok: {args.check} matches {args.abi_json}")
        return

    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(rendered)
    else:
        sys.stdout.write(rendered)


if __name__ == "__main__":
    main()
