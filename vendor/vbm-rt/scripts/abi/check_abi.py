#!/usr/bin/env python3
"""Check that a VBM C header and its *.abi.json description agree.

Usage: check_abi.py ABI_JSON HEADER_H [--selftest]
"""
import argparse
import json
import re
import sys


def strip_comments(t):
    t = re.sub(r"/\*.*?\*/", "", t, flags=re.S)
    return "\n".join(l for l in t.splitlines() if not l.lstrip().startswith("#"))


def ws(s):
    return re.sub(r"\s+", "", s)


def parse_header(raw, prefix):
    upper = prefix.rstrip("_").upper()
    h = {"version": None, "enums": [], "structs": {}, "opaque": [], "funcs": {}}
    m = re.search(rf"#define\s+{re.escape(upper)}_ABI_VERSION\s+(\d+)u?", raw)
    h["version"] = int(m.group(1)) if m else None
    t = strip_comments(raw)
    for body in re.findall(r"enum\s*\{(.*?)\}\s*;", t, flags=re.S):
        d = {}
        for item in body.split(","):
            if item.strip():
                k, _, v = item.partition("=")
                d[k.strip()] = int(v.strip(), 0)
        h["enums"].append(d)
    t = re.sub(r"enum\s*\{.*?\}\s*;", "", t, flags=re.S)

    def struct(m):
        h["structs"][m.group(2)] = [ws(d) for d in m.group(1).split(";") if d.strip()]
        return ""

    t = re.sub(r"typedef\s+struct\s+\w+\s*\{(.*?)\}\s*(\w+)\s*;", struct, t, flags=re.S)
    h["opaque"] = re.findall(r"typedef\s+struct\s+\w+\s+(\w+)\s*;", t)
    for st in t.split(";"):
        st = st.strip()
        m = re.match(rf'^(?:extern\s*"C"\s*\{{\s*)?(.*?\b({re.escape(prefix)}\w+)\s*\(.*\))$', st, flags=re.S)
        if m and not st.startswith("typedef"):
            h["funcs"][m.group(2)] = ws(m.group(1))
    return h


def check(header, desc):
    bad = []
    prefix = desc["prefix"]
    upper = prefix.rstrip("_").upper()
    h = parse_header(header, prefix)
    if h["version"] != desc["abi_version"]:
        bad.append(f"ABI version: header {h['version']} vs description {desc['abi_version']}")

    want = []
    for g in ("kinds", "errors"):
        if desc.get(g):
            want.append({f"{upper}_{k['name']}": k["value"] for k in desc[g]})
    if h["enums"] != want:
        bad.append(f"enums: header {h['enums']} vs description {want}")

    if sorted(h["opaque"]) != sorted(desc.get("opaque", [])):
        bad.append(f"opaque types: header {sorted(h['opaque'])} vs description {sorted(desc.get('opaque', []))}")

    hs = h["structs"]
    if sorted(hs) != sorted(s["name"] for s in desc.get("structs", [])):
        bad.append(f"structs: header {sorted(hs)} vs description {sorted(s['name'] for s in desc.get('structs', []))}")
    for s in desc.get("structs", []):
        if hs.get(s["name"]) != [ws(f["c"]) for f in s["fields"]]:
            bad.append(f"struct {s['name']}: header {hs.get(s['name'])} vs description {[ws(f['c']) for f in s['fields']]}")
        for f in s["fields"]:
            if not re.search(rf"\b{re.escape(f['name'])}\b", f["c"]):
                bad.append(f"struct {s['name']}: field name {f['name']} is not in its C text")

    hf = h["funcs"]
    if sorted(hf) != sorted(f["name"] for f in desc.get("functions", [])):
        bad.append(f"functions: header {sorted(hf)} vs description {sorted(f['name'] for f in desc.get('functions', []))}")
    for f in desc.get("functions", []):
        if hf.get(f["name"]) != ws(f["c"]):
            bad.append(f"function {f['name']}: header {hf.get(f['name'])} vs description {ws(f['c'])}")
        inner = f["c"].split("(", 1)[1].rsplit(")", 1)[0].strip()
        if inner and inner != "void":
            names = [p.strip().split()[-1].lstrip("*") for p in inner.split(",")]
            if names != [p["name"] for p in f["params"]]:
                bad.append(f"function {f['name']}: parameter names {names} vs {[p['name'] for p in f['params']]}")
    return bad


def selftest(header, desc):
    prefix = desc["prefix"]
    upper = prefix.rstrip("_").upper()
    fn0 = desc["functions"][0]["name"]
    fn_c = desc["functions"][0]["c"]
    mutants = {
        "ABI version bumped": (header.replace(f"{upper}_ABI_VERSION {desc['abi_version']}u", f"{upper}_ABI_VERSION {desc['abi_version'] + 1}u"), desc),
        "error code altered": (header.replace(f"{upper}_{desc['errors'][-1]['name']} = {desc['errors'][-1]['value']}", f"{upper}_{desc['errors'][-1]['name']} = 99"), desc),
        "function removed": (header.replace(f"{fn_c};", ""), desc),
        "extra function added": (header.replace("#ifdef __cplusplus\n}", f"int {prefix}extra(int x);\n#ifdef __cplusplus\n}}"), desc),
        "description ABI version drifted": (header, {**desc, "abi_version": desc["abi_version"] + 1}),
    }
    for name, (h2, d2) in mutants.items():
        if (h2, d2) == (header, desc):
            sys.exit(f"check_abi: self-test: mutation '{name}' changed nothing")
        if not check(h2, d2):
            sys.exit(f"check_abi: self-test: '{name}' was NOT rejected")
    return len(mutants)


def main():
    ap = argparse.ArgumentParser(description="Verify agreement between *.abi.json and C header.")
    ap.add_argument("abi_json", help="Path to *.abi.json")
    ap.add_argument("header", help="Path to C header")
    ap.add_argument("--selftest", action="store_true", help="Verify negative mutants are rejected")
    args = ap.parse_args()

    with open(args.abi_json, encoding="utf-8") as fh:
        desc = json.load(fh)
    with open(args.header, encoding="utf-8") as fh:
        header = fh.read()

    bad = check(header, desc)
    if bad:
        print("check_abi: header and ABI description disagree:", file=sys.stderr)
        for b in bad:
            print("  " + b, file=sys.stderr)
        sys.exit(1)

    n = selftest(header, desc) if args.selftest else 0
    extra = f"; {n} drifted variants each rejected" if n else ""
    print(f"check_abi: ok: {args.header} matches {args.abi_json} ({len(desc.get('functions', []))} functions, {len(desc.get('structs', []))} structs{extra})")


if __name__ == "__main__":
    main()
