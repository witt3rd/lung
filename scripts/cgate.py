#!/usr/bin/env python3
"""The generated-C gate (Tier 2): what the compiler made of the spec's machine (decision 0008; docs/lean4c.md is the method).

VBMA's claim is about the C that Lean emits from the specified machine, so this measures that C and nothing else: for every module of the machine
(`MACHINE`), in `.lake/build/ir/LungSpec/<m>.c`, it counts

  alloc    heap allocation sites (constructors, closures, strings, array growth/copies, big nats)
  apply    indirect calls (`lean_apply_n`: a closure or a function-valued field the compiler could not specialise)
  panic    `lean_panic` sites (must be 0: a proof-carrying machine has no panic path)
  reuse    in-place reuse checks (`lean_is_exclusive`: the Perceus/FBIP reset-reuse the compiler found)
  rc       reference-count operations (inc/dec)

`scripts/cgate-baseline.txt` records the per-module numbers. The gate FAILS if alloc, apply or rc rises in any module, or panic is not 0; it says
when one fell, so the baseline is lowered and the gain locked in (`--write`). The target for alloc and apply is 0 on the hot path; this is a ratchet,
not a proof of zero allocation. It replaces `alloc_ratchet.py`, which named the old runtime's functions and so measured nothing that runs.
"""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
ir = root / ".lake" / "build" / "ir" / "LungSpec"
base = root / "scripts" / "cgate-baseline.txt"
MACHINE = ["Agent", "AgentCore", "Handoff", "Turn", "Host", "Persist", "InboxIntake", "Context", "Admission", "Verifier",
           "Steward", "Chief", "Policy", "System", "Tools", "Actor"]
ALLOC = re.compile(r"\b(lean_alloc_ctor|lean_alloc_small_object|lean_alloc_closure|lean_mk_string\w*|lean_array_push|lean_copy_expand_array|"
                   r"lean_copy_array|lean_alloc_array|lean_mk_empty_array\w*|lean_nat_big\w*)\b")
KEYS = ["alloc", "apply", "panic", "reuse", "rc"]

def measure(text):
    body = "\n".join(l for l in text.splitlines() if not l.startswith("LEAN_EXPORT") or l.endswith("{"))   # definitions, not declarations
    return {"alloc": len(ALLOC.findall(body)), "apply": len(re.findall(r"lean_apply_\d+", body)), "panic": len(re.findall(r"lean_panic", body)),
            "reuse": len(re.findall(r"lean_is_exclusive", body)), "rc": len(re.findall(r"lean_(?:inc|dec)\w*\(", body))}

def current(directory=ir):
    out = {}
    for m in MACHINE:
        p = directory / f"{m}.c"
        if not p.exists():
            sys.exit(f"cgate: {p} is missing (build first)")
        out[m] = measure(p.read_text())
    return out

def load():
    out = {}
    for l in base.read_text().splitlines():
        if l.startswith("#") or not l.strip():
            continue
        m, *kv = l.split()
        out[m] = {k: int(v) for k, v in (x.split("=") for x in kv)}
    return out

def compare(cur, old):
    bad, better = [], []
    for m, c in cur.items():
        o = old.get(m)
        if o is None:
            bad.append(f"{m}: new module in the machine, no baseline"); continue
        for k in ("alloc", "apply", "rc"):
            if c[k] > o[k]: bad.append(f"{m}: {k} rose {o[k]} -> {c[k]}")
            elif c[k] < o[k]: better.append(f"{m}: {k} fell {o[k]} -> {c[k]}")
        if c["panic"] != 0: bad.append(f"{m}: {c['panic']} lean_panic site(s); the machine has no panic path")
    return bad, better

def show(cur):
    tot = {k: sum(c[k] for c in cur.values()) for k in KEYS}
    return f"generated C of the machine: {tot['alloc']} allocation sites, {tot['apply']} indirect calls, {tot['panic']} panics, {tot['reuse']} in-place reuse checks, {tot['rc']} refcount ops over {len(cur)} modules"

if __name__ == "__main__":
    cur = current()
    if "--write" in sys.argv:
        base.write_text("# per-module counts in the generated C of the machine (scripts/cgate.py); alloc/apply/rc may only fall, panic is 0\n" +
                        "".join(f"{m} " + " ".join(f"{k}={c[k]}" for k in KEYS) + "\n" for m, c in cur.items()))
        print("cgate: baseline written;", show(cur)); sys.exit(0)
    bad, better = compare(cur, load())
    # the gate can fail (docs/studies/check-failure-modes.md): against a baseline of zeros every module regresses, and a panic is refused
    zero = {m: {k: 0 for k in KEYS} for m in cur}
    if not compare(cur, zero)[0]:
        sys.exit("cgate: the gate cannot fail (zero baseline accepted)")
    if not compare({m: dict(c, panic=1) for m, c in cur.items()}, load())[0]:
        sys.exit("cgate: the gate cannot fail (a panic site was accepted)")
    print(show(cur))
    for b in better: print("  improved:", b)
    if bad:
        print("cgate: FAILED"); [print("  " + b) for b in bad]; sys.exit(1)
    print("cgate: ok")
