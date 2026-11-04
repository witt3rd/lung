#!/usr/bin/env python3
"""The generated-C gate (Tier 2): what the compiler made of the spec's machine (decision 0008; docs/lean4c.md is the method).

VBMA's claim is about the C that Lean emits from the specified machine, so this measures that C and nothing else. Starting from the entry points
the driver calls (`ROOTS`: the host step, the inbox decision, the fleet verbs, recovery), it follows every call in `.lake/build/ir/**/*.c` (including
closures built by address) and counts, over the functions *reachable* from them,

  alloc    heap allocation sites (constructors, closures, strings, array growth/copies, big nats)
  apply    indirect calls (`lean_apply_n`: a function-valued field or closure the compiler could not specialise)
  panic    `lean_panic` sites (must be 0: a proof-carrying machine has no panic path)
  reuse    in-place reuse checks (`lean_is_exclusive`: the Perceus/FBIP reset-reuse the compiler found)
  rc       reference-count operations

Reachability matters: the compiler also emits eliminators, match splitters and other proof infrastructure that never run; counting the whole module
overstated the machine (868 sites; 156 reachable from the host step). `scripts/cgate-baseline.txt` records the numbers per module; the gate FAILS if
alloc, apply or rc rises in any module, if a module or root appears that is not in the baseline, if a root is missing from the C (the gate would be
vacuous), or if there is a panic site. `--write` lowers the baseline (it refuses a rise). The target for alloc and apply is 0 on the hot path: a ratchet, not a proof.

The allocation total has a baseline (the ceiling, the per-module sum) and a TARGET (`alloc_target`, where it is meant to be; the closure gate's
`handler_mass_target` is the model). A baseline raised on purpose records its target with it: a baseline without a target fails, a target above
the baseline fails, and every run prints `alloc sites are N above target` while the measured total exceeds the target, so a re-base is a visible debt.
`--rebase` raises the baseline on purpose (it keeps the recorded target, or takes `--target N`; it refuses to write with no target); `--write` keeps
the target and lowers it with the total, never raises it. `--baseline PATH` reads/writes another file (the Tier 1 self-tests).
"""
import re, sys, pathlib, collections

root = pathlib.Path(__file__).resolve().parent.parent
ir = root / ".lake" / "build" / "ir"
base = root / "scripts" / "cgate-baseline.txt"
if "--baseline" in sys.argv: base = pathlib.Path(sys.argv[sys.argv.index("--baseline") + 1])
HEADER_LINE = "# per-module counts over the generated C reachable from the machine's entry points (scripts/cgate.py); alloc/apply/rc may only fall, panic is 0; alloc_target is where the allocation total is meant to be\n"
ROOTS = ["lp_lung_LungSpec_System_hostStep", "lp_lung_LungSpec_System_Host_enqueue", "lp_lung_LungSpec_System_intake",
         "lp_lung_LungSpec_System_inboxEvent", "lp_lung_LungSpec_System_agentInit", "lp_lung_LungSpec_System_replayHost",
         "lp_lung_LungSpec_Steward_verb", "lp_lung_LungSpec_Steward_memberDone", "lp_lung_LungSpec_Chief_verb",
         "lp_lung_LungSpec_Chief_memberDone", "lp_lung_LungSpec_Chief_resolve"]
ALLOC = re.compile(r"\b(lean_alloc_ctor|lean_alloc_small_object|lean_alloc_closure|lean_mk_string\w*|lean_array_push|lean_copy_expand_array|"
                   r"lean_copy_array|lean_alloc_array|lean_mk_empty_array\w*|lean_nat_big\w*)\b")
KEYS = ["funcs", "alloc", "apply", "panic", "reuse", "rc"]
HEADER = re.compile(r"^(?:LEAN_EXPORT |static )?[\w\* ]+?\b([A-Za-z_]\w*)\([^;]*\)\s*\{$")

def definitions(directory=ir):
    defs = {}
    for p in directory.rglob("*.c"):
        lines = p.read_text().split("\n"); mod = str(p.relative_to(directory)).removesuffix(".c"); i = 0
        while i < len(lines):
            m = HEADER.match(lines[i])
            if m and not lines[i].startswith(("if", "for", "while", "switch")):
                depth, j = lines[i].count("{") - lines[i].count("}"), i
                while depth > 0 and j + 1 < len(lines):
                    j += 1; depth += lines[j].count("{") - lines[j].count("}")
                defs[m.group(1)] = (mod, "\n".join(lines[i:j + 1])); i = j
            i += 1
    return defs

def reachable(defs, roots):
    missing = [r for r in roots if r not in defs]
    seen, stack = set(), [r for r in roots if r in defs]
    while stack:
        n = stack.pop()
        if n in seen: continue
        seen.add(n)
        body = defs[n][1]
        for c in re.findall(r"\b([A-Za-z_]\w*)\(", body) + re.findall(r"\(void\*\)\(([A-Za-z_]\w*)\)", body):
            if c in defs: stack.append(c)
    return seen, missing

def measure(defs, seen):
    per = collections.defaultdict(collections.Counter)
    for n in seen:
        mod, b = defs[n]
        c = per[mod]
        c["funcs"] += 1; c["alloc"] += len(ALLOC.findall(b)); c["apply"] += len(re.findall(r"lean_apply_\d+", b))
        c["panic"] += b.count("lean_panic"); c["reuse"] += b.count("lean_is_exclusive"); c["rc"] += len(re.findall(r"lean_(?:inc|dec)\w*\(", b))
    return {m: {k: c[k] for k in KEYS} for m, c in sorted(per.items())}

def load():
    out = {}
    for l in base.read_text().splitlines():
        if l.startswith("#") or not l.strip() or l.startswith("alloc_target "): continue
        m, *kv = l.split()
        out[m] = {k: int(v) for k, v in (x.split("=") for x in kv)}
    return out

def load_target():
    for l in base.read_text().splitlines():
        if l.startswith("alloc_target "): return int(l.split()[1])
    return None

def total(cur): return sum(c["alloc"] for c in cur.values())

def target_check(measured, ceiling, target):
    """(failures, notices): a baseline needs a target at or below its ceiling; above-target is a visible debt on every run."""
    if target is None: return [f"alloc baseline {ceiling} has no alloc_target (a re-base records where the allocation total is meant to be)"], []
    if target > ceiling: return [f"alloc_target {target} is above the baseline {ceiling}"], []
    return [], ([f"alloc sites are {measured - target} above target ({measured} now, target {target}; the debt is recorded in {base.name})"] if measured > target else [])

def compare(cur, old):
    bad, better = [], []
    for m, c in cur.items():
        o = old.get(m)
        if o is None: bad.append(f"{m}: reachable from the machine's entry points but not in the baseline"); continue
        for k in ("alloc", "apply", "rc"):
            if c[k] > o[k]: bad.append(f"{m}: {k} rose {o[k]} -> {c[k]}")
            elif c[k] < o[k]: better.append(f"{m}: {k} fell {o[k]} -> {c[k]}")
        if c["panic"]: bad.append(f"{m}: {c['panic']} lean_panic site(s); the machine has no panic path")
    return bad, better

def show(cur):
    t = {k: sum(c[k] for c in cur.values()) for k in KEYS}
    return (f"generated C reachable from the machine's entry points: {t['funcs']} functions, {t['alloc']} allocation sites, {t['apply']} indirect calls, "
            f"{t['panic']} panics, {t['reuse']} in-place reuse checks, {t['rc']} refcount ops")

if __name__ == "__main__":
    defs = definitions()
    seen, missing = reachable(defs, ROOTS)
    if missing: sys.exit("cgate: entry points not found in the generated C (the gate would be vacuous): " + ", ".join(missing))
    cur = measure(defs, seen)
    if "--write" in sys.argv or "--rebase" in sys.argv:
        arg = lambda n: int(sys.argv[sys.argv.index(n) + 1]) if n in sys.argv else None
        old_t = load_target() if base.exists() else None
        tgt = arg("--target") if arg("--target") is not None else old_t
        if tgt is None: sys.exit("cgate: a baseline needs an alloc_target (--target N, or one already recorded); nothing written")
        if "--rebase" not in sys.argv and base.exists():
            bad = compare(cur, load())[0]
            if bad: sys.exit("cgate: --write accepts improvements only (use --rebase --target N on purpose):\n  " + "\n  ".join(bad))
        if arg("--target") is None: tgt = min(tgt, total(cur))   # the target only falls with the total, never rises by itself
        if tgt > total(cur): sys.exit(f"cgate: --target {tgt} is above the measured total {total(cur)}; nothing written")
        base.write_text(HEADER_LINE + f"alloc_target {tgt}\n" + "".join(f"{m} " + " ".join(f"{k}={c[k]}" for k in KEYS) + "\n" for m, c in cur.items()))
        print("cgate: baseline written;", show(cur), f"(alloc target {tgt})"); sys.exit(0)
    if "--top" in sys.argv:
        fn = sorted(((len(ALLOC.findall(defs[n][1])), len(re.findall(r"lean_apply_\d+", defs[n][1])), n) for n in seen), reverse=True)[:25]
        for a, ap, n in fn: print(f"  {a:3} alloc {ap:3} apply  {n}")
    # the gate can fail (docs/studies/check-failure-modes.md): zeros are refused, a panic is refused, a missing root is refused
    zero = {m: {k: 0 for k in KEYS} for m in cur}
    if not compare(cur, zero)[0]: sys.exit("cgate: the gate cannot fail (zero baseline accepted)")
    if not compare({m: dict(c, panic=1) for m, c in cur.items()}, load())[0]: sys.exit("cgate: the gate cannot fail (a panic site was accepted)")
    if not reachable({"a": ("m", "a(){ b(); }"), "b": ("m", "b(){ }")}, ["a"])[0] == {"a", "b"}: sys.exit("cgate: reachability does not follow calls")
    # the allocation target: no target fails, a target above the ceiling fails, above-target is printed, at-target is silent
    if not target_check(10, 10, None)[0] or not target_check(10, 10, 11)[0]: sys.exit("cgate: the gate cannot fail (a baseline with no target, or a target above it, was accepted)")
    if not any("alloc sites are 3 above target" in n for n in target_check(10, 10, 7)[1]) or target_check(10, 10, 10)[1]: sys.exit("cgate: the above-target notice is wrong")
    print(show(cur))
    old = load()
    bad, better = compare(cur, old)
    tbad, notices = target_check(total(cur), sum(o["alloc"] for o in old.values()), load_target())
    bad += tbad
    for n in notices: print("cgate:", n)
    for b in better: print("  improved:", b)
    if bad:
        print("cgate: FAILED"); [print("  " + b) for b in bad]; sys.exit(1)
    print("cgate: ok")
