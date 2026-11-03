#!/usr/bin/env python3
"""The in-place-update gate (Tier 1): which of the machine's state updates reuse their input's cells, and which allocate fresh (docs/trusted-compiler.md).

cgate.py counts `lean_is_exclusive`, "the compiler emitted reuse checks". That is not "updates happen in place". This reads the same C and, per named state-update
function (host step, agent, fleet), separates the allocation sites Lean emitted as the *fallback of a reset/reuse pair* (`v_reuseFailAlloc_N = lean_alloc_*`: the
cell is reused when the input is unshared, allocated only when it is shared) from every other site (`fresh`: allocated on every path), and counts the reset tokens
that some path drops unused (`lean_del_object`: a reset that bought nothing there).

  reuse   reset/reuse pairs: an update that is in place when the old state is unshared
  fresh   allocation sites with no reset to take the cell from (constructor, closure, string, array growth): always allocate
  wasted  reset tokens a path discards (`lean_del_object`)

`scripts/fbip-baseline.txt` records them per function; the gate FAILS if `fresh` rises or `reuse` falls in any function, if a named function is missing from the C (renamed
or vacuous), or if the self-tests below do not fail when they must. `--write` accepts improvements only; `--rebase` re-bases on purpose. `--top` lists every reachable function.
What it does not show: whether the *caller* holds the only reference at run time (that decides if a reuse check passes), and nothing here is a proof.
"""
import re, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cgate

base = cgate.root / "scripts" / "fbip-baseline.txt"
P = "lp_lung_LungSpec_"
GROUPS = {
    "host":  ["System_hostStep", "System_hostTurn", "System_Host_enqueue", "System_intake", "System_turnStep", "System_Turn_settle", "System_Turn_settleGate", "System_liftEff", "System_actsOf"],
    "agent": ["agentStep", "Agent_issue", "Agent_failWith", "Agent_rebase", "Agent_charge", "Agent_fit", "elideUntil", "elideMid", "elideFirst", "overflowRecover"],
    "fleet": ["Chief_verb", "Chief_memberDone", "Chief_resolve", "Chief_State_start", "Chief_State_modify", "Chief_State_finish",
              "Steward_verb", "Steward_memberDone", "Steward_delegateSlot", "Steward_State_start", "Steward_State_modify", "Steward_State_finish", "Task_step", "System_delegate"],
}
KEYS = ["fresh", "reuse", "wasted"]

def count(body):
    reuse = len(re.findall(r"\bv_reuseFailAlloc_\d+_ = lean_alloc\w*\(", body))
    return {"fresh": len(cgate.ALLOC.findall(body)) - reuse, "reuse": reuse, "wasted": body.count("lean_del_object")}

def verdict(c):
    return "fresh" if c["fresh"] and not c["reuse"] else "mixed" if c["fresh"] else "in place" if c["reuse"] else "no alloc"

def load(path=base):
    out = {}
    for l in path.read_text().splitlines():
        if l.startswith("#") or not l.strip(): continue
        n, *kv = l.split()
        out[n] = {k: int(v) for k, v in (x.split("=") for x in kv)}
    return out

def compare(cur, old):
    bad, better = [], []
    for n, c in cur.items():
        o = old.get(n)
        if o is None: bad.append(f"{n}: not in the baseline"); continue
        if c["fresh"] > o["fresh"]: bad.append(f"{n}: fresh allocations rose {o['fresh']} -> {c['fresh']}")
        elif c["fresh"] < o["fresh"]: better.append(f"{n}: fresh allocations fell {o['fresh']} -> {c['fresh']}")
        if c["reuse"] < o["reuse"]: bad.append(f"{n}: in-place reuse sites fell {o['reuse']} -> {c['reuse']}")
        elif c["reuse"] > o["reuse"]: better.append(f"{n}: in-place reuse sites rose {o['reuse']} -> {c['reuse']}")
    return bad, better

def selftest(cur, old):
    """The gate must be able to fail (docs/studies/check-failure-modes.md)."""
    synth = "f(){ x = lean_alloc_ctor(0,1,0);\n if (v_isShared_1_ == 0) { y = x; } else { v_reuseFailAlloc_2_ = lean_alloc_ctor(1,1,0); }\n lean_del_object(z); }"
    if count(synth) != {"fresh": 1, "reuse": 1, "wasted": 1}: sys.exit("fbip: the counter does not separate reuse fallbacks from fresh allocations")
    n = next(iter(cur))
    if not compare({n: dict(cur[n], fresh=cur[n]["fresh"] + 1)}, old)[0]: sys.exit("fbip: the gate cannot fail (a new fresh allocation was accepted)")
    if not compare({n: dict(cur[n], reuse=cur[n]["reuse"] - 1)}, old)[0]: sys.exit("fbip: the gate cannot fail (a lost reuse site was accepted)")
    if not compare({"lp_new": {"fresh": 0, "reuse": 0, "wasted": 0}}, old)[0]: sys.exit("fbip: the gate cannot fail (an unlisted function was accepted)")
    if not compare(cur, {m: dict(c, reuse=c["reuse"] + 1) for m, c in cur.items()})[0]: sys.exit("fbip: the gate cannot fail (a baseline above the measured reuse was accepted)")

if __name__ == "__main__":
    defs = cgate.definitions()
    seen, missing = cgate.reachable(defs, cgate.ROOTS)
    names = [(g, P + f) for g, fs in GROUPS.items() for f in fs]
    gone = [n for _, n in names if n not in defs]
    if missing or gone: sys.exit("fbip: named functions not found in the generated C (renamed? the gate would be vacuous): " + ", ".join(missing + gone))
    cur = {n: count(defs[n][1]) for _, n in names}
    if "--top" in sys.argv:
        for g, n in names: print(f"  {g:5} {verdict(cur[n]):8} fresh={cur[n]['fresh']:3} reuse={cur[n]['reuse']:3} wasted={cur[n]['wasted']:3}  {n.removeprefix(P)}")
    allr = {n: count(defs[n][1]) for n in seen}
    tot = {k: sum(c[k] for c in allr.values()) for k in KEYS}
    inn = {k: sum(cur[n][k] for n in cur) for k in KEYS}
    if "--write" in sys.argv or "--rebase" in sys.argv:
        if "--rebase" not in sys.argv and base.exists():
            bad, _ = compare(cur, load())
            if bad: sys.exit("fbip: --write accepts improvements only (use --rebase on purpose):\n  " + "\n  ".join(bad))
        base.write_text("# per state-update function over the generated C (scripts/fbip.py): fresh may only fall, reuse may only rise\n" +
                        "".join(f"{n} " + " ".join(f"{k}={cur[n][k]}" for k in KEYS) + "\n" for _, n in names))
        print("fbip: baseline written"); sys.exit(0)
    old = load()
    selftest(cur, old)
    kinds = {}
    for g, n in names: kinds.setdefault(verdict(cur[n]), []).append(n.removeprefix(P))
    print(f"state updates ({len(names)}): " + "; ".join(f"{len(v)} {k}" for k, v in sorted(kinds.items())) +
          f". Their sites: {inn['reuse']} reuse (in place when unshared), {inn['fresh']} fresh, {inn['wasted']} reset tokens dropped. "
          f"All {len(seen)} reachable functions: {tot['reuse']} reuse, {tot['fresh']} fresh.")
    print("  allocate fresh only: " + ", ".join(kinds.get("fresh", [])) if kinds.get("fresh") else "  no state update allocates fresh only")
    bad, better = compare(cur, old)
    for b in better: print("  improved:", b)
    if bad:
        print("fbip: FAILED"); [print("  " + b) for b in bad]; sys.exit(1)
    print("fbip: ok")
