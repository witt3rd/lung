#!/usr/bin/env python3
"""Allocation ratchet for the hot path (Tier 2; the FBIP / zero-allocation gap, made honest).

The compiled C of the verified runtime (`.lake/build/ir/**/*.c`) is scanned and the *allocation sites* in each hot function
(and the lambdas, `___redArg` specialisations and helpers Lean splits it into) are counted: constructor and object
allocations, closures, array growth and copies, strings. `scripts/alloc-baseline.txt` records the count each hot function has
today. The gate fails if any count goes UP (a change made the hot path allocate more) and says when one went DOWN, so the
baseline is lowered and the gain locked in. The target is zero, reached when the ring mailbox lands; until then this
prevents regress, it does not claim zero allocation.

  scripts/alloc_ratchet.py            # check against the baseline
  scripts/alloc_ratchet.py --update   # rewrite the baseline (after a reviewed improvement)
"""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
ir = root / ".lake" / "build" / "ir"
baseline_path = root / "scripts" / "alloc-baseline.txt"

# (module file under .lake/build/ir, C name prefix, label)
HOT = [
    ("Lung/Runtime.c", "lp_lung_Lung_pushRefusal", "Runtime.pushRefusal"),
    ("Lung/Runtime.c", "lp_lung_Lung_perform", "Runtime.perform"),
    ("Lung/Runtime.c", "lp_lung_Lung_llmComplete", "Runtime.llmComplete"),
    ("Lung/Runtime.c", "lp_lung_Lung_runOne", "Runtime.runOne"),
    ("Lung/Runtime.c", "lp_lung_Lung_requestCancel", "Runtime.requestCancel"),
    ("Lung/Runtime.c", "lp_lung_Lung_inject", "Runtime.inject"),
    ("Lung/Runtime.c", "lp_lung_Lung_applyAction", "Runtime.applyAction"),
    ("LungSpec/Agent.c", "lp_lung_LungSpec_agentStep", "Agent.agentStep"),
    ("LungSpec/Agent.c", "lp_lung_LungSpec_Agent_issue", "Agent.issue"),
    ("LungSpec/Agent.c", "lp_lung_LungSpec_Agent_fit", "Agent.fit"),
    ("LungSpec/Handoff.c", "lp_lung_LungSpec_agentStepH", "Handoff.agentStepH"),
]
ALLOC = re.compile(r"\b(lean_alloc_ctor|lean_alloc_small_object|lean_alloc_object|lean_alloc_closure|lean_mk_string|"
                   r"lean_array_push|lean_copy_expand_array|lean_copy_array|lean_alloc_array|lean_mk_empty_array)\b")

def count(path, prefix):
    if not path.exists():
        return None
    total, depth, name, nfun = 0, 0, "", 0
    fn_start = re.compile(r"^(?:LEAN_EXPORT |static )?[a-z_0-9]+\*? (lp_lung_[A-Za-z0-9_]+)\(.*\)\s*\{$")
    for line in path.read_text().splitlines():
        if depth == 0:
            m = fn_start.match(line)
            if m:
                name, depth = m.group(1), 1
                nfun += name.startswith(prefix)
            continue
        if name.startswith(prefix):
            total += len(ALLOC.findall(line))
        depth += line.count("{") - line.count("}")   # the generated C is not indented: track braces, not columns
    return (total, nfun)

current = {}
for f, prefix, label in HOT:
    c = count(ir / f, prefix)
    if c is None:
        print(f"alloc ratchet: {f} not built (run `lake build` first)", file=sys.stderr); sys.exit(2)
    if c[1] == 0:    # a hot function that is not found must not read as "zero allocations"
        print(f"alloc ratchet: no function {prefix}* in {f}: the hot-path list is stale", file=sys.stderr); sys.exit(2)
    current[label] = c[0]

if "--update" in sys.argv:
    baseline_path.write_text("# allocation sites per hot function (scripts/alloc_ratchet.py); lower is better, the target is 0\n" +
                             "".join(f"{k} {v}\n" for k, v in current.items()))
    print("baseline updated"); sys.exit(0)

base = {}
for l in baseline_path.read_text().splitlines():
    if l and not l.startswith("#"):
        k, v = l.split(); base[k] = int(v)
bad = 0
for k, v in current.items():
    b = base.get(k)
    if b is None:
        print(f"alloc ratchet: no baseline for {k} (now {v}); run --update", file=sys.stderr); bad += 1
    elif v > b:
        print(f"alloc ratchet: {k} allocates MORE: {v} sites, baseline {b}", file=sys.stderr); bad += 1
    elif v < b:
        print(f"alloc ratchet: {k} improved: {v} < baseline {b}: run --update to lock it in")
total, btotal = sum(current.values()), sum(base.values())
print(f"alloc ratchet: {total} allocation sites across {len(current)} hot functions (baseline {btotal}); target 0")
sys.exit(1 if bad else 0)
