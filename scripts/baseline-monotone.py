#!/usr/bin/env python3
"""Baselines are tied to main (F3). Every ratchet baseline is compared with the copy at the MERGE-BASE with <base> (default origin/main), a commit the PR
does not control. A value that moved in the bad direction FAILS (a lower-is-better key rose or appeared, a higher-is-better key fell or vanished, a
closure-handlers / closure-refined line was added), unless scripts/baseline-approvals.txt AS IT EXISTS AT THE MERGE-BASE already authorizes exactly
that move: `file | key | from | to | reason | date` ("-" = absent, "+" = a set line present). Approval-before-use: a PR cannot approve itself; an
approval added by the PR is only effective for the next one. Improvements pass. The working-tree files are compared (uncommitted edits count).
    scripts/baseline-monotone.py [<base>]      exit 0: monotone; 1: a bad move (listed); 2: cannot decide (no base, no merge-base: fails closed)
A new key counts as a rise from "-" even at its measured value (needs an approval line). The gate-defining files can still be edited by an owner-merged
PR: that is the owner's word, not a hole. The negative self-tests: scripts/test_baseline_monotone.sh."""
import subprocess, sys, pathlib
S = "scripts/"; APPROVALS = S + "baseline-approvals.txt"
LO, HI, SET = "lo", "hi", "set"

def sh(*a, check=True):
    r = subprocess.run(a, capture_output=True, text=True)
    if check and r.returncode: raise RuntimeError(f"{' '.join(a)}: {r.stderr.strip()}")
    return r

def rows(text):
    for l in text.splitlines():
        l = l.split("#")[0].strip()
        if l: yield l.split()

def kv(toks): return dict(t.split("=", 1) for t in toks[1:] if "=" in t)

def p_closure(text):
    o = {}
    for t in rows(text):
        if t[0] == "specified_share" and len(t) == 3: o[t[0]] = ((int(t[1]), int(t[2])), HI)
        elif len(t) == 2: o[t[0]] = (int(t[1]), LO)
    return o
def p_cgate(text):
    o = {}
    for t in rows(text):
        if t[0] == "alloc_target": o[t[0]] = (int(t[1]), LO)
        else: o.update({f"{t[0]} {k}": (int(v), LO) for k, v in kv(t).items() if k in ("alloc", "apply", "rc", "panic")})
    return o
def p_fbip(text):
    o = {}
    for t in rows(text):
        for k, v in kv(t).items():
            if k in ("fresh", "reuse"): o[f"{t[0]} {k}"] = (int(v), LO if k == "fresh" else HI)
    return o
def p_ledger(text): return {t[0]: (int(t[1]), HI if t[0] == "proved" else LO) for t in rows(text) if t[0] in ("proved", "open")}
def p_set(text): return {" ".join(t): (1, SET) for t in rows(text)}
FILES = {"closure-baseline.txt": p_closure, "cgate-baseline.txt": p_cgate, "fbip-baseline.txt": p_fbip, "ledger-baseline.txt": p_ledger,
         "closure-handlers.txt": p_set, "closure-refined.txt": p_set,
         "pinned-libs.lock": p_set}   # a pinned library (decision 0015): a new or changed lock line is a rise, approved on the base before use ("-" -> "+", the line's fields joined by one space)

def fmt(v, d): return "+" if d == SET else "-" if v is None else f"{v[0]}/{v[1]}" if isinstance(v, tuple) else str(v)
def moved(old, new, d):
    """(bad?, from, to) for one key; old/new None = absent."""
    if d == SET: return new is not None and old is None, fmt(old, d), fmt(new, d)
    if old is None: return d == LO, "-", fmt(new, d)
    if new is None: return d == HI, fmt(old, d), "-"
    if d == LO: bad = new > old
    else: bad = new[0] * old[1] < old[0] * new[1] if isinstance(new, tuple) else new < old
    return bad, fmt(old, d), fmt(new, d)

def resolve(base):
    if sh("git", "rev-parse", "--verify", "-q", base + "^{commit}", check=False).returncode:
        remote, _, ref = base.partition("/")        # CI shallow clone: origin/main is not there; fetch the base ref
        if ref: sh("git", "fetch", "-q", "--no-tags", remote, f"+refs/heads/{ref}:refs/remotes/{base}", check=False)
        if sh("git", "rev-parse", "--verify", "-q", base + "^{commit}", check=False).returncode: raise RuntimeError(f"base {base} is not available")
    mb = sh("git", "merge-base", "HEAD", base, check=False)
    if mb.returncode and sh("git", "rev-parse", "--is-shallow-repository").stdout.strip() == "true":
        sh("git", "fetch", "-q", "--no-tags", "--unshallow", base.partition("/")[0], f"+refs/heads/{base.partition('/')[2]}:refs/remotes/{base}", check=False); mb = sh("git", "merge-base", "HEAD", base, check=False)
    if mb.returncode: raise RuntimeError(f"no merge-base of HEAD and {base}")
    return mb.stdout.strip()

def at(mb, path):
    r = sh("git", "show", f"{mb}:{path}", check=False)
    return r.stdout if r.returncode == 0 else None

def main(base):
    mb = resolve(base)
    appr = {tuple(x.strip() for x in l.split("|")[:4]) for l in (at(mb, APPROVALS) or "").splitlines()
            if not l.lstrip().startswith("#") and len(l.split("|")) >= 6 and all(x.strip() for x in l.split("|")[4:6])}
    fails = []
    for name, parse in FILES.items():
        path = S + name; old_t = at(mb, path); f = pathlib.Path(path)
        if old_t is None and not f.exists(): continue
        if not f.exists(): fails.append(f"{name}: deleted (it exists at the merge-base)"); continue
        old, new = parse(old_t or ""), parse(f.read_text())
        for k in sorted(set(old) | set(new)):
            d = (new.get(k) or old[k])[1]; bad, a, b = moved((old.get(k) or (None,))[0], (new.get(k) or (None,))[0], d)
            if bad and (name, k, a, b) not in appr: fails.append(f"{name}: {k}: {a} -> {b} (worse than {mb[:10]}, no approval at the merge-base)")
    if fails:
        print("baseline-monotone: a baseline moved in the bad direction (a rise needs a line in scripts/baseline-approvals.txt that is already on the base):", file=sys.stderr)
        print("  " + "\n  ".join(fails), file=sys.stderr); return 1
    print(f"baseline-monotone: ok (every baseline is no worse than at {mb[:10]}, merge-base with {base})"); return 0

if __name__ == "__main__":
    try: sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "origin/main"))
    except RuntimeError as e: print(f"baseline-monotone: cannot decide (fails closed): {e}", file=sys.stderr); sys.exit(2)
