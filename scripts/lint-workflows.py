#!/usr/bin/env python3
"""Lint: every .github/workflows/*.y*ml parses and is structurally a workflow (a broken one makes GitHub start ZERO jobs and Tier 1/2 silently stop).
Rules: top-level `on` and a non-empty `jobs`; every job has `runs-on` (or `uses`) and, unless it calls a reusable workflow, a non-empty `steps`;
every step is a mapping with exactly one of `uses`/`run`; `with` only on a `uses` step; `needs` names existing jobs.
Run with no args on the repo, or with files. `--selftest` proves each rule fires on a known-bad workflow. (actionlint, when mise provides it, is stricter; this needs only python+yaml.)"""
import glob, sys, tempfile, os
try:
    import yaml
except ImportError:
    # a python that mise provides (chef) has no PyYAML, and Tier 1 runs under `mise exec`: that made every Tier 1 there fail at this lint (2026-11-05). Run again under the system python, once.
    for alt in ("/usr/bin/python3", "/usr/local/bin/python3"):
        if sys.executable != alt and os.path.exists(alt) and not os.environ.get("LINT_WORKFLOWS_REEXEC"):
            os.environ["LINT_WORKFLOWS_REEXEC"] = "1"; os.execv(alt, [alt] + sys.argv)
    sys.exit("lint-workflows: PyYAML is not importable here and no system python3 has it (distro package python-yaml, or pip install pyyaml)")

def check(path):
    errs = []
    try:
        d = yaml.safe_load(open(path))
    except Exception as e:
        return [f"{path}: does not parse: {e}"]
    if not isinstance(d, dict): return [f"{path}: not a mapping"]
    if "on" not in d and True not in d: errs.append(f"{path}: no `on`")   # YAML 1.1 reads the key `on` as True
    jobs = d.get("jobs")
    if not isinstance(jobs, dict) or not jobs: return errs + [f"{path}: no jobs"]
    for j, v in sorted(jobs.items()):
        if not isinstance(v, dict): errs.append(f"{path}: job {j} is not a mapping"); continue
        if "uses" in v: continue
        if "runs-on" not in v: errs.append(f"{path}: job {j} has no runs-on")
        steps = v.get("steps")
        if not isinstance(steps, list) or not steps: errs.append(f"{path}: job {j} has no steps"); continue
        for i, s in enumerate(steps):
            if not isinstance(s, dict): errs.append(f"{path}: job {j} step {i + 1} is not a mapping"); continue
            if ("uses" in s) == ("run" in s): errs.append(f"{path}: job {j} step {i + 1} ({s.get('name', '?')}) must have exactly one of uses/run")
            if "with" in s and "uses" not in s: errs.append(f"{path}: job {j} step {i + 1} ({s.get('name', '?')}) has `with` without `uses`")
        needs = v.get("needs", [])
        for n in ([needs] if isinstance(needs, str) else needs):
            if n not in jobs: errs.append(f"{path}: job {j} needs unknown job {n}")
    return errs

GOOD = "on: push\njobs:\n  a:\n    runs-on: x\n    steps:\n      - uses: actions/checkout@v4\n        with:\n          fetch-depth: 0\n      - run: echo hi\n"
BAD = {
    "with under run": "on: push\njobs:\n  a:\n    runs-on: x\n    steps:\n      - uses: a/b@v1\n      - run: echo\n        with:\n          x: 1\n",
    "no jobs": "on: push\n",
    "uses and run": "on: push\njobs:\n  a:\n    runs-on: x\n    steps:\n      - uses: a/b@v1\n        run: echo\n",
    "unparsable": "on: push\njobs: [\n",
    "unknown needs": "on: push\njobs:\n  a:\n    runs-on: x\n    needs: z\n    steps:\n      - run: echo\n",
}

def selftest():
    with tempfile.TemporaryDirectory() as t:
        def w(s):
            p = os.path.join(t, "w.yml"); open(p, "w").write(s); return p
        if check(w(GOOD)): sys.exit(f"lint-workflows: self-test: flagged a good workflow: {check(w(GOOD))}")
        for name, s in sorted(BAD.items()):
            if not check(w(s)): sys.exit(f"lint-workflows: self-test: did not flag: {name}")

if __name__ == "__main__":
    selftest()
    files = [a for a in sys.argv[1:] if a != "--selftest"] or sorted(glob.glob(".github/workflows/*.yml") + glob.glob(".github/workflows/*.yaml"))
    errs = [e for f in files for e in check(f)]
    if errs:
        print("tier1: invalid workflow file(s):", *errs, sep="\n", file=sys.stderr); sys.exit(1)
    print(f"lint-workflows: {len(files)} workflow file(s), ok")
