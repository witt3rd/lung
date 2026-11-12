#!/usr/bin/env python3
"""The harness's finish check: cheap, and SELECTED by the diff (docs/decisions/0020-finish-check.md). Run from a worktree.
  scripts/gate-finish.py --jail      what can be judged INSIDE the crew jail (scripts/ and .git read-only, a private HOME): the finish gate of scripts/task
  scripts/gate-finish.py --outside   everything the diff selects, nothing excluded, run by scripts/task in the harness after the finish
The change is the working tree against HEAD (what the harness commits). Checks, by what changed:
  docs: every closure figure a changed doc states ("N spec/handler/UNVERIFIED definitions", "N mass", "N target") is one that scripts/ClosureGate.lean prints or scripts/closure-baseline.txt records
  Lean/substrate: the build (warnings are errors); the tests scripts/select-tests.py selects for the diff (a file it cannot place selects all): run OUTSIDE, once, never in the jail (LUNG_FINISH_JAIL_TESTS=1: the old split, see main())
Three verdicts, the last line is `finish-check: VERDICT ...`: PASS (exit 0; a selected test that fails is re-run ONCE on the base, a clean clone of HEAD, only the failed ones: failures the base also has, by test name, are inherited and the line says `done, with inherited red: ...`; a new one is a FAIL); FAIL: a check that can be judged here failed, fix the diff (exit 1);
UNJUDGED: this place cannot judge (a tool missing, no figures to read): a typed refusal, never a failure to fight.
In the jail UNJUDGED and the tests left to the harness exit 0 and say what the harness judges after the finish; outside, UNJUDGED is exit 3. Self-test: scripts/test_gate_finish.sh."""
import os, re, shutil, subprocess, sys, tempfile

DOC = re.compile(r"(docs/[^/]+\.md|README\.md)$")
NOT_PROSE = {"docs/trust-boundary.md", "docs/trust-ledger.md", "docs/proof-ledger.md"}   # protected or generated: judged by the tests that name them
BUILD = ["lake", "build", "Lung", "LungSpec", "lung-agent", "lung-sim", "lung-check", "skeleton", "lung-footprint"]   # as scripts/tier1.sh step 2
CATS = ("spec", "handler", "UNVERIFIED")
FIG = re.compile(r"(?:(?P<k>handler|spec|UNVERIFIED) mass(?: of)? (?P<a>[\d,]+(?:\.\d+)?k?)\b|(?P<n>[\d,]+(?:\.\d+)?k?) (?:(?P<c>handler|spec|UNVERIFIED) )?(?P<w>definitions|mass|target)\b)")

def run(cmd, timeout, env=None, cwd=None):   # (exit code, output); (None, why) when it could not run or timed out
    try: p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env, cwd=cwd); return p.returncode, p.stdout + p.stderr
    except (OSError, subprocess.TimeoutExpired) as e: return None, f"{cmd[0]}: {e}"

def changed():   # the working tree against HEAD; None when git cannot say
    a, b = run(["git", "diff", "--name-only", "-z", "--no-renames", "HEAD"], 60), run(["git", "ls-files", "-o", "--exclude-standard", "-z"], 60)
    return None if a[0] != 0 or b[0] != 0 else sorted((set(a[1].split("\0")) | set(b[1].split("\0"))) - {""})

def added(f):   # the text the change adds to f (an untracked file: all of it)
    rc, d = run(["git", "diff", "-U0", "HEAD", "--", f], 60)
    if rc == 0 and d.strip(): return "\n".join(l[1:] for l in d.split("\n") if l.startswith("+") and not l.startswith("+++"))
    with open(f, errors="replace") as h: return h.read()

def figures():
    """What the closure gate prints and its baseline records: {category: {"definitions": {n}, "mass": {n}}, "target": {n}}; a str says why they cannot be read."""
    rc, out = run(["lake", "env", "lean", "--run", "scripts/ClosureGate.lean"], 300)
    if rc is None: return out
    sect, cnt, mass = "c", {}, {}
    for l in out.split("\n"):
        if l.startswith("code mass"): sect = "m"
        m = re.fullmatch(r"  (spec|handler|UNVERIFIED): (\d+)", l)
        if m: (cnt if sect == "c" else mass)[m[1]] = int(m[2])
    if sorted(cnt) != sorted(CATS) or sorted(mass) != sorted(CATS): return "the closure gate printed no figures to read (exit %s): %s" % (rc, " ".join(out.split()[:20]))
    try: base = dict(l.split()[:2] for l in open("scripts/closure-baseline.txt") if l[:1] != "#" and len(l.split()) >= 2)
    except OSError as e: return f"cannot read scripts/closure-baseline.txt: {e}"
    fig = {c: {"definitions": {cnt[c]}, "mass": {mass[c]}} for c in CATS}
    fig["handler"]["mass"] |= {int(base["handler_mass"])} if "handler_mass" in base else set()      # the ratchet baseline is also a figure a doc may cite
    fig["UNVERIFIED"]["mass"] |= {int(base["mass"])} if "mass" in base else set()
    fig["target"] = {int(base["handler_mass_target"])} if "handler_mass_target" in base else set()
    return fig

RED = re.compile(r"^(?:FAIL|FLAKY) (scripts/test_[A-Za-z0-9_-]+\.sh)", re.M)   # the runner's per-test line (the lander's LAND_FAIL_PATTERN): tests are compared by NAME, never by timing

def test_env(tmp, mode):
    env = dict(os.environ); env.update(HOME=os.path.join(tmp, "home"), TMPDIR=tmp)   # a private HOME, as Tier 1 has: a test that starts an agent writes ~/.lung, and in the jail HOME is the shared scratch directory (the leak check fails it)
    os.makedirs(env["HOME"])
    if mode == "outside":   # ... with the real mise inside it: a test that runs a steward needs the toolchain (the jail has none of these)
        real = os.path.expanduser("~"); env.setdefault("GIT_CONFIG_GLOBAL", os.path.join(real, ".gitconfig"))
        for d in (".local/share/mise", ".local/state/mise", ".cache/mise"):
            os.makedirs(os.path.dirname(os.path.join(env["HOME"], d)), exist_ok=True); os.symlink(os.path.join(real, d), os.path.join(env["HOME"], d))
    return env

def base_red(names, mode, rebuild):
    """INHERITED RED: which of the failed tests `names` also fail on the BASE (the commit this worktree started from), run once, only they. A clean clone of HEAD (a worktree would write to the shared repository),
    the built tree copied in, rebuilt when the diff touches Lean (else the base would run the change's binaries and hide a real break). None: the base could not be judged (no clone, no build, no run): nothing is inherited."""
    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, "base"); head = run(["git", "rev-parse", "HEAD"], 60)[1].strip()
        if run(["git", "clone", "-q", "--local", "--no-checkout", os.getcwd(), base], 600)[0] != 0 or run(["git", "-C", base, "checkout", "-q", "--detach", head], 600)[0] != 0: return None
        here = [n for n in names if os.path.isfile(os.path.join(base, n))]   # a test the change ADDS is not on the base: a failure of it is new
        if os.path.isdir(".lake") and run(["cp", "-a", "--reflink=auto", ".lake", os.path.join(base, ".lake")], 600)[0] != 0: return None
        if rebuild and run(BUILD, 1500, cwd=base)[0] != 0: return None
        if not here: return set()
        os.makedirs(os.path.join(tmp, "t")); rc, o = run([".land/tool/bin/run-tests-parallel", *here], 1500, test_env(os.path.join(tmp, "t"), mode), base)
        return None if rc is None or (rc != 0 and not RED.search(o)) else set(RED.findall(o))

def value(s):   # "125.3k" -> (125300, 50): the number and what its rounding allows; "1,586" -> (1586, 0)
    s = s.replace(",", ""); k = s.endswith("k"); s = s.rstrip("k")
    return (round(float(s) * 1000), 0.5 * 10 ** -(len(s.split(".")[1]) if "." in s else 0) * 1000) if k else (int(float(s)), 0)

def stale(text, fig):   # the closure figures this text states that the gate does not print (a figure under 100 is not one)
    bad, cat = [], "spec"
    for m in FIG.finditer(text):
        cat = m["k"] or m["c"] or cat; what = "mass" if m["k"] else m["w"]
        ok = fig["target"] if what == "target" else fig[cat][what]; v, tol = value(m["a"] or m["n"])
        if v >= 100 and not any(abs(v - x) <= tol for x in ok): bad.append(f"'{m[0]}' ({cat} {what}); the gate has {sorted(ok)}")
    return bad

def main(a):
    mode = "outside" if "--outside" in a else "jail"; say = lambda s: print("finish-check: " + s, flush=True)
    end = 0 if mode == "jail" else 3   # the exit of UNJUDGED
    files = changed()
    if files is None: say("UNJUDGED: git cannot say what changed here"); return end
    if not files: say("PASS: nothing changed, nothing to check"); return 0
    docs = [f for f in files if DOC.match(f) and f not in NOT_PROSE and os.path.isfile(f)]
    code = [f for f in files if f.startswith(("impl/", "spec/", "substrate/")) or f in ("lakefile.lean", "lean-toolchain", "lake-manifest.json")]
    fail, unjudged, deferred, inherited = [], [], [], []
    if docs:
        fig = figures()
        if isinstance(fig, str): unjudged.append(fig)
        else:
            for f in docs: fail += [f"{f} states {b}" for b in stale(added(f), fig)]
            say(f"closure figures of {len(docs)} changed doc(s) against the gate: {'stale' if fail else 'ok'}")
    rc, tl = run(["scripts/list-tests.sh"], 60)
    rc, sel = run(["python3", "scripts/select-tests.py", "--files", *files, "--tests", *tl.split()], 120) if rc == 0 else (rc, tl)
    if rc != 0: unjudged.append("the test selector could not run: " + sel.strip()[:300])
    else:
        # THE TESTS RUN ONCE per stop, where they can be judged for real: after the finish, outside (real HOME, writable scripts/ and .git; the verdict that counts). The jail judges what the agent can fix at once and
        # what is a property of the tree (closure figures, the build): a test there only repeated the outside run (the readme run: 26 tests, about 90 s, twice).
        # LUNG_FINISH_JAIL_TESTS=1 restores the old split (the jail runs the tests it can judge, the list scripts/gate-finish-outside.txt waits); the outside run repeats them all either way.
        if mode != "jail": outside = set()
        elif os.environ.get("LUNG_FINISH_JAIL_TESTS"): outside = {l.split("#")[0].strip() for l in open("scripts/gate-finish-outside.txt")}
        else: outside = None
        deferred = [t for t in sel.split() if outside is None or t in outside]; tests = [t for t in sel.split() if t not in deferred]
        if code:
            rc, o = run(BUILD, 1500)
            if rc != 0: (fail if rc else unjudged).append("the build failed (zero warnings): " + o.strip()[-1500:])
        if tests and not fail:
            with tempfile.TemporaryDirectory() as tmp: rc, o = run([".land/tool/bin/run-tests-parallel", *tests], 1500, test_env(tmp, mode))
            if rc:   # a failed test: a failure the base also has is inherited (the lander's rule); a NEW one fails the check
                mine = set(RED.findall(o)); theirs = base_red(sorted(mine), mode, bool(code)) if mine else None
                if theirs is not None and mine <= theirs: inherited = sorted(mine)
                else: fail.append(f"selected tests failed ({len(tests)} run{'; new: ' + ' '.join(sorted(mine - theirs)) if theirs is not None and mine - theirs else ''}): " + o.strip()[-1500:])
            elif rc is None: unjudged.append(f"selected tests failed ({len(tests)} run): " + o.strip()[-1500:])
        say(f"{len(tests)} selected test(s) run" + (f"; {len(deferred)} left to the harness, which runs them once after the finish: {' '.join(deferred)}" if deferred else ""))
    if fail: say("FAIL: " + "; ".join(fail)); return 1
    if unjudged: say("UNJUDGED: " + "; ".join(unjudged) + ("; the harness judges after the finish, nothing to fix here" if mode == "jail" else "")); return end
    say("PASS" + (f" in the jail; the harness runs {len(deferred)} deferred test(s) after the finish" if deferred else "") + (f"; done, with inherited red (the base fails them too): {' '.join(inherited)}" if inherited else "")); return 0

if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
