#!/usr/bin/env python3
"""The differential test of decision 0016 slice W2: the old tick's pre-check (scripts/chief-run, bash and Python) against `lung-agent wake` (LungSpec.Wake) over a generated corpus
of ledgers, chief records, resolutions and gates. For every case both are run in the same scratch world and their outcome (word and detail) must be equal.
The corpus is seeded: the same seed gives the same cases on every box. Cases include the two drifts the old Python had (d6d4d37: the cap was missing; d2e4ee2: the cap counted the
record, not the items in flight), and `--mutants` proves the test can fail: the same corpus run against the old script with each drift put back must show a difference.
  wake_diff.py BIN CHIEF_RUN [--cases N] [--seed S] [--mutants]"""
import hashlib, json, os, random, re, shutil, signal, stat, subprocess, sys, tempfile

STAGES = ["spawned", "assigned", "active", "held", "stalled", "done", "failed", "retired"]
GENESIS = hashlib.sha256(b"lung-journal-v1").hexdigest()

def write_journal(path, items):
    """A chained queue journal as the chief writes it: one `rec`/`item` record per line, each sealed with the hash of the one before."""
    prev, lines = GENESIS, []
    for it in items:
        body = json.dumps({"j": json.dumps(it, separators=(",", ":"), sort_keys=True), "k": "rec", "kind": "item"}, separators=(",", ":"), sort_keys=True)
        c = hashlib.sha256((prev + "\n" + body).encode()).hexdigest()
        lines.append(json.dumps({"c": c, "j": json.loads(body)["j"], "k": "rec", "kind": "item"}, separators=(",", ":"), sort_keys=True))
        prev = c
    open(path, "w").write("".join(l + "\n" for l in lines))

def item(issue, stage, hold_key=0):
    return {"issue": issue, "title": f"t{issue}", "intent": "i", "done_when": "d", "stage": stage, "steward": 0, "hold_key": hold_key, "hold_text": "",
            "report": "", "verdict": "", "restarts": 0, "ref": "", "pr": ""}

BODIES = ["## Intent\nDo it.\nDone when: it is done", "## Intent\n\nDo it.\n\nDone when: it is done", "## Intent\nDo it.", "Done when: x", "no headings", "",
          "## Intent\nDone when: only the criterion", "intro\n## Intent\n  Indented intent  \n  Done when:   spaced  \n", "## Intent\r\nCRLF intent\r\nDone when: crlf done\r\n",
          "## Intent\nDo it.\nDone when:", "## Intent\nDo it.\nDone when:    ", "## Intent \nTrailing heading space\nDone when: ok", "## Intentions\nNot the heading\nDone when: ok",
          "Done when: first\n## Intent\nDo it.", "## Intent\n\n\n\nFar intent\nDone when: far", "## Intent\nDo it.\nDone when: a\nDone when: b"]

def make_case(rnd, n):
    kind = rnd.choice(["file", "file", "gh"])
    issues = rnd.sample(range(1, 12), rnd.randint(0, 6))
    asks = []
    for i in issues:
        if kind == "file":
            a = {"issue": i, "title": f"T{i}", "intent": rnd.choice(["Do it.", "Do it.", ""]), "done_when": rnd.choice(["done", "done", ""])}
            if rnd.random() < 0.8: a["open"] = rnd.random() < 0.75
            asks.append(a)
        else:
            asks.append({"number": i, "state": rnd.choice(["open", "open", "open", "closed"]), "title": f"T{i}", "body": rnd.choice(BODIES)})
    rec_issues = rnd.sample(range(1, 12), rnd.randint(0, 6))
    record, key = [], 1
    for i in rec_issues:
        st = rnd.choice(STAGES)
        hk = 0
        if st in ("held", "done") and rnd.random() < 0.7: hk, key = key, key + 1
        record.append(item(i, st, hk))
    if record and rnd.random() < 0.3:                                  # the last record of an ask wins
        j = rnd.choice(record)["issue"]; record.append(item(j, rnd.choice(STAGES)))
    res = [it["hold_key"] for it in record if it["hold_key"] and rnd.random() < 0.5]
    return {"n": n, "kind": kind, "asks": asks, "record": record, "resolutions": res, "max": rnd.choice([None, 1, 2, 2, 3, 5, 8, "junk"]),
            "pages": kind == "gh" and rnd.random() < 0.35, "notitle": kind == "file" and rnd.random() < 0.1, "off": rnd.random() < 0.04, "off_file": rnd.random() < 0.03}

# the two drifts of 2026-11-05, as cases: asks over the cap and a record full of settled items
SEEDED = [
    {"n": "d6d4d37", "kind": "file", "asks": [{"issue": 91, "title": "a", "intent": "i", "done_when": "d"}, {"issue": 92, "title": "b", "intent": "i", "done_when": "d"}],
     "record": [item(89, "held", 1), item(90, "held", 2)], "resolutions": [], "max": 2, "pages": False, "notitle": False, "off": False, "off_file": False},
    {"n": "d2e4ee2", "kind": "file", "asks": [{"issue": 7, "title": "a", "intent": "i", "done_when": "d"}],
     "record": [item(5, "done"), item(6, "retired"), item(8, "held", 1), item(9, "failed")], "resolutions": [], "max": 2, "pages": False, "notitle": False, "off": False, "off_file": False},
    {"n": "d2e4ee2-full", "kind": "file", "asks": [{"issue": 7, "title": "a", "intent": "i", "done_when": "d"}],
     "record": [item(5, "active"), item(6, "stalled"), item(8, "held", 1)], "resolutions": [], "max": 2, "pages": False, "notitle": False, "off": False, "off_file": False},
]

GOOD = "## Intent\nDo it.\nDone when: it is done"
def gh_case(n, asks, pages=False):
    return {"n": n, "kind": "gh", "asks": asks, "record": [], "resolutions": [], "max": 8, "pages": pages, "notitle": False, "off": False, "off_file": False}
# Where the old Python is WRONG and the new answer is the spec's (the old script goes at slice T4). Each is a pinned, expected difference, not a tolerance: if either side changes, this fails.
#  - the old pre-check strips Unicode whitespace (Python str.strip); the spec's `Asks.parseBody` trims ASCII, as the chief that takes the ask does;
#  - a gh ledger of more than one page is NOT one of them any more: `Asks.ghPaged` (slice A1) reads every page, and the corpus has paginated cases that must agree.
KNOWN = [
    ("known-nbsp-intent", gh_case("k1", [{"number": 1, "state": "open", "title": "t", "body": "## Intent\n\u00a0\nDone when: x"}]),
     "idle: 0 new asks, 0 in flight, 0 resolved holds (idle)", "wake: 1 new asks, 0 in flight, 0 resolved holds"),
    ("known-ideographic-heading", gh_case("k2", [{"number": 1, "state": "open", "title": "t", "body": "\u3000## Intent\nIdeographic\nDone when: ok"}]),
     "wake: 1 new asks, 0 in flight, 0 resolved holds", "idle: 0 new asks, 0 in flight, 0 resolved holds (idle)"),
    ("known-tampered-record", dict(gh_case("k4", []), kind="file", asks=[{"issue": 3, "title": "t", "intent": "i", "done_when": "d"}], record=[item(1, "done")], tamper=True),
     "wake: 1 new asks, 0 in flight, 0 resolved holds", "failed"),
]

def setup(root, c):
    d = os.path.join(root, f"c{c['n']}"); shutil.rmtree(d, ignore_errors=True)
    for sub in ("chief", "home", "bin"): os.makedirs(os.path.join(d, sub))
    chief = os.path.join(d, "chief")
    if c["kind"] == "file":
        os.makedirs(os.path.join(d, "ledger", "asks"))
        for a in c["asks"]:
            a = {k: v for k, v in a.items() if not (c["notitle"] and k == "title")}
            open(os.path.join(d, "ledger", "asks", f"{a['issue']}.json"), "w").write(json.dumps(a))
        ledger = "file:" + os.path.join(d, "ledger")
    else:
        pages = os.path.join(d, "pages.json")
        h = len(c["asks"]) // 2 if c["pages"] else len(c["asks"])          # --paginate prints one JSON array per page
        open(pages, "w").write(json.dumps(c["asks"][:h]) + ("\n" + json.dumps(c["asks"][h:]) if c["pages"] else ""))
        open(os.path.join(d, "bin", "gh"), "w").write('#!/usr/bin/env bash\ncat "$PAGES"\n'); os.chmod(os.path.join(d, "bin", "gh"), 0o755)
        ledger = "gh:o/r#1"
    if c["record"]: write_journal(os.path.join(chief, "queue.journal"), c["record"])
    if c.get("tamper"):                                                    # one byte of a sealed record changed: the new reader verifies the chain, the old one never did
        t = open(os.path.join(chief, "queue.journal")).read(); open(os.path.join(chief, "queue.journal"), "w").write(t.replace('"restarts\\":0', '"restarts\\":1', 1))
    if c["resolutions"]:
        os.makedirs(os.path.join(chief, "resolutions"))
        for k in c["resolutions"]: open(os.path.join(chief, "resolutions", f"{k}.txt"), "w").write("yes")
    if c["off_file"]: open(os.path.join(d, "home", "queue.off"), "w").write("")
    env = {"PATH": os.path.join(d, "bin") + ":" + os.environ["PATH"], "HOME": os.path.join(d, "home"), "LUNG_HOME": os.path.join(d, "home"), "LUNG_LEDGER": ledger,
           "LUNG_CHIEF_DIR": chief, "LUNG_JOURNAL": os.path.join(chief, "run.journal"), "PAGES": os.path.join(d, "pages.json")}
    if c["max"] is not None: env["LUNG_MAX_ITEMS"] = str(c["max"])
    if c["off"]: env["LUNG_QUEUE"] = "off"
    return d, env

def norm_old(rc, out, err):
    first = out.strip().splitlines()[0] if out.strip() else ""
    if rc == 1 and "pre-check failed" in err: return "failed"
    if first.startswith("chief-run: queue off"): return "off"
    if "already running" in first: return "busy"
    if first.startswith("chief-run: idle: "): return "idle: " + first[len("chief-run: idle: "):]
    if first.startswith("chief-run: working: "): return "wake: " + first[len("chief-run: working: "):]
    if rc == 3 and first.startswith("chief-run: "): return "refused: " + first[len("chief-run: "):]
    return f"?? rc={rc} out={out!r} err={err!r}"

def norm_new(rc, out, err):
    first = out.strip().splitlines()[0] if out.strip() else ""
    if first.startswith("failed:"): return "failed"
    return first if first else f"?? rc={rc} err={err!r}"

def run_case(root, c, bin_, chief_run, stub):
    d, env = setup(root, c)
    e = dict(env, LUNG_AGENT=stub, LUNG_REPO=d)
    o = subprocess.run(["bash", chief_run], env=e, capture_output=True, text=True, timeout=120)
    old = norm_old(o.returncode, o.stdout, o.stderr)
    # chief-run exports LUNG_MAX_ITEMS=${LUNG_MAX_ITEMS:-2} before it starts anything; its shadow call of `wake` (slice W3) passes the same, so an unset cap is 2 here
    ne = env if "LUNG_MAX_ITEMS" in env else dict(env, LUNG_MAX_ITEMS="2")
    n = subprocess.run([bin_, "wake"], env=ne, capture_output=True, text=True, timeout=120)
    new = norm_new(n.returncode, n.stdout, n.stderr)
    return old, new, (o.returncode, n.returncode)


def gate_scenarios(now):
    """(name, what the journal and its index look like, the gate it must be): the old tick's liveness gate and lock and off switch against the spec's `evaluate`. `beat`: (time, progressAt, open, ended)."""
    fresh, old_t = now - 1000, 1700000000000
    return [
        ("unindexed, journal with no beat", dict(journal=True), None),
        ("unindexed, fresh beat and live lock", dict(journal=True, beat=(fresh, fresh, 1, 0), lock=True), None),
        ("indexed, stale beat, no lock: dead", dict(journal=True, indexed=True, beat=(old_t, old_t, 1, 0)), None),
        ("indexed, fresh beat, live lock, no work: alive", dict(journal=True, indexed=True, beat=(fresh, fresh, 0, 0), lock=True), None),
        ("indexed, fresh beat, live lock, open work, no progress: stalled", dict(journal=True, indexed=True, beat=(fresh, now - 3600000, 1, 0), lock=True), None),
        ("indexed, dead but retired by the owner", dict(journal=True, indexed=True, beat=(old_t, old_t, 1, 0), retired=True), None),
        ("indexed, ended cleanly, lock released", dict(journal=True, indexed=True, beat=(old_t, old_t, 0, 1)), None),
        ("indexed, unreadable beat", dict(journal=True, indexed=True, garbage=True), None),
        ("indexed, live lock but stale beat", dict(journal=True, indexed=True, beat=(old_t, old_t, 1, 0), lock=True), None),
        ("a runner holds runner.lock", dict(runner=True), "busy"),
        ("off wins over a dead agent", dict(journal=True, indexed=True, beat=(old_t, old_t, 1, 0), off=True), "off"),
        ("the lock is held and the agent is dead: busy first", dict(journal=True, indexed=True, beat=(old_t, old_t, 1, 0), runner=True), "busy"),
    ]

def run_gate(root, n, g, bin_, chief_run, stub):
    c = {"n": f"g{n}", "kind": "file", "asks": [], "record": [], "resolutions": [], "max": 2, "pages": False, "notitle": False, "off": g.get("off", False), "off_file": False}
    d, env = setup(root, c)
    chief, home = env["LUNG_CHIEF_DIR"], env["LUNG_HOME"]; journal = env["LUNG_JOURNAL"]
    held = []
    try:
        if g.get("journal"): open(journal, "w").write("")
        if g.get("garbage"): open(journal + ".beat", "w").write("not a beat\n")
        if g.get("beat"):
            t, pr, op, en = g["beat"]; open(journal + ".beat", "w").write(f"1 {t} 5 {pr} {op} {en} abc\n")
        if g.get("indexed"):
            os.makedirs(os.path.join(home, "instances"))
            open(os.path.join(home, "instances", "chief-1.json"), "w").write(json.dumps({"id": "chief-1", "role": "chief", "journal": os.path.realpath(journal), "inbox": journal + ".inbox", "started": 1}))
            if g.get("retired"): open(os.path.join(home, "instances", "chief-1.retired"), "w").write("")
        if g.get("lock"): held.append(subprocess.Popen(["flock", "-n", journal + ".lock", "sleep", "60"], start_new_session=True))
        if g.get("runner"): held.append(subprocess.Popen(["flock", "-n", os.path.join(chief, "runner.lock"), "sleep", "60"], start_new_session=True))
        if held:
            import time; time.sleep(0.5)
        e = dict(env, LUNG_AGENT=stub, LUNG_REPO=d)
        o = subprocess.run(["bash", chief_run], env=e, capture_output=True, text=True, timeout=120)
        n_ = subprocess.run([bin_, "wake"], env=env, capture_output=True, text=True, timeout=120)
        return norm_old(o.returncode, o.stdout, o.stderr), norm_new(n_.returncode, n_.stdout, n_.stderr), (o.returncode, n_.returncode)
    finally:
        # the holder is `flock` over `sleep 60`: its own session, killed whole, so the grandchild cannot outlive it and hold the test's pipes for 60 s (docs/test-wake-diff-slow.md fact 8)
        for h in held:
            try: os.killpg(h.pid, signal.SIGTERM)
            except ProcessLookupError: pass
            h.wait()

def corpus(cases, seed):
    rnd = random.Random(seed)
    return SEEDED + [make_case(rnd, i) for i in range(cases)]

def main():
    a = sys.argv[1:]; bin_, chief_run = a[0], a[1]
    cases = int(a[a.index("--cases") + 1]) if "--cases" in a else 100
    seed = int(a[a.index("--seed") + 1]) if "--seed" in a else 20261105
    root = tempfile.mkdtemp(prefix="wake-diff-")
    stub = os.path.join(root, "agent")
    open(stub, "w").write(f'#!/usr/bin/env bash\nif [ "${{1:-}}" = ls ]; then exec "{bin_}" ls; fi\nexit 0\n'); os.chmod(stub, 0o755)
    def sweep(script):
        bad = []
        for c in corpus(cases, seed):
            old, new, rcs = run_case(root, c, bin_, script, stub)
            if old != new or (rcs[0] != rcs[1] and not (old.startswith("wake") and rcs[1] == 0)): bad.append((f"{c['n']} [{c['kind']}{' pages' if c['pages'] else ''}{' notitle' if c['notitle'] else ''}]", old, new, rcs))
        return bad
    bad = sweep(chief_run)
    for name, c, want_old, want_new in KNOWN:
        old, new, _ = run_case(root, c, bin_, chief_run, stub)
        if (old, new) != (want_old, want_new): bad.append((name, old, new, "expected the pinned difference: old=%r new=%r" % (want_old, want_new)))
        else: print(f"wake-diff: known divergence {name}: old={old!r}, new={new!r} (as pinned)")
    for n, old, new, rcs in bad: print(f"DIFF case {n}: old={old!r} new={new!r} exit={rcs}")
    import time
    for i, (name, g, want) in enumerate(gate_scenarios(int(time.time() * 1000))):
        old, new, rcs = run_gate(root, i, g, bin_, chief_run, stub)
        if old != new or rcs[0] != rcs[1] or (want and old != want): bad.append((f"gate '{name}'", old, new, rcs)); print(f"DIFF gate '{name}': old={old!r} new={new!r} exit={rcs}")
        else: print(f"wake-diff: gate '{name}': {new.split(' since')[0][:70]}")
    total = len(SEEDED) + cases
    print(f"wake-diff: {total - len(bad)} of {total} cases agree")
    ok = not bad
    if "--mutants" in a:
        src = open(chief_run).read()
        cap = "new = fresh[:max(0, max_items - len(flight))]"
        muts = {"no cap (before d6d4d37)": cap and src.replace(cap, "new = fresh"), "cap counts the record (before d2e4ee2)": src.replace(cap, "new = fresh[:max(0, max_items - len(items))]")}
        for name, m in muts.items():
            if m == src: print(f"wake-diff: mutant '{name}' does not apply (the old script changed: update this test)"); ok = False; continue
            p = os.path.join(root, "mutant-chief-run"); open(p, "w").write(m)
            b = sweep(p)
            print(f"wake-diff: mutant '{name}': {len(b)} cases differ" + ("" if b else "  <-- the test cannot fail"))
            ok = ok and bool(b)
    shutil.rmtree(root, ignore_errors=True)
    sys.exit(0 if ok else 1)

main()
