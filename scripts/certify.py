#!/usr/bin/env python3
"""The base certificate and the delta evaluator (~/donald-azkg/agentic-delta-proofs.md, section 3).
  certify.py run [--id ID]                  run Tier 1 (TIER1_CMD, default `mise exec -- scripts/tier1.sh`) on a clean HEAD; on success emit
  certify.py emit --log F --seconds N --id ID   certify HEAD from a Tier 1 log (scripts/land, after the Tier 1 it ran itself); prints the certificate's sha256
  certify.py check --head SHA --main REF    exit 0: valid and the delta main moved since the base cannot touch the submission (no Tier 1 needed);
                                            10: valid, the delta may interact: run the full Tier 1; 11: no certificate; 1: REFUSED (tampered, foreign base)
The certificate (.git/certificates/<head_sha>.json, sorted keys, no clock: the same run gives the same bytes) names submission_id, base_sha (merge-base with
origin/main), head_sha, diff_hash (sha256 of `git diff base head`), suite_status + suites (per test script: status, seconds), affected_contracts (files touched)
and the gate numbers. The land commit carries `Base-Certificate: <sha256 of the file>`. check recomputes diff_hash and affected_contracts from git: they are
never trusted. Conservative: a delta is disjoint only when every file on both sides is a Lean module under impl/ or spec/, on no import path (either direction,
over both trees' imports) between the two sides, and not in scripts/generated-paths.txt; anything else (scripts/, lakefile, substrate, docs) is an overlap."""
import argparse, hashlib, json, os, re, subprocess, sys, time
REMOTE, BASE = os.environ.get("REMOTE", "origin"), os.environ.get("BASE", "main")

def git(*a, ok=False):
    r = subprocess.run(["git", *a], capture_output=True)
    if r.returncode and not ok: sys.exit(f"certify: git {' '.join(a)}: {r.stderr.decode().strip()}")
    return r.stdout
def lines(*a): return [x for x in git(*a).decode().split("\0") if x]
def diff_of(b, h): return hashlib.sha256(git("diff", "--binary", "--no-ext-diff", "--no-renames", "--full-index", b, h)).hexdigest()
def files_of(b, h): return sorted(lines("diff", "--name-only", "--no-renames", "-z", b, h))
def common(): return git("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip()
def path_of(head): return os.path.join(common(), "certificates", head + ".json")

def emit(log, seconds, sid):
    if git("status", "--porcelain"): sys.exit("certify: refusing: the tree is dirty (a certificate is about a commit, not a working tree)")
    head = git("rev-parse", "HEAD").decode().strip(); base = git("merge-base", head, f"{REMOTE}/{BASE}").decode().strip()
    suites = {m[1]: {"status": "pass", "seconds": int(m[2])} for m in re.finditer(r"^ok   (\S+) \((\d+) s\)$", log, re.M)}
    if not suites: sys.exit("certify: refusing: the Tier 1 log names no test suite that passed")
    cl = re.search(r"^closure gate: spec .*$", log, re.M); tl = re.search(r"^trust ledger: (\d+) entries", log, re.M)
    c = {"submission_id": sid, "base_sha": base, "head_sha": head, "diff_hash": diff_of(base, head), "suite_status": "PASS", "suites": suites,
         "affected_contracts": files_of(base, head), "gates": {"tier1_seconds": seconds, "closure": cl and cl[0], "trust_ledger_entries": tl and int(tl[1])}}
    p = path_of(head); os.makedirs(os.path.dirname(p), exist_ok=True)
    data = (json.dumps(c, indent=2, sort_keys=True) + "\n").encode(); open(p, "wb").write(data)
    print(f"certify: {p}", file=sys.stderr); print(hashlib.sha256(data).hexdigest())

def modules(path):
    m = re.match(r"(?:impl|spec)/(.+)\.lean$", path); return m and m[1].replace("/", ".")
def graph(refs):  # module -> imported modules, over every tree given (a union: an edge on either side counts)
    g = {}
    for ref in refs:
        for l in git("grep", "-I", "--no-color", "-E", "^import ", ref, "--", "impl", "spec", ok=True).decode().splitlines():
            path, text = l[len(ref) + 1:].split(":", 1); m = modules(path)
            if m: g.setdefault(m, set()).update(text.split()[1:])
    return g
def reach(g, s):
    seen, todo = set(), [s]
    while todo:
        n = todo.pop()
        if n not in seen: seen.add(n); todo.extend(g.get(n, ()))
    return seen
def overlaps(sub, delta, head, main):
    gen = {re.sub(r"[ \t]", "", x.split("#")[0]) for x in git("show", f"{main}:scripts/generated-paths.txt", ok=True).decode().splitlines()}
    why = [f"both touch {p}" for p in sorted(set(sub) & set(delta))] + [f"{p} is a generated path" for p in sorted((set(sub) | set(delta)) & gen)]
    why += [f"{p} is a global file (gates, scripts, build, substrate: not on the import graph)" for p in sorted(set(sub) | set(delta)) if not modules(p) and p not in gen]
    g = graph([head, main]); s, d = {modules(p) for p in sub if modules(p)}, {modules(p) for p in delta if modules(p)}
    why += [f"module {a} and {b} are on one import path" for a in sorted(s) for b in sorted(d) if b in reach(g, a) or a in reach(g, b)]
    return why

def check(head, main):
    p = path_of(head)
    if not os.path.exists(p): print("certify: no certificate for this head"); return 11
    try: c = json.load(open(p)); b = c["base_sha"]; keys = c["submission_id"], c["diff_hash"], c["affected_contracts"], c["suites"], c["suite_status"]
    except (ValueError, KeyError) as e: print(f"certify: REFUSED: the certificate is malformed ({e!r})"); return 1
    def anc(x, y): return subprocess.run(["git", "merge-base", "--is-ancestor", x, y], capture_output=True).returncode == 0
    if c.get("head_sha") != head: print("certify: REFUSED: the certificate's head_sha is not this head"); return 1
    if c["suite_status"] != "PASS" or any(s.get("status") != "pass" for s in c["suites"].values()): print("certify: REFUSED: the certificate is not PASS"); return 1
    if not c["suites"]: print("certify: REFUSED: the certificate names no suite"); return 1
    if not re.fullmatch(r"[0-9a-f]{40}", b) or not anc(b, head): print(f"certify: REFUSED: base {b} is not an ancestor of the head: a certificate for another base"); return 1
    if not anc(b, main): print(f"certify: REFUSED: base {b} is not on {main}'s history"); return 1
    sub = files_of(b, head)
    if c["diff_hash"] != diff_of(b, head) or c["affected_contracts"] != sub: print("certify: REFUSED: tampered: the diff or the files touched are not those certified"); return 1
    delta = files_of(b, main)
    if not delta: print("delta empty: certificate valid"); return 0
    why = overlaps(sub, delta, head, main)
    if not why: print(f"delta empty: certificate valid ({len(delta)} files moved on main, no overlap: Lean modules on no import path of the submission's)"); return 0
    print("certify: delta overlap, full Tier 1: " + "; ".join(why[:5])); return 10

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("cmd", choices=["run", "emit", "check"]); ap.add_argument("--id"); ap.add_argument("--log")
    ap.add_argument("--seconds", type=int, default=0); ap.add_argument("--head"); ap.add_argument("--main"); a = ap.parse_args()
    if a.cmd == "check": sys.exit(check(a.head, a.main))
    if a.cmd == "emit": emit(open(a.log).read(), a.seconds, a.id); sys.exit(0)
    top = git("rev-parse", "--show-toplevel").decode().strip(); os.chdir(top)
    if git("status", "--porcelain"): sys.exit("certify: refusing: the tree is dirty")
    git("fetch", "-q", REMOTE, BASE); t0 = time.time()
    r = subprocess.run(os.environ.get("TIER1_CMD", "mise exec -- scripts/tier1.sh"), shell=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    sys.stdout.write(r.stdout)
    if r.returncode: sys.exit(f"certify: Tier 1 failed (exit {r.returncode}): no certificate")
    emit(r.stdout, round(time.time() - t0), a.id or git("rev-parse", "--abbrev-ref", "HEAD").decode().strip())
