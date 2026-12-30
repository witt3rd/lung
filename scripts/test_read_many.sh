#!/usr/bin/env bash
# Offline test of the guest's orientation helpers (decision 0034, item 1): `read_many` reads many files in ONE call, in the order given, a range of
# lines per item, and a path it cannot read is one error line for THAT item while the rest still return; `read` (and `recall`) return the WHOLE text
# with no page limit and no "how to continue" note. No network, no model call: stock CPython on impl/Lung/guest.py, in its own store.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/store" "$T/ws"
printf 'alpha\nsecond\nthird\n' > "$T/ws/a.txt"
printf 'beta\n' > "$T/ws/b.txt"
python3 - "$T" <<'PY' || { echo "tier1: test_read_many: a guest check failed" >&2; exit 1; }
import json, os, subprocess, sys
from pathlib import Path
T = Path(sys.argv[1])
store, ws = T / "store", T / "ws"
long = ws / "long.txt"
long.write_text("".join("L%d\n" % n for n in range(1, 2501)))
(store / "handles").mkdir()
(store / "handles" / "9").write_text("".join("H%d\n" % n for n in range(1, 2501)))
guest = subprocess.Popen([sys.executable, str(Path("impl/Lung/guest.py").resolve())], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         text=True, env={**os.environ, "LUNG_PY_STORE": str(store), "LUNG_AGENTS_SEEN": ""}, cwd=str(ws))
n = 0
def raw(code):
    global n
    n += 1
    guest.stdin.write(json.dumps({"id": str(n), "op": "strike", "code": code}) + "\n"); guest.stdin.flush()
    return json.loads(guest.stdout.readline())
def strike(code):
    r = raw(code)
    assert r["ok"], (code, r)
    return r["value"]
checks = 0
def check(what, got, want):
    global checks
    assert got == want, "%s: got %r, want %r" % (what, got, want)
    checks += 1
a, b = str(ws / "a.txt"), str(ws / "b.txt")
# read_many: several files, in the order given, each introduced by its path, with read's numbered lines
many = strike("read_many([%r, %r])" % (a, b))
check("both paths name their file", [line for line in many.split("\n") if line.startswith("== ")], ["== " + a, "== " + b])
check("the order is the order given", many.index(a) < many.index("alpha") < many.index("second") < many.index(b) < many.index("beta"), True)
check("read's numbered lines", many.split("\n")[1:4], ["     1\talpha", "     2\tsecond", "     3\tthird"])
# a range of 1-based lines, both ends included
rng = strike("read_many([(%r, 2, 3)])" % a)
check("a range keeps its lines only", ("second" in rng, "third" in rng, "alpha" in rng), (True, True, False))
check("a range says which lines", rng.split("\n")[0], "== %s lines 2..3" % a)
# one unreadable path: an error line for that item, the rest still return
mixed = strike("read_many([%r, '/nonexistent/nope.txt', (%r, 1, 1)])" % (a, b))
check("the good files still return", ("alpha" in mixed, "beta" in mixed), (True, True))
check("the bad one is an error line of its own", ("cannot read it" in mixed, "FileNotFoundError" in mixed), (True, True))
check("in place", mixed.index("alpha") < mixed.index("cannot read it") < mixed.index("beta"), True)
check("an empty list is not an error", strike("read_many([])"), "[read_many: no items]")
# read: the WHOLE file, past any page, with no continuation note; offset and an explicit limit for a caller who asks for a range
whole = strike("read(%r)" % str(long))
check("every line of a 2500-line file", [whole.count("\n"), "  2500\tL2500" in whole, "     1\tL1" in whole], [2499, True, True])
check("no how-to-continue note when nothing was cut", "continue with" in whole or "showing lines" in whole, False)
tailed = strike("read(%r, 2500)" % str(long)).split("\n")
check("offset reads on to the end", [len(tailed), tailed[-1].endswith("L2500")], [1, True])
check("an explicit limit is honoured", len(strike("read(%r, 3, 2)" % str(long)).split("\n")), 2)
# recall: the same, whole
back = strike("recall(9)")
check("a stored text comes back whole", [back.count("\n"), "  2500\tH2500" in back], [2499, True])
# the text the model reads names the helpers it has: read_many is announced, and no helper of it is announced with a page limit the code does not
# have (spec/LungSpec/NativeTools.lean's tool declaration and spec/LungSpec/Preamble.lean's system text)
for src, in [("spec/LungSpec/NativeTools.lean",), ("spec/LungSpec/Preamble.lean",)]:
    text = Path(src).read_text()
    check("%s announces read_many" % src, "read_many(items)" in text, True)
    check("%s announces no page limit" % src, ("limit=2000" in text, "limit=None" in text), (False, True))
    check("%s says to read in one call" % src, "one call" in text.lower(), True)
# A bad ripgrep pattern is an error, not a miss. Keep the other parallel results.
results = strike("[(r['ok'], r['out']) for r in par([('rg', 'alpha', 'a.txt', {'literal': True}), ('rg', 'absent', 'a.txt'), ('rg', '[', 'a.txt'), ('grep', '[', 'a.txt')])]")
check('ripgrep hit, miss and errors', results, [[True,'1:alpha\n'],[True,'(no matches)'],[False,''],[False,'']])
# nested AGENTS.md: read_many on full paths and valid line ranges shows nested guidance once, shares once-only state with read,
# and isolates failures so a missing file does not consume the notice for a later valid file in the same subtree
sub1 = ws / "sub1"
sub2 = ws / "sub2"
sub3 = ws / "sub3"
sub4 = ws / "sub4"
for d, text in [(sub1, "S1"), (sub2, "S2"), (sub3, "S3"), (sub4, "S4")]:
    d.mkdir()
    (d / "AGENTS.md").write_text(f"Rule {text}\n")
(sub1 / "full.txt").write_text("f1\nf2\n")
(sub2 / "rng.txt").write_text("r1\nr2\nr3\n")
(sub3 / "valid.txt").write_text("v1\n")
(sub4 / "first.txt").write_text("x1\n")
(sub4 / "second.txt").write_text("x2\n")
# 1) missing file then valid file in sub3: failure must not consume the once-only notice
sub3_res = strike("read_many([%r, %r])" % (str(sub3 / "missing.txt"), str(sub3 / "valid.txt")))
check("missing file does not consume nested AGENTS.md", (sub3_res.count("Rule S3"), "cannot read it" in sub3_res, "v1" in sub3_res), (1, True, True))
# 2) full path then second access via read: notice shown once on read_many, not repeated on read
sub1_many = strike("read_many([%r])" % str(sub1 / "full.txt"))
sub1_read = strike("read(%r)" % str(sub1 / "full.txt"))
check("read_many full path shows nested AGENTS.md once and shares state with read", (sub1_many.count("Rule S1"), sub1_read.count("Rule S1")), (1, 0))
# 3) valid line range: notice shown once, range boundaries preserved
sub2_rng = strike("read_many([(%r, 2, 3)])" % str(sub2 / "rng.txt"))
sub2_again = strike("read_many([(%r, 1, 1)])" % str(sub2 / "rng.txt"))
check("read_many line range shows nested AGENTS.md once and keeps range", (sub2_rng.count("Rule S2"), "r2" in sub2_rng, "r1" in sub2_rng, sub2_again.count("Rule S2")), (1, True, False, 0))
# 4) read first, then read_many in same subtree: read_many does not repeat notice
sub4_read = strike("read(%r)" % str(sub4 / "first.txt"))
sub4_many = strike("read_many([%r])" % str(sub4 / "second.txt"))
check("read consumes nested AGENTS.md before read_many", (sub4_read.count("Rule S4"), sub4_many.count("Rule S4")), (1, 0))
# A failed standalone operation leaves both notices for the next successful access.
for op in ('read', 'edit'):
    outer = ws / op
    inner = outer / 'inner'
    inner.mkdir(parents=True)
    (outer / 'AGENTS.md').write_text('Outer rule')
    target = inner / 'AGENTS.md'
    target.write_text('Inner rule')
    if op == 'read':
        bad = raw(f"read({str(inner / 'missing')!r})")
        check('missing read still raises', (bad['ok'], 'FileNotFoundError' in bad['error']), (False, True))
        first = strike(f"read({str(target)!r})")
        body = '     1\tInner rule'
    else:
        bad = raw(f"edit({str(target)!r}, 'missing', 'x')")
        check('bad edit still raises', (bad['ok'], 'ValueError' in bad['error']), (False, True))
        check('failed edit leaves file alone', target.read_text(), 'Inner rule')
        first = strike(f"edit({str(target)!r}, 'Inner rule', 'New rule')")
        check('edit committed', target.read_text(), 'New rule')
        body = '@@'
    check(op + ' shows original notices once before output',
          (first.count('[AGENTS.md for '), first.index('Outer rule') < first.index('Inner rule') < first.index(body)), (2, True))
    check(op + ' shares once-only state', '[AGENTS.md for ' in strike(f"read_many([{str(target)!r}])"), False)
# par carries read_many (one call, several files, concurrently)
guest.stdin.write(json.dumps({"id": "par", "op": "strike", "code": "sum(1 for r in par([('read_many', [%r, %r]), ('read', %r)]) if r['ok'])" % (a, b, str(long))}) + "\n"); guest.stdin.flush()
check("par runs read_many", json.loads(guest.stdout.readline())["value"], 2)
guest.stdin.write(json.dumps({"id": "end", "op": "shutdown"}) + "\n"); guest.stdin.flush(); guest.wait(timeout=30)
(T / 'checks').write_text(str(checks))
PY
checks=$(<"$T/checks")
for ((i=0; i<checks; i++)); do ran_case; done
ran_done test_read_many
echo "read_many: many files in one call in order, ranges, a bad path is its own error line; read and recall return the whole text with no page limit: ok"
