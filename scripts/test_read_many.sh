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
def strike(code):
    global n
    n += 1
    guest.stdin.write(json.dumps({"id": str(n), "op": "strike", "code": code}) + "\n"); guest.stdin.flush()
    r = json.loads(guest.stdout.readline())
    assert r["ok"], (code, r)
    return r["value"]
def check(what, got, want):
    assert got == want, "%s: got %r, want %r" % (what, got, want)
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
# par carries read_many (one call, several files, concurrently)
guest.stdin.write(json.dumps({"id": "par", "op": "strike", "code": "sum(1 for r in par([('read_many', [%r, %r]), ('read', %r)]) if r['ok'])" % (a, b, str(long))}) + "\n"); guest.stdin.flush()
check("par runs read_many", json.loads(guest.stdout.readline())["value"], 2)
guest.stdin.write(json.dumps({"id": "end", "op": "shutdown"}) + "\n"); guest.stdin.flush(); guest.wait(timeout=30)
PY
for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21; do ran_case; done   # the 21 checks the Python above makes, all reached (a failed one exits the script before this line)
ran_done test_read_many
echo "read_many: many files in one call in order, ranges, a bad path is its own error line; read and recall return the whole text with no page limit: ok"
