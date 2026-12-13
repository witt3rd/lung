#!/usr/bin/env python3
"""Delta selection (docs/decisions/0011-delta-selection.md; entry point scripts/select-tests.sh): which Tier 1 test scripts can a diff affect?
T(sub) = the tests with a dependency in the diff: a Lean module in the import closure of an exe the test uses (impl/, spec/; `import` lines parsed, exes from lakefile.lean),
substrate/ (linked into every exe), or a file/directory the test (transitively, through the scripts it runs) names. CONSERVATIVE: any file it cannot place, a deleted or renamed
file, the gate definitions, an unresolved import, no merge base => ALL. Gates are not tests: tier1.sh never skips them. scripts/tests-map.txt (each test's direct dependencies)
is derived from the test scripts (--write-map) and tier 1 fails on drift (--check-map)."""
import os, re, subprocess, sys

MAP = "scripts/tests-map.txt"
SEALED = "scripts/sealed-tests.txt"   # tests that run NO Lean code (checked: scripts/test_sealed_tests.sh, scripts/test_sealed_reach.sh); decision 0014, item 2
GATE = {"scripts/tier1.sh", ".land/tool/bin/run-tests-parallel", ".land/pins.lock", "scripts/select-tests.sh", "scripts/select-tests.py", MAP, SEALED, "lakefile.lean", "lake-manifest.json", "lean-toolchain", "mise.toml"}
LEAF = {"scripts/tier1.sh", "scripts/tier2.sh", "scripts/select-tests.py"}   # gate runners and the selector: their text is not a dependency (a change to one is in GATE); the selector names every path class and exe by construction
DATA = "# select: data"   # a line that ends with this comment holds sample paths (data a test writes into a scratch tree), not dependencies: its paths are not scanned (its exe and Lean names still are)
TOK = re.compile(r"[A-Za-z0-9_.][A-Za-z0-9_./+-]*")

def git(*a, root):
    return subprocess.run(["git", "-C", root, *a], capture_output=True, text=True, check=True).stdout

class Tree:
    def __init__(self, root):
        self.root = root; self.memo = {}
        self.files = {f for f in git("ls-files", "-co", "--exclude-standard", root=root).split("\n") if f and os.path.isfile(os.path.join(root, f))}
        self.dirs = {"/".join(f.split("/")[:i]) for f in self.files for i in range(1, f.count("/") + 1)}
        self.exes = dict(re.findall(r"lean_exe\s+«?([\w-]+)»?\s+where\s+root\s*:=\s*`([\w.]+)", self.read("lakefile.lean")))
        self.mod = {f[len(d) + 1:-5].replace("/", "."): f for f in sorted(self.files) for d in ("impl", "spec") if f.startswith(d + "/") and f.endswith(".lean")}
        self.imports = {m: re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", self.read(f), re.M) for m, f in self.mod.items()}
        # generated aggregates (scripts/gen-aggregates.sh) are gitignored in lung, so ls-files omits them; synthesize their import edges from the tree when absent
        if "LungSpec" not in self.mod and (os.path.isfile(os.path.join(root, "spec/LungSpec.lean")) or any(m.startswith("LungSpec.") for m in self.mod)):
            self.mod["LungSpec"] = "spec/LungSpec.lean"
            self.imports["LungSpec"] = [m for m in sorted(self.mod) if m.startswith("LungSpec.") and "LungSpec" not in self.imports.get(m, [])]
        reg = [m for m, f in sorted(self.mod.items()) if f.startswith("impl/Lung/") and not (f.startswith("impl/Lung/Registry") and f.endswith(".lean")) and f != "impl/Lung/Check.lean" and re.search(r"^def selfTest : IO UInt32 :=", self.read(f), re.M)]
        if "Lung.Registry" not in self.mod and (os.path.isfile(os.path.join(root, "impl/Lung/Registry.lean")) or reg or "Lung.Check" in self.mod):
            self.mod["Lung.Registry"] = "impl/Lung/Registry.lean"
            self.imports["Lung.Registry"] = reg
        runner = ["Lung.CheckRunner"] if "Lung.CheckRunner" in self.mod else []
        for r in sorted(set(self.exes.values())):
            if r.startswith("Lung.Registry") and r not in self.mod:
                self.mod[r] = "impl/" + r.replace(".", "/") + ".lean"
                self.imports[r] = runner + reg
        # external library roots: scripts/pin-roots.txt plus every lean_lib declared by packages required in lakefile.lean (e.g. *Wire, *Proofs, .land/tool/lean)
        pins = {l.split()[1] for l in self.read("scripts/pin-roots.txt").split("\n") if l.strip() and not l.lstrip().startswith("#") and len(l.split()) >= 2}
        for d in re.findall(r'require\s+«?[\w-]+»?\s+from\s+"([^"]+)"', self.read("lakefile.lean")):
            pins |= set(re.findall(r"^\s*lean_lib\s+«?([\w-]+)»?", self.read(os.path.join(d, "lakefile.lean")), re.M))
            for b in self.read(os.path.join(d, "lakefile.toml")).split("[[lean_lib]]")[1:]:
                pins |= set(re.findall(r'^\s*name\s*=\s*"([^"]+)"', b, re.M))
                for rs in re.findall(r'^\s*roots\s*=\s*\[([^\]]*)\]', b, re.M): pins |= set(re.findall(r'"([^"]+)"', rs))
        # the graph is usable only if every exe root exists and every import is ours, the toolchain's or a required/pinned library's
        self.ok = bool(self.exes) and all(r in self.mod for r in self.exes.values()) and \
            all(i in self.mod or i.split(".")[0] in {"Lean", "Init", "Std", "Lake"} | pins for v in self.imports.values() for i in v)
    def read(self, f):
        try:
            with open(os.path.join(self.root, f), errors="replace") as h: return h.read()
        except OSError: return ""
    def closure(self, m, seen=None):
        seen = set() if seen is None else seen
        if m not in seen and m in self.mod:
            seen.add(m)
            for i in self.imports[m]: self.closure(i, seen)
        return seen

def code(l):  # a line without its trailing comment (a # outside quotes after whitespace): prose is not a dependency
    q = None
    for i, c in enumerate(l):
        if q: q = None if c == q else q
        elif c in "\"'": q = c
        elif c == "#" and (i == 0 or l[i - 1].isspace()): return l[:i]
    return l

def scan(tree, f):
    """What f's own code names: a repo path (file; 'dir/' when named with a slash), 'bin:EXE' (an exe and its import closure) or 'lean:*' (any Lean/substrate change).
    Over-approximate on purpose: a word that merely looks like a path counts. Memoized per tree (a tree does not change during a run)."""
    if f in tree.memo: return tree.memo[f]
    lines = tree.read(f).split("\n"); text = "\n".join(code(l) for l in lines); out = {"bin:" + n for n in tree.exes if n in text}
    ptext = "\n".join(code(l) for l in lines if not l.rstrip().endswith(DATA))
    if re.search(r"\.lake/build/bin/(?![\w-]+)", text): out |= {"bin:" + n for n in tree.exes}   # an exe named dynamically: any of them
    if re.search(r"(?<![\w./-])lake (?:env|build|exe)|lean --run|\.olean|\.lake/(?!build/bin/)", text): out.add("lean:*")   # builds or loads our modules itself
    for m in TOK.finditer(ptext):
        tok = m.group(); t0 = tok[2:] if tok.startswith("./") else tok
        # A path names a repository file as a WHOLE path ("docs/ci/README.md" is not README.md). Only a path built from a variable ("$root/scripts/x" tokenizes as "root/scripts/x") or from
        # "../" stands for an unknown directory in front: there every suffix after a "/" is a candidate too.
        rooted = ptext[m.start() - 1:m.start()] == "$" or tok.startswith("../")
        if not f.startswith("scripts/test_") and t0.startswith(("docs/decisions/", "docs/studies/")): continue   # a script's mention of a decision record or a study is a citation (rationale), never an input: every one in lung today is one
        for c in (t0, "scripts/" + t0, *((t0[i + 1:] for i, ch in enumerate(t0) if ch == "/" and i + 1 < len(t0)) if rooted else ())):
            if c in tree.files: out.add(c); break
            if "/" in c.rstrip("/") and c.rstrip("/") in tree.dirs: out.add(c.rstrip("/") + "/"); break
    tree.memo[f] = out = frozenset(out - {f}); return out

def expand(tree, deps):
    """deps plus what the scripts among them run (transitively; data files and the gate runners are leaves)."""
    out, todo = set(deps), sorted(deps)
    while todo:
        d = todo.pop()
        for f in ([x for x in sorted(tree.files) if x.startswith(d)] if d.endswith("/") and d.startswith("scripts/") else [d]):
            if f in tree.files and f.startswith("scripts/") and f not in LEAF and os.path.splitext(f)[1] in ("", ".sh", ".py"):
                new = scan(tree, f) - out; out |= new | {f}; todo += sorted(new)
    return out

def sealed(tree):
    """SEALED: test -> its declared Lean allowances (`mod:M` = M and what it imports, `only:M` = M's own file). A sealed test runs no Lean code except what an allowance declares, so the
    static scan's Lean dependencies (lean:*, bin:*, a Lean source file or directory: they come from the lander scripts' DEFAULT text, which the test stubs) are dropped for it; its other
    dependencies (the scripts it runs, the data it reads) stay. The claim is checked, not trusted: the test runs in a tree whose Lean sources are poisoned and whose Lean tools and executables
    are tripwires (scripts/test_sealed_tests.sh), and the allowances against what the replay really reaches (scripts/test_sealed_reach.sh)."""
    out = {}
    for l in tree.read(SEALED).split("\n"):
        w = l.split()
        if w and w[0][0] != "#": out[w[0]] = [x for x in w[1:] if x.startswith(("mod:", "only:"))]
    return out

def leaning(d):   # a dependency that is Lean code: any lean:*, any exe and its closure, a Lean module or the substrate (a file or a directory of them)
    return d == "lean:*" or d.startswith(("bin:", "impl/", "spec/", "substrate/"))

def derive(tree):   # the committed map: each test's DIRECT dependencies (it changes only when the test script does); the transitive part is computed from the tree
    return {t: sorted(scan(tree, t)) for t in sorted(f for f in tree.files if re.fullmatch(r"scripts/test_[\w-]+\.sh", f) and not f.startswith("scripts/test_e2e_"))}

def render(m):
    return "# Test -> direct dependencies (generated by scripts/select-tests.sh --write-map; never edit: tier1 fails on drift). bin:E = the lean_exe E and its import closure; dir/ = a directory.\n" + \
           "".join(f"{t}: {' '.join(d)}\n" for t, d in sorted(m.items()))

def select(tree, m, changed, deleted, universe):
    """-> (the tests of `universe` the change can affect, why). A test absent from the map is always selected."""
    m = {t: expand(tree, d) - {t} for t, d in m.items()}; lean = set(tree.mod.values()); seal = sealed(tree)
    for t in m:
        if t in seal: m[t] = {d for d in m[t] if not leaning(d)} | set(seal[t])   # sealed: no Lean dependency but its allowances
    hit, why = {t for t in universe if t not in m}, []
    reasons = [f"{f}: deleted or renamed" for f in deleted] + ([] if tree.ok else ["the Lean import graph is not resolved"])
    exes = set()
    for f in sorted(changed):
        if f in GATE: reasons.append(f"{f}: defines the gate or the selector")
        elif f in lean or f.startswith("substrate/"):
            mod = next((k for k, v in tree.mod.items() if v == f), None)   # None: substrate/, linked into every exe
            exes |= {n for n, r in tree.exes.items() if mod is None or mod in tree.closure(r)}
        elif os.path.basename(f) in ("AGENTS.md", "CLAUDE.md") or not (f.startswith(("docs/", "scripts/", ".github/")) or f in ("README.md", "CODEOWNERS")):
            reasons.append(f"{f}: unmapped")
        for t, d in m.items():
            if f == t or any(f == x or (x.endswith("/") and f.startswith(x)) for x in d) or ("lean:*" in d and (f in lean or f.startswith("substrate/"))) or \
               any((x.startswith("only:") and tree.mod.get(x[5:]) == f) or (x.startswith("mod:") and f in {tree.mod.get(k) for k in tree.closure(x[4:])}) for x in d): hit.add(t); why.append(f"{f} -> {t}")
    hit |= {t for t, d in m.items() if exes & {x[4:] for x in d if x.startswith("bin:")}}
    return (set(universe), reasons) if reasons else (hit & set(universe), why)

def changes(root, base):
    """(changed files, deleted or renamed files) of the working tree against the merge base with `base`; None without a merge base."""
    try: mb = git("merge-base", base, "HEAD", root=root).strip()
    except subprocess.CalledProcessError: return None
    ch, de = set(), set()
    st = git("diff", "--name-status", "--no-renames", "-z", mb, root=root).split("\0")
    for s, f in zip(st[0::2], st[1::2]): (de if s == "D" else ch).add(f)
    ch |= set(git("ls-files", "-o", "--exclude-standard", root=root).split("\n")) - {""}
    d = git("diff", "-U0", mb, "--", "scripts/tier1.sh", root=root).split("\n")   # a tier1.sh diff that only ADDS `par scripts/test_X.sh` lines or comments adds a test (selected as a new file)
    if all(re.fullmatch(r"\+\s*(par scripts/test_[\w-]+\.sh\s*(#.*)?|#.*)?", l) for l in d if l and l[0] in "+-" and not l.startswith(("+++", "---"))): ch.discard("scripts/tier1.sh")
    return ch, de

def after(a, flag):
    if flag not in a: return None
    out = []
    for x in a[a.index(flag) + 1:]:   # the values up to the next flag: `--files F --tests T...` must not read the tests as files
        if x.startswith("--"): break
        out.append(x)
    return out

def main(a):
    root = git("rev-parse", "--show-toplevel", root=".").strip(); tree = Tree(root); fresh = derive(tree)
    if "--write-map" in a:
        with open(os.path.join(root, MAP), "w") as h: h.write(render(fresh))
        return 0
    if "--check-map" in a:
        if tree.read(MAP) != render(fresh): print(f"select-tests: {MAP} drifted from the test scripts: run scripts/select-tests.sh --write-map", file=sys.stderr); return 1
        return 0
    mp = os.environ.get("SELECT_MAP", os.path.join(root, MAP))   # SELECT_MAP: for self-tests (a stale or edited map)
    m = {l.split(":")[0]: l.split(":", 1)[1].split() for l in (open(mp).read().splitlines() if os.path.exists(mp) else []) if l and l[0] != "#"}
    tests = after(a, "--tests"); tests = sorted(m) if tests is None else tests; files = after(a, "--files")
    if files is not None: ch, de = {f for f in files if os.path.exists(os.path.join(root, f))}, {f for f in files if not os.path.exists(os.path.join(root, f))}
    else: ch, de = changes(root, a[a.index("--base") + 1] if "--base" in a else "origin/main") or (set(), {"<no merge base>"})
    sel, why = select(tree, m, ch, de, tests)
    if "--check" in a:   # soundness: what the committed map selects must contain what the tree itself says is affected (the map may be stale or hand-edited)
        missed = select(tree, fresh, ch, de, tests)[0] - sel
        if missed: print("select-tests: UNSOUND: affected tests not selected: " + " ".join(sorted(missed)), file=sys.stderr); return 1
    if "--explain" in a: print("\n".join(sorted(set(why))), file=sys.stderr)
    print("\n".join(t for t in tests if t in sel))
    return 0

if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
