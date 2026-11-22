#!/usr/bin/env python3
"""One-off measurement of lung's Lean module graph (study 1 of 3, modular factoring).
Re-run from the repository root:  python3 docs/studies/modular-factoring/analyze.py
Writes docs/studies/modular-factoring/inventory.json (and prints a summary). Reads only: spec/, impl/, vendor/*, .land/tool/lean,
scripts/pin-roots.txt, scripts/tests-map.txt, lakefile.lean, scripts/select-tests.py (imported, to ask the real selector), and `git log` (ages).
Pure standard library; deterministic (sorted iteration, fixed Louvain order)."""
import os, re, json, subprocess, collections, sys, datetime, importlib.util

OUT = "docs/studies/modular-factoring/inventory.json"
UMB = {"Lung", "LungSpec"}          # the two generated umbrella modules (scripts/gen-aggregates.sh): they import every module of their tree
TOP_HUBS = 20

def read_imports(path):
    """`import` lines of a Lean file outside block and line comments (the Lean header grammar)."""
    txt = open(path, errors="replace").read(); res = []; i = 0; depth = 0; n = len(txt)
    while i < n:
        if txt.startswith("/-", i): depth += 1; i += 2
        elif depth and txt.startswith("-/", i): depth -= 1; i += 2
        elif depth: i += 1
        else: res.append(txt[i]); i += 1
    imps = []
    for l in "".join(res).split("\n"):
        l = re.sub(r"--.*", "", l)
        m = re.match(r"^(?:public\s+)?(?:meta\s+)?import\s+(.+)$", l)
        if m: imps += m.group(1).split()
    return imps

# ---- the modules: lung's own (spec/, impl/), the vendored libraries named in scripts/pin-roots.txt, the landing tool's Lean package
mods = {}
for d in ("spec", "impl"):
    for r, _, fs in os.walk(d):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(r, f); mods[p[len(d) + 1:-5].replace("/", ".")] = (p, "lung-" + d)
SKIP = {"vendor", ".lake", ".land", "scripts", "docs", "tests", "native", "vectors", "bindings", "abi", "include", "runtime"}
vend = {}
for line in open("scripts/pin-roots.txt"):
    if not line.strip() or line.startswith("#"): continue
    n = line.split()[0]; base = "vendor/" + n
    for r, ds, fs in os.walk(base):
        ds[:] = sorted(x for x in ds if x not in SKIP)
        for f in sorted(fs):
            if f.endswith(".lean") and f != "lakefile.lean":
                p = os.path.join(r, f); vend.setdefault(p[len(base) + 1:-5].replace("/", "."), (p, n))
for f in sorted(os.listdir(".land/tool/lean")):
    if f.endswith(".lean") and f != "lakefile.lean": vend.setdefault(f[:-5], (".land/tool/lean/" + f, "land-ledger"))
allm = dict(vend); allm.update(mods)
vend_total = collections.Counter(v[1] for v in vend.values())

# ---- nodes: lung's modules plus whatever of the vendored libraries they reach
imps = {}; todo = sorted(mods); seen = set()
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m); imps[m] = read_imports(allm[m][0]); todo += [i for i in imps[m] if i in allm]
nodes = sorted(seen)
pkg = {m: allm[m][1] for m in nodes}
file_of = {m: allm[m][0] for m in nodes}
toolchain = collections.Counter(i for m in nodes for i in imps[m] if i not in allm)
G_raw = {m: sorted({i for i in imps[m] if i in allm}) for m in nodes}                   # the declared graph (what Lean builds, what select-tests.py reads)
G = {m: ([] if m in UMB else [i for i in G_raw[m] if i not in UMB]) for m in nodes}       # the effective graph: the two umbrellas contribute no edge (nothing imports them for use)
def reverse(g):
    r = {m: [] for m in nodes}
    for m in nodes:
        for i in g[m]: r[i].append(m)
    return {m: sorted(v) for m, v in r.items()}
R_raw, R = reverse(G_raw), reverse(G)
def clos(g, root):
    s = set(); st = [root]
    while st:
        x = st.pop()
        if x not in s: s.add(x); st += g[x]
    return s

lf = open("lakefile.lean").read()
exes = dict(re.findall(r"lean_exe\s+«?([\w-]+)»?\s+where\s+root\s*:=\s*`([\w.]+)", lf))
EN = sorted(exes)
EC_raw = {e: clos(G_raw, r) for e, r in exes.items()}
EC = {e: clos(G, r) for e, r in exes.items()}
in_exes = {m: [e for e in EN if m in EC[e]] for m in nodes}

# ---- (b) strongly connected components (Tarjan) of the declared graph
sys.setrecursionlimit(20000)
idx = {}; low = {}; on = set(); stack = []; sccs = []; cnt = [0]
def tarjan(v):
    idx[v] = low[v] = cnt[0]; cnt[0] += 1; stack.append(v); on.add(v)
    for w in G_raw[v]:
        if w not in idx: tarjan(w); low[v] = min(low[v], low[w])
        elif w in on: low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = stack.pop(); on.discard(w); comp.append(w)
            if w == v: break
        sccs.append(sorted(comp))
for v in nodes:
    if v not in idx: tarjan(v)
cycles = [s for s in sccs if len(s) > 1 or s[0] in G_raw[s[0]]]

# ---- (a) layers
def levels(g):
    lv = {}
    def L(m):
        if m not in lv: lv[m] = 0 if not g[m] else 1 + max(L(i) for i in g[m])
        return lv[m]
    for m in nodes: L(m)
    return lv
lvl, lvl_raw = levels(G), levels(G_raw)

# ---- ages from git (first commit that added the file; last commit that touched it)
log = subprocess.run(["git", "log", "--no-renames", "--name-status", "--format=C %cI", "--diff-filter=AM"], capture_output=True, text=True).stdout
first = {}; last = {}; cur = None
for l in log.split("\n"):
    if l.startswith("C "): cur = l[2:]
    elif "\t" in l:
        st, p = l.split("\t", 1); last.setdefault(p, cur)
        if st == "A": first[p] = cur
head = datetime.datetime.fromisoformat(subprocess.run(["git", "log", "-1", "--format=%cI"], capture_output=True, text=True).stdout.strip())
def days(ts): return None if not ts else (head - datetime.datetime.fromisoformat(ts)).days
lines = {m: sum(1 for _ in open(file_of[m], errors="replace")) for m in nodes}

own = [m for m in nodes if pkg[m].startswith("lung") and m not in UMB]
is_own = set(own)

# ---- (a) unwired and check-only (effective graph)
unwired = [m for m in own if not in_exes[m]]
CHECK = "lung-check"
check_only = [m for m in own if in_exes[m] == [CHECK]]
exe_roots = set(exes.values())

# ---- (c) hubs: modules with the most direct importers (effective graph; the umbrellas reported apart)
imp_cnt = {m: len(R[m]) for m in nodes}
hubs = sorted((m for m in nodes if m not in UMB), key=lambda m: (-imp_cnt[m], m))[:TOP_HUBS]

# ---- (d) clusters: Louvain modularity on the undirected effective graph of lung's own modules, hubs removed
hub_own = [m for m in hubs if m in is_own]
core = [m for m in own if m not in set(hub_own)]
cs = set(core)
adj = {m: collections.Counter() for m in core}
for a in core:
    for b in G[a]:
        if b in cs and a != b: adj[a][b] += 1; adj[b][a] += 1
def louvain(adj):
    """Standard Louvain (Blondel et al. 2008), resolution 1, deterministic: nodes visited in sorted order, ties to the smaller community id."""
    comm_of = {v: v for v in adj}; levels_ = []
    cur = {v: dict(adj[v]) for v in adj}; members = {v: [v] for v in adj}
    while True:
        m2 = sum(sum(n.values()) for n in cur.values())
        if m2 == 0: break
        k = {v: sum(cur[v].values()) for v in cur}; c = {v: v for v in cur}; tot = dict(k)
        improved = False; moved = True
        while moved:
            moved = False
            for v in sorted(cur):
                cv = c[v]; w = collections.Counter()
                for u, wt in cur[v].items():
                    if u != v: w[c[u]] += wt
                tot[cv] -= k[v]
                best, bg = cv, w.get(cv, 0) - tot[cv] * k[v] / m2
                for cc in sorted(w):
                    g = w[cc] - tot[cc] * k[v] / m2
                    if g > bg + 1e-12: best, bg = cc, g
                tot[best] += k[v]
                if best != cv: c[v] = best; moved = True; improved = True
        if not improved: break
        groups = {}
        for v, cc in c.items(): groups.setdefault(cc, []).extend(members[v])
        ids = {cc: i for i, cc in enumerate(sorted(groups, key=lambda g: min(groups[g])))}
        new = {i: collections.Counter() for i in ids.values()}
        for v in cur:
            for u, wt in cur[v].items(): new[ids[c[v]]][ids[c[u]]] += wt
        cur = {i: dict(n) for i, n in new.items()}; members = {ids[cc]: sorted(g) for cc, g in groups.items()}
    return [sorted(g) for g in members.values()]
parts = louvain(adj)
parts = sorted(parts, key=lambda p: (-len(p), p[0]))
cluster_of = {}
names = []
for i, p in enumerate(parts):
    cid = "K%02d" % (i + 1); names.append(cid)
    for m in p: cluster_of[m] = cid
for m in hub_own: cluster_of[m] = "HUB"
for m in nodes:
    if m in UMB: cluster_of[m] = "UMBRELLA"
    elif not pkg[m].startswith("lung"): cluster_of[m] = pkg[m]
# modularity Q of the whole partition (undirected, all non-umbrella nodes)
und = collections.Counter()
for a in nodes:
    for b in G[a]:
        if a != b: und[frozenset((a, b))] += 1
m_total = sum(und.values()); deg = collections.Counter()
for e, w in und.items():
    for x in e: deg[x] += w
cdeg = collections.Counter(); cin = collections.Counter()
for m, d in deg.items(): cdeg[cluster_of[m]] += d
for e, w in und.items():
    cs_ = {cluster_of[x] for x in e}
    if len(cs_) == 1: cin[next(iter(cs_))] += w
Q = sum(cin[c] / m_total - (cdeg[c] / (2 * m_total)) ** 2 for c in cdeg)
Q_own_only = None

def anchor(members):
    memset = set(members)
    return sorted(members, key=lambda m: (-sum(1 for x in R[m] if x in memset), m))[0]
clusters = []
all_cids = names + ["HUB"] + sorted({cluster_of[m] for m in nodes if cluster_of[m] not in names and cluster_of[m] not in ("HUB", "UMBRELLA")})
for cid in all_cids:
    mem = sorted(m for m in nodes if cluster_of[m] == cid)
    ms = set(mem)
    internal = sum(1 for a in mem for b in G[a] if b in ms)
    out_edges = collections.Counter(); in_edges = collections.Counter()
    for a in mem:
        for b in G[a]:
            if b not in ms and cluster_of[b] != "UMBRELLA": out_edges[cluster_of[b]] += 1
        for b in R[a]:
            if b not in ms and cluster_of[b] != "UMBRELLA": in_edges[cluster_of[b]] += 1
    ext = sum(out_edges.values()) + sum(in_edges.values())
    ex = collections.Counter(e for m in mem for e in in_exes[m])
    clusters.append({
        "id": cid, "anchor": anchor(mem), "size": len(mem),
        "spec_modules": sum(1 for m in mem if pkg[m] == "lung-spec"), "impl_modules": sum(1 for m in mem if pkg[m] == "lung-impl"),
        "check_modules": sum(1 for m in mem if m.startswith("Lung.") and m.endswith("Check")),
        "lines": sum(lines[m] for m in mem),
        "internal_edges": internal, "edges_out": sum(out_edges.values()), "edges_in": sum(in_edges.values()),
        "cohesion": round(internal / (internal + ext), 3) if internal + ext else None,
        "imports_clusters": dict(sorted(out_edges.items())), "imported_by_clusters": dict(sorted(in_edges.items())),
        "executables_any": sorted(ex), "executables_all_modules": sorted(e for e, n in ex.items() if n == len(mem)),
        "unwired_modules": sum(1 for m in mem if m in set(unwired)),
        "modules": mem})
cl_by = {c["id"]: c for c in clusters}

# ---- (e) per executable
per_exe = {}
for e in EN:
    cl = EC[e]; own_cl = [m for m in cl if m in is_own]
    shared_all = [m for m in cl if len(in_exes[m]) == len(EN)]
    shared_other = [m for m in cl if len(in_exes[m]) >= 2]
    blast = (sum(len(in_exes[m]) - 1 for m in cl) / len(cl) / (len(EN) - 1)) if cl else 0
    cc = collections.Counter(cluster_of[m] for m in cl)
    per_exe[e] = {"root": exes[e], "closure_effective": len(cl), "closure_declared": len(EC_raw[e]),
        "own_modules": len(own_cl), "vendored_modules": len(cl) - len(own_cl),
        "modules_in_every_executable": len(shared_all), "share_in_every_executable": round(len(shared_all) / len(cl), 3),
        "modules_in_at_least_half_of_the_executables": sum(1 for m in cl if len(in_exes[m]) * 2 >= len(EN)), "share_in_at_least_half_of_the_executables": round(sum(1 for m in cl if len(in_exes[m]) * 2 >= len(EN)) / len(cl), 3),
        "modules_in_every_other_non_tiny_executable": sum(1 for m in cl if all(m in EC[x] for x in EN if x not in ("skeleton", "lung-protected"))), "declared_modules_in_every_executable": sum(1 for m in EC_raw[e] if all(m in EC_raw[x] for x in EN)),
        "modules_in_any_other_executable": len(shared_other), "share_in_any_other_executable": round(len(shared_other) / len(cl), 3),
        "mean_overlap_of_a_module": round(blast, 3),
        "clusters": dict(sorted(cc.items()))}

# ---- (f) tests by cluster: ask the real selector
spec_ = importlib.util.spec_from_file_location("select_tests", "scripts/select-tests.py"); st = importlib.util.module_from_spec(spec_); spec_.loader.exec_module(st)
GENERATED = ["spec/LungSpec.lean", "impl/Lung/Registry.lean"]   # generated by scripts/gen-aggregates.sh and git-ignored: the selector's file list omits them when absent from a checkout; add them so the real selector sees the same graph this script measured
def make_tree(force_ok=False, umbrella_free=False):
    t = st.Tree(os.getcwd()); t.files |= {g for g in GENERATED if os.path.isfile(g)}
    t.mod = {f[len(d) + 1:-5].replace("/", "."): f for f in sorted(t.files) for d in ("impl", "spec") if f.startswith(d + "/") and f.endswith(".lean")}
    t.imports = {m: re.findall(r"^import\s+([\w.]+)", t.read(f), re.M) for m, f in t.mod.items()}
    t.memo = {}
    if umbrella_free: t.imports = {m: ([] if m in UMB else [i for i in v if i not in UMB]) for m, v in t.imports.items()}
    pins_ = {l.split()[1] for l in open("scripts/pin-roots.txt") if l.strip() and l[0] != "#"}
    t.unresolved = sorted({i for v in t.imports.values() for i in v if i not in t.mod and i.split(".")[0] not in {"Lean", "Init", "Std", "Lake"} | pins_})
    t.ok = bool(t.exes) and all(r in t.mod for r in t.exes.values()) and not t.unresolved
    if force_ok: t.ok = True
    return t
tmap = {l.split(":")[0]: l.split(":", 1)[1].split() for l in open("scripts/tests-map.txt") if l.strip() and l[0] != "#"}
universe = sorted(tmap)
VARIANTS = {"actual": make_tree(), "resolved": make_tree(force_ok=True), "resolved_umbrella_free": make_tree(force_ok=True, umbrella_free=True)}
unresolved_imports = VARIANTS["actual"].unresolved
selector_ok = VARIANTS["actual"].ok
def select_for(variant, files): return sorted(st.select(VARIANTS[variant], tmap, set(files), set(), universe)[0])
mod_tests = {v: {m: select_for(v, [file_of[m]]) for m in own} for v in VARIANTS}
tests_by_cluster = {}
for c in clusters:
    ms = [m for m in c["modules"] if m in is_own]
    if not ms: continue
    row = {"modules": len(ms)}
    for v in VARIANTS:
        u = sorted({t for m in ms for t in mod_tests[v][m]})
        row[v] = {"tests_selected_by_the_union_of_its_modules": len(u), "tests": u,
                  "modules_selecting_every_test": sum(1 for m in ms if len(mod_tests[v][m]) == len(universe)),
                  "modules_selecting_no_test": sum(1 for m in ms if not mod_tests[v][m]),
                  "mean_tests_per_module": round(sum(len(mod_tests[v][m]) for m in ms) / len(ms), 2)}
    tests_by_cluster[c["id"]] = row
hists = {v: dict(sorted(collections.Counter(len(x) for x in mod_tests[v].values()).items())) for v in VARIANTS}
test_deps = {t: tmap[t] for t in universe}
test_exes = {t: sorted(x[4:] for x in d if x.startswith("bin:")) for t, d in tmap.items()}

# ---- the modules table
modules = {}
for m in nodes:
    modules[m] = {"file": file_of[m], "package": pkg[m], "layer": lvl[m], "layer_declared": lvl_raw[m], "lines": lines[m],
        "imports": G_raw[m], "imports_toolchain": sorted({i for i in imps[m] if i not in allm}),
        "importers": R[m], "importers_declared": R_raw[m], "cluster": cluster_of[m],
        "executables": in_exes[m], "executables_declared": [e for e in EN if m in EC_raw[e]],
        "in_cycle": any(m in s for s in cycles),
        "age_days": days(first.get(file_of[m])), "last_touched_days": days(last.get(file_of[m])),
        "unwired": m in set(unwired), "check_only": m in set(check_only)}

um = {}
for m in unwired:
    um[m] = modules[m]["age_days"]
import statistics
ages = [v for v in um.values() if v is not None]
summary = {
  "head_date": head.isoformat(),
  "modules_total_in_graph": len(nodes), "lung_spec": sum(1 for m in own if pkg[m] == "lung-spec"), "lung_impl": sum(1 for m in own if pkg[m] == "lung-impl"),
  "vendored_modules_in_graph": sum(1 for m in nodes if not pkg[m].startswith("lung")),
  "vendored_modules_total_by_package": dict(sorted(vend_total.items())),
  "vendored_modules_reached_by_package": dict(sorted(collections.Counter(pkg[m] for m in nodes if not pkg[m].startswith("lung")).items())),
  "toolchain_imports": dict(toolchain.most_common()),
  "edges_declared": sum(len(v) for v in G_raw.values()), "edges_effective": sum(len(v) for v in G.values()),
  "cycles": [s for s in cycles], "max_layer": max(lvl.values()), "max_layer_declared": max(lvl_raw.values()),
  "executables": len(EN), "unwired_modules": len(unwired), "unwired_age_days": {"min": min(ages), "median": statistics.median(ages), "max": max(ages)} if ages else None,
  "check_only_modules": len(check_only), "umbrella_importers": {u: len(R_raw[u]) for u in sorted(UMB)},
  "modularity_Q": round(Q, 3), "clusters_found": len(names), "louvain_hubs_removed": hub_own,
  "tests": len(universe), "selector_resolves_the_import_graph": selector_ok, "selector_unresolved_imports": unresolved_imports,
  "tests_selected_per_module_histogram": hists}
hub_tab = [{"module": m, "package": pkg[m], "importers": imp_cnt[m], "importers_declared": len(R_raw[m]), "executables": len(in_exes[m]), "share_of_executables": round(len(in_exes[m]) / len(EN), 3), "cluster": cluster_of[m]} for m in hubs]
data = {"method": {"graph": "import lines parsed outside comments from spec/, impl/, the vendored libraries named in scripts/pin-roots.txt (only modules reachable from lung's own) and .land/tool/lean; toolchain imports (Lean, Std, Init) counted apart",
                   "declared_vs_effective": "declared = every import line; effective = the two generated umbrellas (Lung, LungSpec) removed as sources of edges (an import of LungSpec by an impl module stays an edge in the declared graph and is dropped in the effective one: its closure is all 249 spec modules)",
                   "layer": "0 for a module with no lung/vendored import, else 1 + the maximum layer of its imports",
                   "executables": "lean_exe roots read from lakefile.lean; closure = transitive imports",
                   "hubs": "the 20 modules with the most direct importers in the effective graph",
                   "clusters": "Louvain modularity maximisation (resolution 1, deterministic order, own implementation) over the undirected effective import graph of lung's own modules minus its hubs; each vendored library is one fixed cluster; the hubs are one set HUB; cohesion = internal edges / (internal + edges in + edges out)",
                   "tests": "scripts/select-tests.py imported and asked: the tests a change to each module's file selects, with the committed scripts/tests-map.txt"},
        "summary": summary, "executables": per_exe, "hubs": hub_tab, "clusters": clusters, "tests_by_cluster": tests_by_cluster,
        "test_executables": test_exes, "unwired": um, "check_only": check_only, "modules": modules}
json.dump(data, open(OUT, "w"), indent=1, sort_keys=True)
print(json.dumps(summary, indent=1))
