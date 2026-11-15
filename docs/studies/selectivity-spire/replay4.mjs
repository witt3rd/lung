import ts from '/home/dt/.cache/sv-exp/repo/node_modules/typescript/lib/typescript.js';
import fs from 'node:fs'; import path from 'node:path'; import { execFileSync } from 'node:child_process';
const root = '/home/dt/.cache/sv-exp/repo'; const covRoot = '/home/dt/.cache/sv-exp/cov'; const N = Number(process.argv[2] || 400); const SAMPLE = 150;
const git = (...a) => execFileSync('git', ['-C', root, ...a], { maxBuffer: 1 << 28 }).toString();
// the same seeded sample as dyn.mjs
let all = [...new Set(git('ls-files', 'server/tests/*.test.ts', 'server/tests/**/*.test.ts').split('\n').filter(Boolean))];
let s = 7; const rnd = () => { s |= 0; s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
for (let i = all.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [all[i], all[j]] = [all[j], all[i]]; }
const sample = all.slice(0, SAMPLE);
// footprints: per test, file -> {loaded, executedNames}
const fp = sample.map((f, i) => { const dir = path.join(covRoot, String(i)); const m = new Map();
  for (const jf of fs.readdirSync(dir)) { let j; try { j = JSON.parse(fs.readFileSync(path.join(dir, jf), 'utf8')); } catch { continue; }
    for (const sc of j.result || []) { if (!sc.url.startsWith('file://' + root + '/')) continue; const rel = sc.url.slice(root.length + 8); if (rel.includes('node_modules/') || rel === f) continue;
      const e = m.get(rel) || new Set(); for (const fn of sc.functions) if (fn.functionName && fn.ranges[0].count > 0 && fn.ranges[0].startOffset > 0) e.add(fn.functionName); m.set(rel, e); } }
  return m; });
const loadedBy = new Map(), execBy = new Map(); // file -> Set(test idx); file#name -> Set(test idx)
fp.forEach((m, t) => { for (const [file, names] of m) { (loadedBy.get(file) || loadedBy.set(file, new Set()).get(file)).add(t); for (const n of names) { const k = file + '#' + n; (execBy.get(k) || execBy.set(k, new Set()).get(k)).add(t); } } });
// function-like nodes with a name, from the file AT THAT COMMIT
function regions(file, src) { const sf = ts.createSourceFile(file, src, ts.ScriptTarget.Latest, true); const out = [];
  const nameOf = n => { if (n.name && n.name.getText) return n.name.getText(sf); const p = n.parent; if (p && ts.isVariableDeclaration(p) && p.name) return p.name.getText(sf); if (p && ts.isPropertyAssignment(p)) return p.name.getText(sf); if (p && ts.isPropertyDeclaration(p)) return p.name.getText(sf); return null; };
  const isFn = n => ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isGetAccessor(n) || ts.isSetAccessor(n) || ts.isConstructorDeclaration(n);
  (function walk(n, enclosing) { let enc = enclosing; if (isFn(n)) { const nm = ts.isConstructorDeclaration(n) ? 'constructor' : nameOf(n); out.push({ s: sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1, e: sf.getLineAndCharacterOfPosition(n.getEnd()).line + 1, name: nm, depth: enclosing }); enc = enclosing + 1; } ts.forEachChild(n, c => walk(c, enc)); })(sf, 0);
  return out; }
function topKind(file, src, a, b) { const sf = ts.createSourceFile(file, src, ts.ScriptTarget.Latest, true); const kinds = new Set();
  for (const st of sf.statements) { const s0 = sf.getLineAndCharacterOfPosition(st.getStart(sf)).line + 1, e0 = sf.getLineAndCharacterOfPosition(st.getEnd()).line + 1; if (e0 < a || s0 > b) continue;
    if (ts.isImportDeclaration(st) || ts.isExportDeclaration(st)) kinds.add('import'); else if (ts.isInterfaceDeclaration(st) || ts.isTypeAliasDeclaration(st)) kinds.add('type'); else kinds.add('value'); }
  return kinds.size === 0 ? 'comment' : kinds.has('value') ? 'value' : [...kinds].join('+'); }
function hunkRegions(file, src, a, b) { const sf = ts.createSourceFile(file, src, ts.ScriptTarget.Latest, true); const out = { fns: new Set(), value: false, imp: false, type: false };
  const L = n => [sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1, sf.getLineAndCharacterOfPosition(n.getEnd()).line + 1]; const ov = n => { const [x, y] = L(n); return !(y < a || x > b); };
  const fnInit = d => d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer));
  for (const st of sf.statements) { if (!ov(st)) continue;
    if (ts.isImportDeclaration(st) || ts.isExportDeclaration(st)) out.imp = true;
    else if (ts.isInterfaceDeclaration(st) || ts.isTypeAliasDeclaration(st)) out.type = true;
    else if (ts.isFunctionDeclaration(st) && st.name) out.fns.add(st.name.getText(sf));
    else if (ts.isVariableStatement(st)) { for (const d of st.declarationList.declarations) if (ov(d)) { if (fnInit(d) && d.name) out.fns.add(d.name.getText(sf)); else out.value = true; } }
    else if (ts.isClassDeclaration(st)) { let hit = false; for (const m of st.members) { if (!ov(m)) continue; if ((ts.isMethodDeclaration(m) || ts.isGetAccessor(m) || ts.isSetAccessor(m)) && m.name) { out.fns.add(m.name.getText(sf)); hit = true; } else if (ts.isConstructorDeclaration(m)) { out.fns.add('constructor'); hit = true; } else { out.value = true; hit = true; } } if (!hit) out.value = true; }
    else out.value = true; }
  return out; }
function hunks(sha, file) { let d; try { d = git('diff', '-U0', sha + '^', sha, '--', file); } catch { return null; } const hs = [];
  for (const l of d.split('\n')) { const m = l.match(/^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@/); if (m) { const a = Number(m[1]), n = m[2] === undefined ? 1 : Number(m[2]); hs.push([a, Math.max(a, a + n - 1)]); } } return hs; }
const log = git('log', '--first-parent', '-n', String(N), '--name-only', '--format=@@%H').split('@@').filter(Boolean);
const allKinds = {}; const CODE = /\.(ts|mts|js|mjs)$/; const res = [];
for (const blk of log) { const lines = blk.split('\n').filter(Boolean); const sha = lines.shift(); const fsx = lines.filter(f => CODE.test(f) && (f.startsWith('server/src/') || f.startsWith('server/') && !f.startsWith('server/tests/') || f.startsWith('shared/')) && loadedBy.has(f));
  if (!fsx.length) continue; const fileLvl = new Set(), regLvl = new Set(), prgLvl = new Set(); let topLevel = 0, fnHunks = 0; const kinds = {};
  for (const f of fsx) { for (const t of loadedBy.get(f)) fileLvl.add(t);
    let src; try { src = git('show', sha + ':' + f); } catch { for (const t of loadedBy.get(f)) { regLvl.add(t); prgLvl.add(t); } topLevel++; continue; }
    const hs = hunks(sha, f); if (!hs || !hs.length) { for (const t of loadedBy.get(f)) { regLvl.add(t); prgLvl.add(t); } topLevel++; continue; }
    for (const [a, b] of hs) { const r = hunkRegions(f, src, a, b); const touchedFn = [...r.fns]; fnHunks += touchedFn.length;
      for (const n of touchedFn) for (const t of execBy.get(f + '#' + n) || []) { regLvl.add(t); prgLvl.add(t); }
      if (r.value) { topLevel++; for (const t of loadedBy.get(f)) { regLvl.add(t); prgLvl.add(t); } }
      if (r.imp || r.type) { if (!r.value) topLevel++; for (const t of loadedBy.get(f)) regLvl.add(t); }
      if (!touchedFn.length && !r.value && !r.imp && !r.type) { allKinds.comment = (allKinds.comment || 0) + 1; } else { if (r.value) allKinds.value = (allKinds.value || 0) + 1; if (r.imp) allKinds.import = (allKinds.import || 0) + 1; if (r.type) allKinds.type = (allKinds.type || 0) + 1; if (touchedFn.length) allKinds['function(s)'] = (allKinds['function(s)'] || 0) + 1; } } }
  res.push({ sha: sha.slice(0, 9), files: fsx.length, fileLvl: fileLvl.size, regLvl: regLvl.size, prgLvl: prgLvl.size, topLevel, fnHunks }); }
const T = sample.length; const q = (a, p) => a[Math.floor(p * (a.length - 1))] ?? 0; const pc = x => (100 * x / T).toFixed(1) + '%';
const F = res.map(r => r.fileLvl).sort((a, b) => a - b), R = res.map(r => r.regLvl).sort((a, b) => a - b);
console.log(`replayed ${res.length} merged changes that touched a server/shared source file loaded by the ${T} sampled tests:`);
console.log(`  file-level   median ${pc(q(F, .5))}  mean ${pc(F.reduce((a, b) => a + b, 0) / F.length)}  p90 ${pc(q(F, .9))}  max ${pc(q(F, 1))}`);
console.log(`  region-level median ${pc(q(R, .5))}  mean ${pc(R.reduce((a, b) => a + b, 0) / R.length)}  p90 ${pc(q(R, .9))}  max ${pc(q(R, 1))}`);
const sumF = F.reduce((a, b) => a + b, 0), sumR = R.reduce((a, b) => a + b, 0); console.log(`  => ${(sumF / Math.max(1, sumR)).toFixed(1)}x less test work overall at region level (sum over changes)`);
const onlyFn = res.filter(r => r.topLevel === 0).length, mixed = res.filter(r => r.topLevel > 0).length;
console.log(`  changes whose every hunk is inside a named function: ${onlyFn} (${(100 * onlyFn / res.length).toFixed(0)}%); with a top-level edit (constant, import, export, class body, unnamed): ${mixed} (${(100 * mixed / res.length).toFixed(0)}%)`);
const zero = res.filter(r => r.regLvl === 0).length; console.log(`  changes that no sampled test executes at all (region-level 0 tests): ${zero} (${(100 * zero / res.length).toFixed(0)}%)`);

const P = res.map(r => r.prgLvl).sort((a, b) => a - b); const sumP = P.reduce((a, b) => a + b, 0);
console.log(`  pragmatic region-level (comment, import/export lines and type declarations have no runtime effect on a test): median ${pc(q(P, .5))}  mean ${pc(sumP / P.length)}  p90 ${pc(q(P, .9))}`);
console.log(`  => ${(sumF / Math.max(1, sumP)).toFixed(1)}x less test work overall than file-level`);
const tot = Object.values(allKinds).reduce((a, b) => a + b, 0); console.log('  what the top-level hunks are: ' + Object.entries(allKinds).sort((a, b) => b[1] - a[1]).map(([k, n]) => `${k} ${n} (${(100 * n / tot).toFixed(0)}%)`).join(', '));
const pz = res.filter(r => r.prgLvl === 0).length; console.log(`  changes with zero affected sampled tests under the pragmatic rule: ${pz} (${(100 * pz / res.length).toFixed(0)}%)`);
