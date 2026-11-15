import ts from '/home/dt/.cache/sv-exp/repo/node_modules/typescript/lib/typescript.js';
import fs from 'node:fs'; import path from 'node:path'; import { execFileSync } from 'node:child_process';
const root = '/home/dt/.cache/sv-exp/repo'; const N = Number(process.argv[2] || 400);
const git = (...a) => execFileSync('git', ['-C', root, ...a], { maxBuffer: 1 << 28 }).toString();
const files = git('ls-files', '-z').split('\0').filter(Boolean); const fileSet = new Set(files);
const CODE = /\.(ts|tsx|mts|cts|js|jsx|mjs|cjs)$/; const code = files.filter(f => CODE.test(f) && !f.endsWith('.d.ts'));
const EXTS = ['.ts', '.tsx', '.mts', '.js', '.jsx', '.mjs', '.cjs', '.json'];
function resolve(from, spec) {
  if (!spec.startsWith('.')) return null; // packages, node: builtins: external
  const base = path.posix.join(path.posix.dirname(from), spec); const c = [base];
  const m = base.match(/^(.*)\.(js|mjs|jsx|cjs)$/); if (m) { c.push(m[1] + '.ts', m[1] + '.tsx', m[1] + '.mts'); }
  for (const e of EXTS) { c.push(base + e); c.push(base + '/index' + e); }
  return c.find(x => fileSet.has(x)) || null;
}
const rev = new Map(); let edges = 0;
for (const f of code) {
  let src; try { src = fs.readFileSync(path.join(root, f), 'utf8'); } catch { continue; }
  const pre = ts.preProcessFile(src, true, true);
  for (const imp of pre.importedFiles) { const r = resolve(f, imp.fileName); if (r) { edges++; if (!rev.has(r)) rev.set(r, new Set()); rev.get(r).add(f); } }
}
const isTest = f => /\.test\.(ts|tsx|mts|js|mjs|cjs)$/.test(f);
const tests = code.filter(isTest); const testSet = new Set(tests);
const cache = new Map();
function affected(f) { // tests that transitively import f (or are f)
  if (cache.has(f)) return cache.get(f);
  const seen = new Set([f]); const q = [f]; const out = new Set();
  while (q.length) { const x = q.pop(); if (testSet.has(x)) out.add(x); for (const y of rev.get(x) || []) if (!seen.has(y)) { seen.add(y); q.push(y); } }
  cache.set(f, out); return out;
}
console.log(`files tracked ${files.length}; code ${code.length}; import edges ${edges}; test files ${tests.length}`);
// hubs
const hubs = code.filter(f => !isTest(f)).map(f => [f, affected(f).size]).sort((a, b) => b[1] - a[1]);
const pct = (x, t = tests.length) => (100 * x / t).toFixed(1) + '%';
console.log('\nwidest source files (tests that import them, transitively):');
for (const [f, n] of hubs.slice(0, 12)) console.log(`  ${String(n).padStart(5)} ${pct(n).padStart(6)}  ${f}`);
const widths = hubs.map(h => h[1]).sort((a, b) => a - b); const q = p => widths[Math.floor(p * (widths.length - 1))];
console.log(`\nper source file: median ${q(.5)} tests (${pct(q(.5))}), p90 ${q(.9)} (${pct(q(.9))}), p99 ${q(.99)} (${pct(q(.99))}); files reaching zero tests: ${widths.filter(x => x === 0).length}`);
// replay
const log = git('log', '--first-parent', '-n', String(N), '--name-only', '--format=@@%H').split('@@').filter(Boolean);
const GLOBAL = /(^|\/)(package(-lock)?\.json|tsconfig[^/]*\.json|pnpm-lock\.yaml|\.node-version|\.nvmrc)$|\.(sql|ya?ml)$|(^|\/)\.env/;
const DOC = /\.(md|txt)$/; const rows = [];
for (const blk of log) {
  const lines = blk.split('\n').filter(Boolean); const sha = lines.shift(); const fs_ = lines;
  if (!fs_.length) continue;
  let kind = 'code', set = new Set(), unknown = 0, global = false, nonDoc = 0, nCode = 0;
  for (const f of fs_) {
    if (DOC.test(f)) continue; nonDoc++;
    if (GLOBAL.test(f)) { global = true; continue; }
    if (CODE.test(f)) { nCode++; if (fileSet.has(f)) for (const t of affected(f)) set.add(t); else unknown++; }
    else unknown++; // css, svg, json fixtures, ...: static analysis cannot tell who reads them
  }
  kind = nonDoc === 0 ? 'doc-only' : global ? 'global' : (nCode === 0 ? 'assets-only' : 'code');
  rows.push({ sha: sha.slice(0, 9), files: fs_.length, kind, affected: set.size, unknown });
}
const by = {}; for (const r of rows) (by[r.kind] ||= []).push(r);
console.log(`\nreplayed ${rows.length} merged changes:`);
for (const [k, v] of Object.entries(by)) console.log(`  ${k.padEnd(12)} ${String(v.length).padStart(4)} (${(100 * v.length / rows.length).toFixed(0)}%)`);
const code_ = (by.code || []).map(r => r.affected).sort((a, b) => a - b); const cq = p => code_[Math.floor(p * (code_.length - 1))] ?? 0;
console.log(`\nfor the ${code_.length} code-only changes, test files affected out of ${tests.length} (file-level, static, an UPPER bound):`);
console.log(`  min ${cq(0)}  median ${cq(.5)} (${pct(cq(.5))})  mean ${(code_.reduce((a, b) => a + b, 0) / (code_.length || 1)).toFixed(0)}  p75 ${cq(.75)} (${pct(cq(.75))})  p90 ${cq(.9)} (${pct(cq(.9))})  max ${cq(1)} (${pct(cq(1))})`);
const buckets = [[0, 0], [1, 10], [11, 100], [101, 500], [501, 1000], [1001, 1e9]];
for (const [a, b] of buckets) { const n = code_.filter(x => x >= a && x <= b).length; console.log(`    ${String(a).padStart(4)}..${b === 1e9 ? 'all' : String(b).padEnd(4)}  ${String(n).padStart(4)} changes  ${'#'.repeat(Math.round(40 * n / (code_.length || 1)))}`); }
fs.writeFileSync('/home/dt/.cache/sv-exp/replay.json', JSON.stringify(rows));
