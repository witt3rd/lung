import fs from 'node:fs'; import path from 'node:path'; import { spawnSync, execFileSync } from 'node:child_process';
const root = '/home/dt/.cache/sv-exp/repo'; const covRoot = '/home/dt/.cache/sv-exp/cov'; const SAMPLE = Number(process.argv[2] || 60);
fs.rmSync(covRoot, { recursive: true, force: true }); fs.mkdirSync(covRoot, { recursive: true });
let all = execFileSync('git', ['-C', root, 'ls-files', 'server/tests/*.test.ts', 'server/tests/**/*.test.ts']).toString().split('\n').filter(Boolean);
all = [...new Set(all)];
let s = 7; const rnd = () => { s |= 0; s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
for (let i = all.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [all[i], all[j]] = [all[j], all[i]]; }
const sample = all.slice(0, SAMPLE); const kept = []; let failed = 0, timedOut = 0; const t0 = Date.now();
sample.forEach((f, i) => {
  const dir = path.join(covRoot, String(i)); fs.mkdirSync(dir);
  const rel = f.replace(/^server\//, '');
  const r = spawnSync('nice', ['-n', '19', 'timeout', '120', 'node', '--import', './tests/helpers/keep-event-loop-open.mjs', '--import', '../scripts/dev/test-tmp-sandbox.mjs', '--experimental-strip-types', '--test', rel],
    { cwd: path.join(root, 'server'), env: { ...process.env, NODE_V8_COVERAGE: dir }, encoding: 'utf8', maxBuffer: 1 << 26 });
  if (r.status === 0) kept.push({ i, f }); else { failed++; if (r.status === 124) timedOut++; }
});
console.log(`sampled ${sample.length} server test files in ${((Date.now() - t0) / 1000).toFixed(0)}s: ${kept.length} passed, ${failed} failed or need services (${timedOut} timed out)`);
// per passing test: loaded files, executed functions
const per = [];
for (const { i, f } of kept) {
  const dir = path.join(covRoot, String(i)); const loaded = new Map(); // file -> Map(fnKey -> executed)
  for (const jf of fs.readdirSync(dir)) {
    let j; try { j = JSON.parse(fs.readFileSync(path.join(dir, jf), 'utf8')); } catch { continue; }
    for (const sc of j.result || []) {
      if (!sc.url.startsWith('file://' + root + '/')) continue; const rel = sc.url.slice(('file://' + root + '/').length);
      if (rel.includes('node_modules/') || rel === f) continue;
      const m = loaded.get(rel) || new Map();
      for (const fn of sc.functions) { const k = `${fn.functionName || '(anon)'}@${fn.ranges[0].startOffset}-${fn.ranges[0].endOffset}`; m.set(k, (m.get(k) || false) || fn.ranges[0].count > 0); }
      loaded.set(rel, m);
    }
  }
  per.push({ f, loaded });
}
// overall
let totF = 0, exF = 0, nFiles = 0; for (const p of per) for (const [, m] of p.loaded) { nFiles++; for (const [, e] of m) { totF++; if (e) exF++; } }
console.log(`across the passing tests: each loads on average ${(nFiles / per.length).toFixed(0)} source files; of the functions in those files, ${(100 * exF / totF).toFixed(1)}% were executed`);
// hubs: files loaded by the most tests; file-level vs function-level fraction
const loadCount = new Map(); for (const p of per) for (const [file] of p.loaded) loadCount.set(file, (loadCount.get(file) || 0) + 1);
const hubs = [...loadCount.entries()].sort((a, b) => b[1] - a[1]).slice(0, 14);
console.log(`\nhub files in the sample (file-level = tests that load it; function-level = for a random function in it, the tests that EXECUTE it):`);
console.log('  file-level   fn-mean  fn-median  #fns   file');
for (const [file, n] of hubs) {
  const fnTests = new Map(); for (const p of per) { const m = p.loaded.get(file); if (!m) continue; for (const [k, e] of m) { if (/^\(anon\)@0-/.test(k) || /@0-\d+$/.test(k)) continue; if (!fnTests.has(k)) fnTests.set(k, 0); if (e) fnTests.set(k, fnTests.get(k) + 1); } }
  const fr = [...fnTests.values()].map(x => x / per.length).sort((a, b) => a - b);
  const mean = fr.reduce((a, b) => a + b, 0) / (fr.length || 1); const med = fr[Math.floor(fr.length / 2)] ?? 0;
  console.log(`  ${(100 * n / per.length).toFixed(0).padStart(6)}%    ${(100 * mean).toFixed(0).padStart(6)}%   ${(100 * med).toFixed(0).padStart(6)}%   ${String(fr.length).padStart(4)}   ${file}`);
}
fs.writeFileSync('/home/dt/.cache/sv-exp/dyn.json', JSON.stringify({ tests: per.length, hubs }));
// ---- the cleaner measure: a change to ONE random function, file-level vs function-level
let sumFile = 0, sumFn = 0, nFn = 0, zero = 0; const N = per.length;
const fnExec = new Map(); // file -> Map(fn -> tests executing)
for (const p of per) for (const [file, m] of p.loaded) { let fm = fnExec.get(file); if (!fm) fnExec.set(file, fm = new Map()); for (const [k, e] of m) { if (/@0-\d+$/.test(k)) continue; fm.set(k, (fm.get(k) || 0) + (e ? 1 : 0)); } }
for (const [file, fm] of fnExec) { const fl = loadCount.get(file) / N; for (const [, c] of fm) { sumFile += fl; sumFn += c / N; nFn++; if (c === 0) zero++; } }
console.log(`\nA change to ONE random function (over ${nFn} functions in ${fnExec.size} source files, ${N} tests):`);
console.log(`  file-level footprint:     ${(100 * sumFile / nFn).toFixed(1)}% of tests affected on average (every test that LOADS the file)`);
console.log(`  function-level footprint: ${(100 * sumFn / nFn).toFixed(1)}% of tests affected on average (only tests that EXECUTE the function)`);
console.log(`  => ${(sumFile / sumFn).toFixed(1)}x fewer tests per change; ${(100 * zero / nFn).toFixed(0)}% of functions were executed by none of the ${N} sampled tests`);
const named = ['server/src/platform/tick-line.ts', 'shared/principal-form.mts', 'server/src/platform/facts/hide-rules.ts', 'server/src/platform/facts/types.ts', 'server/src/platform/request-scope.ts', 'server/src/platform/pool-limits.ts'];
console.log('\nthe static hubs from the import-graph analysis (60% of all test files import them):');
console.log('  load-by   fn-level   #fns   file');
for (const file of named) { const fm = fnExec.get(file); if (!fm) { console.log(`  (not loaded by any sampled test)  ${file}`); continue; } const fr = [...fm.values()].map(c => c / N); const mean = fr.reduce((a, b) => a + b, 0) / (fr.length || 1); console.log(`  ${(100 * loadCount.get(file) / N).toFixed(0).padStart(5)}%   ${(100 * mean).toFixed(1).padStart(6)}%   ${String(fr.length).padStart(4)}   ${file}`); }
