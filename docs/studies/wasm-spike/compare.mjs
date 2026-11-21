// compare.mjs: byte-for-byte comparison of view.wasm with the native binary on every vector, plus the measurements. Usage: <node|deno run -A> compare.mjs view.wasm view-native vectors-dir
// Prints one line per vector (`NN same|DIFF|TRAP name`) and a summary. A trap is a typed failure of the wasm (an unreachable instruction), never a wrong answer.
import { readFileSync, readdirSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { load } from "./run.mjs";
const [wasm, native, dir] = (typeof Deno !== "undefined" ? Deno.args : process.argv.slice(2));
const bytes = readFileSync(wasm);
const names = Object.fromEntries(readFileSync(`${dir}/names.txt`, "utf8").trim().split("\n").map((l) => [l.slice(0, 2), l.slice(3)]));
const t0 = performance.now();
let view = await load(bytes);
const tInst = performance.now() - t0;
const files = readdirSync(dir).filter((f) => f.endsWith(".json")).sort();
let same = 0, diff = 0, trap = 0, first = true, tFirst = 0;
const times = [];
const fresh = []; // outputs of a second, fresh instance: determinism across instances and across history
for (const f of files) {
  const input = readFileSync(`${dir}/${f}`);
  const ref = spawnSync(native, { input }).stdout;
  let out, verdict;
  try {
    const t = performance.now(); out = view(input); const dt = performance.now() - t;
    if (first) { tFirst = dt; first = false; } else times.push(dt);
    verdict = Buffer.compare(Buffer.from(out), ref) === 0 ? "same" : "DIFF";
  } catch (e) { verdict = "TRAP"; view = await load(bytes); first = false; }
  if (verdict === "same") same++; else if (verdict === "DIFF") diff++; else trap++;
  console.log(f.slice(0, 2), verdict, names[f.slice(0, 2)]);
  if (verdict === "same") { const v2 = await load(bytes); fresh.push(Buffer.compare(Buffer.from(v2(input)), Buffer.from(out)) === 0); }
}
console.log(`vectors=${files.length} same=${same} DIFF=${diff} TRAP=${trap} fresh-instance-equal=${fresh.filter(Boolean).length}/${fresh.length}`);
// per-call time on one small and one large input, 2000 and 200 calls
const timeit = (f, n) => { const input = readFileSync(`${dir}/${f}`); view(input); const t = performance.now(); for (let i = 0; i < n; i++) view(input); return (performance.now() - t) / n; };
view = await load(bytes);
console.log(`instantiate_ms=${tInst.toFixed(2)} first_call_ms=${tFirst.toFixed(3)} small_call_ms=${timeit("20.json", 2000).toFixed(4)} large_call_ms=${timeit("29.json", 200).toFixed(4)} (large input ${readFileSync(`${dir}/29.json`).length} bytes)`);
// peak memory: the module's linear memory after the large call (it only grows)
const v3 = await load(bytes); const m0 = v3.memoryBytes(); v3(readFileSync(`${dir}/29.json`)); console.log(`memory_bytes: fresh_instance=${m0} after_large_call=${v3.memoryBytes()} after_small_calls=${view.memoryBytes()}`);
