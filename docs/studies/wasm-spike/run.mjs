// run.mjs: load view.wasm in Node, Deno or a worker runtime (the same loader: a module with no imports), run every vector, print `NN <hex of output>` or `NN TRAP`. Usage: node run.mjs view.wasm vectors-dir [--fresh]
import { readFileSync, readdirSync } from "node:fs";
export async function load(bytes) {
  const { instance } = await WebAssembly.instantiate(bytes, {});
  const x = instance.exports;
  const view = function (input) {
    const p = x.alloc(Math.max(input.length, 1));
    new Uint8Array(x.memory.buffer, p, input.length).set(input);
    const o = x.view(p, input.length);
    x.dealloc(p);
    const dv = new DataView(x.memory.buffer);
    const n = dv.getUint32(o, true);
    return new Uint8Array(x.memory.buffer.slice(o + 4, o + 4 + n));
  };
  view.memoryBytes = () => x.memory.buffer.byteLength;
  return view;
}
const hex = (u) => Buffer.from(u).toString("hex");
if (process.argv[1] && process.argv[1].endsWith("run.mjs")) {
  const [wasm, dir, mode] = process.argv.slice(2);
  const bytes = readFileSync(wasm);
  let shared = await load(bytes);
  for (const f of readdirSync(dir).filter((f) => f.endsWith(".json")).sort()) {
    const input = readFileSync(`${dir}/${f}`);
    try { const v = mode === "--fresh" ? await load(bytes) : shared; console.log(f.slice(0, 2), hex(v(input))); }
    catch (e) { console.log(f.slice(0, 2), "TRAP"); if (mode !== "--fresh") shared = await load(bytes); }
  }
}
