// worker.mjs: the same loader inside a module Worker of the runtime (Deno's Worker is V8 isolates, like a worker runtime). Usage: deno run -A worker.mjs view.wasm vectors-dir
// Prints one `NN hex` line per vector, identical to run.mjs's. The module is compiled in the worker from bytes sent by the main thread (a worker runtime forbids compiling from a path).
import { readFileSync, readdirSync } from "node:fs";
if (typeof WorkerGlobalScope !== "undefined" && self instanceof WorkerGlobalScope) {
  const { load } = await import("./run.mjs");
  self.onmessage = async (e) => {
    const view = await load(e.data.bytes);
    self.postMessage(e.data.inputs.map(([n, input]) => { try { return [n, Buffer.from(view(input)).toString("hex")]; } catch { return [n, "TRAP"]; } }));
  };
} else {
  const [wasm, dir] = Deno.args;
  const inputs = readdirSync(dir).filter((f) => f.endsWith(".json")).sort().map((f) => [f.slice(0, 2), new Uint8Array(readFileSync(`${dir}/${f}`))]);
  const w = new Worker(import.meta.url, { type: "module" });
  w.onmessage = (e) => { for (const [n, h] of e.data) console.log(n, h); w.terminate(); };
  w.postMessage({ bytes: new Uint8Array(readFileSync(wasm)), inputs });
}
