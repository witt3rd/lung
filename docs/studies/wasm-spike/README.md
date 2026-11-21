# Study: can a proved Lean view function run as WebAssembly, byte-identical to the native binary?

Status: study with a prototype. Scratch code and documents only, all under `docs/studies/wasm-spike/`; no product file changed. Date of the tree read: `e73a479`.
Everything below was MEASURED in this worktree unless it says "not measured".

## Answer in one paragraph

**Yes for a module that imports only `Init`, with one hard limit.** `LungSpec.Flow` (the forecast: `forecast`, `quantile`, `sortNat`) plus the family's `vbm-json` (`LeanJson.parseFast`, `printBytes`) compiles to a **74,217-byte freestanding wasm32 module (15,551 bytes gzipped, no imports)**. It gave the **same bytes as the native binary on 27 of 30 fixed inputs** (empty, refused, deep and malformed ones included). The other 3 **trap** (never a wrong answer): a number above 2^31-1 needs a bignum, and the freestanding runtime has none (section 4).
**The fleet view is NO-GO today** and the health report is **NOT MEASURED, GO on its imports** (section 6). Neither fails for size or speed: they fail on the JSON dependency (the proved types are `Lean.Json` itself) and on the missing bignum.

| | go / no-go | the blocker, with its number |
|---|---|---|
| `Flow` forecast (prototype) | **GO** as a prototype | 27/30 equal, 3 trap on Nat > 2^31-1 (bignum) |
| fleet view (`FleetProject.viewOfLines` + `FleetViewRun.document`) | **NO-GO** until the JSON port and the bignum | 13 modules in the import closure (the `Lean.Data.Json` import is in `FleetView`, `Charter`, `PoolRowsRead`, `Requeue`, `QueueCli`, `BlockDigest`); the amounts are pico-dollars (`spentPico`, about 10^12 > 2^31) |
| health report (`LungSpec.Health`) | **GO on imports, not built** | `Health.lean` imports `SortCore` only (Init); it has no JSON codec and no entry point yet |

## 1. Which modules pull `Lean` in (step 1)

Import closures read from the `import` lines (`spec/`, `vendor/`) and, for the toolchain, from its `src/lean` tree:

| module | local closure | external imports | verdict |
|---|---|---|---|
| `LungSpec.Flow` | `Flow`, `Pace`, `SortCore` (3) | none: `Init` only | **smallest; used for the prototype** |
| `LungSpec.Health` | `Health`, `SortCore` (2) | none: `Init` only | same class; no codec yet |
| `LungSpec.BlockDigest` | `BlockDigest`, `SortCore` (2) | `Lean.Data.Json` | the Json reader is the culprit |
| `LungSpec.FleetView` | itself (1) | `Lean.Data.Json`, `Std.Data.String.ToNat` | culprit |
| `LungSpec.FleetProject` | 13 modules (local modules read from the `import` lines: `Charter`, `PoolRowsRead`, `Requeue`, `QueueCli`, `BlockDigest`, `SortCore`, `FleetView`; `PoolRowsRead` also imports the vendored `VbmDispatcher.Pool`, not followed) | `Lean.Data.Json`, `Std.Data.String.ToNat` | culprit |
| `LungSpec.FleetViewRun` | 109 modules (adds `QueueConn`, `WorkRun`, `ServeRun`, ...) | also `Std.Data.TreeMap.Raw.*` | not a candidate: it is the I/O program; the pure core is `FleetProject.viewOfLines` and `FleetViewRun.document` |

`import Lean.Data.Json` alone brings **463 toolchain modules** (404 `Init`, 39 `Std` and 20 `Lean`, among them `Lean.Syntax`, `Lean.Data.Name`, `Lean.Data.Format`, `Std.Internal.Parsec`, `Std.Data.TreeMap`/`HashMap`); the toolchain source of that closure is 8.1 MB. Lean's own C for all 541 modules of the fleet closure (`Lean.Data.Json` and `Std.Data.String.ToNat`) is 41 MB of C. `lung-queue` is 84,962,536 bytes and `lung-protected` 2,843,576 (`stat` on `.lake/build/bin`; the baselines are one file per binary, `scripts/scoreboard/<binary>.txt`: the item's `scripts/scoreboard-baseline.txt` no longer exists).

**Measured, the cost of the Json import in wasm** (`WasmSpike2.lean`: `BlockDigest.digest` over `ofLine`, the smallest module that imports it): the generated C of the 541 modules compiles for wasm32 (18 MB of objects before the linker drops the unused) and links to **1,364,124 bytes raw, 168,428 gzipped, but with 63 unresolved runtime imports** (`lean_string_*`, `lean_int_big_*`, `lean_float_*`, `lean_st_*ref*`, `lean_io_initializing`, `lean_name_eq`, ...): it is a LOWER BOUND and does not run. 18x the size of the prototype, still far below the 3 MB limit; the size is not the issue, the runtime and the proofs are.

**What replacing `Lean.Json` with `vbm-json` takes.** `vbm-json` (`LeanJson`: `Init` only, `Value` with numbers as lexemes, objects as ordered key lists, proved parser and printer, a wasm build of its own, `vendor/vbm-json/scripts/build_wasm.sh`) is already vendored and required in `lakefile.lean`. Not a rename:
* `FleetView` states its theorems over `Lean.Json` (its header says `Lean.Json` has no usable equality and uses `canon`, an own canonical form, to compare rows); it is the type of every row, of `Section`, `sameRow`, `canonN`, and the output `Json.mkObj`. `vbm-json`'s `Value` has `BEq` and derives no `DecidableEq`, numbers are lexemes (`Number`), not `JsonNumber` with mantissa and exponent, so `canonN` and the number code (`Json.num`, `getNat?`, `optNum`) are rewritten.
* Counts of the `Lean.Json` API in the closure: `FleetView` 40 mentions, `FleetProject` 46, `Charter` 28, `PoolRowsRead` 37, `BlockDigest` 44, `QueueCli` 15 (`getObjVal?`, `getNat?`, `Json.mkObj`, `Json.parse`, `toJson`, `Json.compress`). The reader surface is small (`getObjVal?`, `getNat?`, `getStr?`, `mkObj`, parse, print); a thin adapter module `LungSpec.JsonView` over `LeanJson.Value` with those names would let most call sites change by their `open`. The proofs that compute with `decide +kernel` over `Json` values (many `witness_*`) are the real cost: `LeanJson` values are plain inductives and decide-able to evaluate, which should make them easier, not harder.
* Not touched by the port: `Std.Data.String.ToNat` (`String.toNat?`, small; `Init` has `String.toNat?`, check before keeping the `Std` import).

## 2. The wasm build (step 2)

**Emscripten: not used, and not installable here.** The network is unreachable from this machine (`curl` gets no answer, `mise ls-remote emsdk` finds no versions), so no pinned emscripten could be installed and nothing global was. It is also not needed: `vbm-json` already compiles generated Lean C to wasm32 with the Lean toolchain's own `clang --target=wasm32` and `ld.lld -flavor wasm` (both ship in the Lean release tarball `mise.toml` already pins, `github:leanprover/lean4` 4.35.0), against its own freestanding runtime `vendor/vbm-json/runtime/rt.c`. Emscripten would add a libc and a JS glue file that a worker runtime does not want. So **no new pinned tool** is needed for this step.

**Does the Lean runtime build for wasm?** No, and it does not have to. `libleanrt` is C++ (`object.cpp`, `mpz.cpp`, threads, libuv, mimalloc: 35 objects, 1125 text symbols in `libleanrt.a`) and its sources are not in the tarball (`src/lean/runtime` holds only `uv`). The route that works is the **freestanding runtime shim** `vendor/vbm-json/runtime/rt.c` (334 lines, trusted: allocator, `lean_alloc_object`, the object deleter, `lean_nat_big_*` stubs that trap, `List.reverse`, `ByteArray` and `String.push` helpers) plus **`rt_extra.c` (41 lines, new)** for what `Flow` needs beyond it:
* `lean_apply_2` (closure of arity 2 with nothing fixed: the `Nat.ble` closure of `sortNat`), `lean_string_eq_cold`, `l_Nat_ble___boxed`, `l_List_reverseAux___redArg`, and a trapping `lean_nat_big_div`.
* **Four `Init` modules compiled from the toolchain's own source** with `lean -c` (`Init.Data.List.Sort.Impl`, `Init.Data.Repr`, `Init.Data.List.BasicAux`, `Init.GetElem`): `List.mergeSort`, `Nat.toDigits`, `List.getD`, `List.get?`. The linker finds each missing symbol one at a time (no `--allow-undefined`), so a symbol the build lacks is an error, never garbage.

The minimal set, then: the 4 generated C files of the view (`WasmSpike`, `Flow`, `Pace`, `SortCore`), 8 of `vbm-json` (`Value Policy Grammar Reference Print Parse Tape PrintBytes`), 4 `Init` modules, `shim.c` (51 lines: init once, copy in, call, copy out, export `view`, `alloc`, `dealloc`), `rt_extra.c` and `rt.c`. The module **has no imports** (`WebAssembly.Module.imports` is `[]`).

Entry: `view(inputPtr, inputLen) -> outputPtr`: the output is a little-endian u32 length followed by the UTF-8 bytes, valid until the next call. `WasmSpike.view` is `@[export wasm_spike_view]` in Lean: `parseFast` → proved `LungSpec.Flow.forecast`/`quantile`/`sortNat` → `printBytes`; a refusal is `{"refused":"syntax|depth|shape"}`.
Build: `docs/studies/wasm-spike/build.sh OUT` (8.7 s on 9 cores with the generated C present; **byte-reproducible**: two builds are identical with `--strip-all`, sha256 `3dae0994...`). It also builds the native reference from the SAME generated C and `shim.c` against the toolchain's real runtime (`libleanrt`, 4,752,920 bytes, `view-native`).

## 3. Byte-for-byte against the native binary (step 3)

`vectors/` holds 30 fixed inputs (`names.txt`): empty; whitespace only; not JSON; truncated; trailing bytes; invalid UTF-8; arrays and null at the top; an empty object; a missing field; a float, a negative, an exponent and a string where a whole number is wanted; a history that is not an array or holds a string; nesting 600 deep (the `depth` refusal); the four forecast shapes (nothing remaining, no capacity, no history, an interval); one element; duplicates; key order and spaces; duplicate keys; numbers above 2^32, 2^31 and 2^63; a non-ASCII key; a 2000-element history (7,843 bytes).

`node compare.mjs view.wasm view-native vectors` runs each input through the native process and the wasm and compares the bytes:

```
vectors=30 same=27 DIFF=0 TRAP=3 fresh-instance-equal=27/27
```

* **27 same, 0 different.** The 17 refused or malformed inputs (the empty one among them) and the 10 answers: byte-identical.
* **3 TRAP** (`25 big numbers`, `26 beyond 2^31 history`, `27 beyond 2^63`): wasm32's `LEAN_MAX_SMALL_NAT` is 2^31-1 (2^63-1 natively), a larger `Nat` is a bignum and `rt.c` links none, so `lean_nat_big_*` executes `unreachable`. It is a refusal by crash, not a wrong value, but **it is not equal** and the instance must be discarded after it. This is the single real divergence found.
* The same 30 inputs through Node 26.12.0 (`run.mjs`), Deno 2.9.8 (`run.mjs`) and a Deno module Worker (`worker.mjs`: a V8 isolate that compiles from bytes it is sent) give **identical output** (`cmp` of the three listings: equal).
* **Not measured: the browser** (none installed; the same V8 engine and the same module with no imports, so it is expected to behave like Node and the Worker, but nobody ran it) **and the worker simulator** (`workerd`/`miniflare` are not installed and the network is unreachable; the Deno Worker is a stand-in, not the product's runtime). Both are the first thing to run once a pinned tool exists (section 5).

## 4. Size, speed, memory, determinism (step 4)

| | measured |
|---|---|
| wasm raw | **74,217 bytes** (78,337 before `--strip-all`) |
| wasm gzip -9 / zlib -9 | **15,551 / 15,529 bytes** (0.15% of the paid 10 MB, 0.5% of the free 3 MB) |
| the Json-importing module (lower bound, does not link) | 1,364,124 raw / 168,428 gzip |
| native `view-native` | 4,752,920 bytes (the same C, the toolchain's static runtime); `lung-queue` 84,962,536; `lung-protected` 2,843,576 |
| instantiate | 0.5 to 2.5 ms (Node, 5 runs, warm file cache) |
| first call (runs the module initialisers) | 0.7 to 1.2 ms |
| per call, small input (about 70 bytes) | 0.006 ms |
| per call, 7,843-byte input, 2000-number history sorted | 1.65 ms (30 µs per KB: parse, `mergeSort`, print) |
| native process, same inputs | 2.1 ms (small) and 3.3 ms (large) wall, MOSTLY exec and runtime start; not a like for like with the in-process call |
| peak memory, wasm | **1,114,112 bytes at instantiation (17 pages, of which 1 MiB is the declared stack), 1,507,328 after the large call, constant over 2000 small calls** (no leak; the linear memory only grows) |
| peak memory, native | 11.7 MB resident (largest of 40 runs) |

**Does anything non-deterministic leak in?** Nothing observed, nothing possible by construction: the module has **no imports**, so no clock, no random source and no I/O can reach it. Checked: (a) the 27 outputs are equal between a long-lived instance and a fresh instance each; (b) the same inputs in forward order, in reverse order and three times over give the same bytes; (c) two builds give the same bytes. Address order: `Flow` and `vbm-json` use lists, arrays and strings only (no hash map, no pointer-keyed order), and nothing here prints a pointer. NOT proved: that the C runtime shims are the verified functions' semantics (they are trusted code, `rt.c` has its own ledger in `vendor/vbm-json/docs/trust-ledger.md`; `rt_extra.c` adds 4 more entries to review).

## 5. What blocks each next step, in order, with an estimate in landings (step 5)

A "landing" is one small change through `land-direct` (about 150 lines of production code).

1. **The runtime: bignum (about 3 landings).** `Nat` above 2^31-1 traps. Every money amount in the view is `spentPico` (pico-dollars: one dollar is 10^12), so the fleet view needs it, not as a corner case. Options, cheapest first: (a) a wasm32 `lean_nat_big_*` over a tiny limb-array in `rt.c` (add, sub, mul, div, mod, compare, `of_uint64`, `to_string`: about 300 lines trusted C, with a differential test against the native runtime over generated pairs, which is the shared-vectors idea of step 4); (b) compile for wasm64 (`--target=wasm64`, 2^63 small nats like the native build; V8 supports memory64 behind a flag in some runtimes only, and Cloudflare's does not: rejected); (c) keep the spec to `UInt64` amounts (a spec change, no). Recommended (a). Lands in `vendor/vbm-json/runtime` upstream first (the family's `vbm-rt` shim: this is the general part, `incubating: candidate vbm-rt`), then vendored.
2. **The JSON dependency (about 8 to 12 landings, the largest block).** Land a `LungSpec.JsonView` adapter over `LeanJson.Value` first, unwired (the spec-first rule); move `FleetView`, `Charter`, `PoolRowsRead`, `BlockDigest`, `QueueCli`, `Requeue`, `FleetProject` one module per landing, each with its witnesses re-proved (`decide +kernel`); only then rewire `impl/` (`lung-queue`, `lung-check`) and delete `Lean.Json` from the closure. `Lean.Data.Json` stays in the product for `impl/` (provider conventions, `vbm-llm`): the wasm needs only the PURE closure free of it, which the gate `scripts/ClosureGate.lean` can state ("the closure of `FleetProject.viewOfLines` imports `Init` and `LeanJson` only"). The risk: 1,678 lines of `FleetProject` with its theorems on `Json` equality; estimate by the mention counts above, not by reading each proof.
3. **The build in Tier 1 (about 2 landings).** `build.sh` runs in 8.7 s given the generated C; the C is already produced by `lake build`. Add it as one phase of `scripts/tier1.sh` (protected: the OWNER changes it by hand, so one landing is a hand edit by the owner; the other is the script). A new phase must not run for a change that cannot affect it. It can be affected by: `spec/LungSpec/` modules in the view closure (13 for `FleetProject`, 3 for `Flow`), `vendor/vbm-json/**` and `vendor/vbm-simd/**` (not simd: the wasm links the scalar parser only), `lean-toolchain` and `mise.toml` (the toolchain's `Init` C and `clang`), and `docs/studies/wasm-spike/` or its successor directory. It must NOT run for `impl/`, `substrate/`, `pool/`, `scripts/` other than itself, `docs/` other than the above, or any other `spec/` module. `scripts/lean-affects.sh` already computes "does a change reach a module" from the imports: reuse its closure answer, add no list of paths (it would be a heuristic of ours). Pin a worker-runtime simulator (workerd, `mise registry` has it as `github:cloudflare/workerd`) in the same landing, because the byte-equality of step 3 must run in Tier 1, not by hand.
4. **Conformance vectors shared by native and wasm (about 3 landings).** Today the vectors are 30 inputs and the native binary is the oracle: that is a test of two builds of one C, not of the spec. The family answer is `vbm-json`'s: Lean generates the vectors from the REFERENCE, never from the fast code (`vectors/`, format `vbm-json-vectors-1`), and every binding runs all of them. Do the same: the Lean spec (`viewOfLines` on a generated row set, with the unreadable-row refusals of `FleetProject`) writes `input`/`expected` pairs once; native `lung-queue` and the wasm both must equal them; the existing golden of `scripts/test_fleet_view.sh` is the first row. Needs the fleet view over bytes (an `ofLines` entry in `FleetProject`: the program `FleetViewRun` already splits the work this way, `run` only reads files, the clock and the store).
5. **Wiring (about 3 landings)**: a thin JS loader per host (it only copies bytes: `run.mjs` is 28 lines), the gateway and console calling `view`, the local fleet unchanged (`lung-queue fleet-view` calls the same Lean). Behind a flag defaulting off.

Total: about 17 to 21 landings to the fleet view, of which the JSON port is more than half. The health report: if it is `LungSpec.Health` as it stands (imports `Init` only), it is 3 to 4 landings (an input and an output codec over `LeanJson`, an `@[export]` entry, vectors, the Tier 1 phase), no JSON port. NOT measured: the repository has no health report entry point and no document says what its input is (`grep` finds `Health.lean`, `StewardPlan.lean` and `Watchdog.lean` only); and `Health.lean` has `Repr` and `DecidableEq` instances that pull `Lean.Syntax` and `Std.Format` in when everything is exported (74 unresolved imports in a trial link with `--export-all`), so the "Init only" claim holds for the imports and needs one check on the linked closure.

## 6. Go or no-go, with the numbers

* **Fleet view: NO-GO now, GO as a plan.** Not for size (the prototype is 74 KB raw / 15.5 KB gzipped; the Json-importing lower bound 1.36 MB / 168 KB, both far inside 3 MB free) and not for speed (0.006 to 1.7 ms a call). It is no-go because (a) the closure is 13 modules over `Lean.Data.Json` and the proofs state rows as `Lean.Json`, (b) amounts need the bignum the freestanding runtime lacks (3 of 30 vectors trap), (c) there is no pinned worker simulator or browser to run the equality in. Order: bignum, then the JSON port, then Tier 1.
* **Health report: GO on the numbers that were measured (no Json, `Init` only), NOT built.** Needs an entry point and a codec first.
* **The one-definition idea itself holds:** the SAME generated C of a proved function answers the same bytes natively and in a V8 isolate, with no imports, reproducibly, in 15.5 KB.

## 7. What I doubt and did not check

* That the worker runtime and the browser behave like Node, Deno and a Deno Worker (not run; `workerd` is not installed).
* That the fleet view's 109-module `FleetViewRun` closure, as opposed to its pure core, can be cut at `viewOfLines` without a hidden import (read from the `import` lines only; nothing was compiled for it).
* The effect of the toolchain's `Std.Data.String.ToNat` import (small; not linked).
* That `-O2` clang output and the toolchain's `-O3` native C give the same answer on every input: only the 27 vectors say so.
* That the Nat limit of 2^31-1 on wasm32 is the only size divergence: `UInt64`/`USize` arithmetic, `Float` (the Json closure calls `lean_float_of_bits`) and `String` functions the runtime lacks (`lean_string_utf8_*`, `lean_string_append`) were not exercised.
* That the numbers (timings) are stable: single machine, Node 26.12.0, 5 to 2000 repetitions, no isolation.

## Files

`WasmSpike.lean` (the view over `Flow` and `vbm-json`), `WasmSpike2.lean` (the Json-importing probe, not run), `shim.c`, `rt_extra.c`, `build.sh`, `run.mjs` (the loader, 28 lines), `compare.mjs`, `worker.mjs`, `vectors/` (30 inputs and `names.txt`). All scratch; none is imported by the product or run by Tier 1.
