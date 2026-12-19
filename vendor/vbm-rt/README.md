# vbm-rt
vbm-rt: the freestanding runtime shim of the VBM family (allocator, `mem*` replacements, Lean runtime stubs; WebAssembly and native) and the ABI description tools (C header generator and ABI consistency checker); vendored by pinned signed tag.

## Contents
- `scripts/rt/runtime/rt.c` and `scripts/rt/runtime/include/`: freestanding C/WASM runtime shim (`-ffreestanding -nostdlib -nostdlibinc`), parameterised via `VBM_RT_SYM(name)` (default `vbm_rt_<name>`) and `VBM_RT_ARENA_BYTES`.
- `scripts/abi/gen_header.py`: generates a freestanding + hosted C header from a `*.abi.json` description (`--out`, `--check`).
- `scripts/abi/check_abi.py`: verifies that a C header and its `*.abi.json` agree (`--selftest` verifies negative mutants fail).

## Extract a component

After Lake emits C, source `scripts/rt/extract.sh` from the consumer root. Declare `name`, `exports`, extra `wasm_exports` and `sources()` listing generated units and any required ABI/runtime adapters. Call `extract native OUTDIR` or `extract wasm OUT.wasm`. See the JSON and SSE native scripts for complete manifests. The helper compiles C23 against the common freestanding headers, keeps the selected roots and rejects unresolved native symbols. Consumers test initialization, ABI and behavior; symbol closure alone establishes none of those.

For a scalar leaf with no runtime or initialization requirements, the same mechanism works without a shim. For example, set `GENERATED_C` to the emitted C file and `ENTRY` to the symbol to keep:

```bash
. "$VBM_RT/scripts/rt/extract.sh"
name=control
exports=("$ENTRY")
wasm_exports=()
sources() { object "$GENERATED_C"; }
extract native out
extract wasm out/control.wasm
```

The generated symbol is toolchain-specific, not a stable public ABI.

## Tests
- `tests/test_mem.sh`: byte-for-byte `memcpy`, `memmove`, `memset`, `memcmp` against libc.
- `tests/test_rt.sh`: freestanding native + `wasm32` zero-warning builds and allocator/Lean object lifecycle smoke check.
- `tests/test_abi.sh`: header generation, `--check` drift detection, freestanding/hosted C compile, and `check_abi.py --selftest` against `vbm-sse` and `vbm-json`.
