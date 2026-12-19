# Changelog

## 0.3.0

- Use sibling `vbm-rt` for freestanding native and WASM builds, retaining SSE export names and the optimized byte-copy path.

## 0.2.0

- Target Lean 4.37.0 and use the sibling `vbm-simd` package rather than a nested vendor copy. Consumers must install the matching dependency alongside this library.
- Update closure analysis for the new toolchain and account for the pinned SIMD dependency in verification.
