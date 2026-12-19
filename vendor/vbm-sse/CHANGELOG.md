# Changelog

## 0.2.0

- Target Lean 4.37.0 and use the sibling `vbm-simd` package rather than a nested vendor copy. Consumers must install the matching dependency alongside this library.
- Update closure analysis for the new toolchain and account for the pinned SIMD dependency in verification.
