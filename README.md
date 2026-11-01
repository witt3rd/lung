# lung

A Verified Bare-Metal Architecture (VBMA) project: Lean 4 proof/control plane,
C23 execution substrate. Developed by autonomous agents under trunk-based
development.

Method notes (azkg): `~/donald-azkg/lean4c.md` (architecture),
`lean4c-sdlc.md` (review/CI), `trunk-based-dev.md` (integration).

## Layout
- `spec/`  — Lean 4 specification: state spaces, invariants, theorems. **Locked**: governance surface.
- `impl/`  — Lean implementations and C23 substrate (`impl/c/`). Agents merge freely if gates pass.
- `docs/`  — decisions (`docs/decisions/`), trust-boundary ledger.
- `scripts/` — gate scripts (tier1, tier2, audit).
