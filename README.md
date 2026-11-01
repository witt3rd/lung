# lung

**A verified bare-metal agent harness.** Lean 4 proof/control plane, C23
execution substrate; the agent loop, context, tool calling, error handling and
fleet coordination are verified. Built to run thousands of concurrent
(mostly LLM-waiting) agents with rock-solid uptime and small per-agent memory.
Successor in spirit to `rung` (agent first, no macro formalism). Developed by
autonomous agents under trunk-based development. See `docs/decisions/0001-direction.md`.

Method notes (azkg): `~/donald-azkg/lean4c.md` (architecture),
`lean4c-sdlc.md` (review/CI), `trunk-based-dev.md` (integration).

## Layout
- `spec/`  — Lean 4 specification: state spaces, invariants, theorems. **Locked**: governance surface.
- `impl/`  — Lean implementations and C23 substrate (`impl/c/`). Agents merge freely if gates pass.
- `docs/`  — decisions (`docs/decisions/`), trust-boundary ledger.
- `scripts/` — gate scripts (tier1, tier2, audit).
