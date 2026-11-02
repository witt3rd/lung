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
- `impl/`  — Lean implementations. Agents merge freely if gates pass.
- `substrate/` — the C23 execution substrate (HTTP/TLS client, durable journal): trusted and unverified, so it is on the trust boundary (`docs/trust-boundary.md`) and read-only to agents.
- `docs/`  — decisions (`docs/decisions/`), trust-boundary ledger.
- `scripts/` — gate scripts (tier1, tier2, audit).

## Status
Spec, proofs, runtime and a real-model driver exist for the agent loop (budget, retry, cancel, steer/follow-up,
compaction by handoff or summary with a verbatim tail), tools (total dispatch, paging, doom-loop guard, effect
typing), the journal (hash-chained, replayable, crash-recoverable), and a supervising steward. Fleet coordination
(mandate, leases, grants, continuation ladder, provider failover) is specified and proved but not yet wired.
`docs/plan.md` is the ledger of what is done and what is left; `docs/studies/loop-coverage.md` compares against
five other harnesses.

## Gates
- `scripts/tier1.sh`: forbidden-construct grep, full build, offline self-tests, 20,000-agent smoke.
- `scripts/tier2.sh`: Tier 1 + `leanchecker --fresh` + axiom gate + external kernel (nanoda) + C symbol gate.

## Try it
`doppler run -p fleet -c dev_work -- mise exec -- .lake/build/bin/lung-agent "prompt"`

`lung-agent` is the interpreter over the proved machine (decision 0007): one agent core, a role is a profile (`LUNG_ROLE=chief|steward`, else a solo coder with the `python` tool). Default model: `claude-sonnet-5.5` via Copilot, else `deepseek/deepseek-v4.1-flash-1017` via OpenRouter. Knobs: `LUNG_PROVIDER=github-copilot` (after `lung-agent auth login` or `auth import-pi`), `LUNG_MODEL[_CHIEF|_STEWARD|_CREW|_VALIDATOR]`, `LUNG_WORKDIR`, `LUNG_VERIFY` / `LUNG_REQUIRE_PATTERN` / `LUNG_REQUIRE_CHANGE` / `LUNG_VERIFY_ROUNDS` (the finish gate), `LUNG_INBOX` (steering), `LUNG_BUDGET`, `LUNG_JOURNAL`. Subcommands: `models`, `limits`, `verify-journal FILE`, `--recover FILE`, `resolve KEY "answer"`, `grant PROJECT REQUEST merge`, `auth`, `--selftest`. `lung-sim` runs the scale and fleet simulations of the verified runtime (`--swarm N ROUNDS`, `--watchdog N`, `--ingress N`, `--speculate N`, `--fleet N PROMPT`).

`scripts/task` runs lung's own agent on a task in a Worktrunk worktree; see `docs/worktrees.md`.

Fleet: `LUNG_ROLE=steward` starts a steward that delegates tasks to crew (`scripts/task`), has them judged by a read-only
validator (`scripts/validate`), and lands them only with the principal's token (`lung-agent grant PROJECT REQUEST merge`);
see `docs/decisions/0005-fleet-model.md`.
