# lung

**A verified bare-metal agent harness.** Lean 4 proof/control plane, C23
execution substrate; the agent loop, context, tool calling, error handling and
fleet coordination are verified. Built to run thousands of concurrent
(mostly LLM-waiting) agents with rock-solid uptime and small per-agent memory.
Successor in spirit to `rung` (agent first, no macro formalism). Developed by
autonomous agents under trunk-based development. See `docs/decisions/0001-direction.md`.

Method notes: the architecture and its verification rules are
`docs/decisions/0007-system-proof-architecture.md` (direction: `docs/decisions/0001-direction.md`), the landing and
CI model `docs/decisions/0012-land-direct.md` with `docs/worker-brief.md`, and the running state of the work
`docs/HANDOFF.md`. The agent model (every agent an ephemeral instance on any host; an identity is a name for a memory; durable means memory and record, never a process): `docs/decisions/0028-agent-identity-and-memory.md`.

## Layout
- `spec/`  — Lean 4 specification: state spaces, invariants, theorems.
- `impl/`  — Lean implementations. Agents merge freely if gates pass.
- `substrate/` — the C23 execution substrate (HTTP/TLS client, durable journal): trusted and unverified, so it is on the trust boundary (`docs/trust-boundary.md`).
- `docs/`  — decisions (`docs/decisions/`), trust-boundary ledger.
- `scripts/` — gate scripts (tier1).

## Status
Spec, proofs, runtime and a real-model driver exist for the agent loop (budget, retry, cancel, steer/follow-up,
compaction by handoff or summary with a verbatim tail), tools (total dispatch, paging, doom-loop guard, effect
typing), the journal (hash-chained, replayable, crash-recoverable), and a supervising steward. Wired today: the solo,
steward and chief profiles, the chief's standing queue (`scripts/chief-run`, `docs/queue.md`), crew (`scripts/task`)
and its read-only validator (`scripts/validate`), the steward's fleet verbs running on the spec's transitions
(`impl/Lung/Fleet.lean`, `impl/Lung/Chief.lean`). Only specified, not yet wired: leases, the continuation ladder, the
mandate, provider failover (their `spec/` modules still say so).
`docs/plan.md` is the ledger of what is done and what is left; `docs/studies/loop-coverage.md` compares against
five other harnesses.

## Gates
- `scripts/tier1.sh` (pre-land): forbidden constructs, pinned libraries, the full build with zero warnings, the C
  substrate symbol gate, the trust ledger, the offline self-tests and smoke runs (20,000 agents, watchdog, ingress,
  depth guards), and every `scripts/test_*.sh`; the ratchets (generated C, closure — specified share and handler mass —
  footprint, in-place updates, obligation ledger) are measured and printed, never gated. A crew's own finishing gate is
  the cheaper, diff-selected `scripts/gate-finish.py`, not Tier 1.
  over `LungSpec` and `Lung`, the axiom gate, the external kernel (nanoda), the mock `e2e` acceptance run, and the pool
  conformance legs (where the host enables them).

## Try it
`doppler run -p fleet -c dev_work -- mise exec -- .lake/build/bin/lung-agent "prompt"`

`lung-agent` is the interpreter over the proved machine (decision 0007): one agent core, a role is a profile (`LUNG_ROLE=chief|steward`, else a solo coder with the `python` tool). Default model: `claude-sonnet-5.5` via Copilot, else `deepseek/deepseek-v4.1-flash-1017` via OpenRouter. Knobs: `LUNG_PROVIDER=github-copilot` (after `lung-agent auth login` or `auth import-pi`), `LUNG_MODEL[_CHIEF|_STEWARD|_CREW|_VALIDATOR]`, `LUNG_WORKDIR`, `LUNG_VERIFY` / `LUNG_REQUIRE_PATTERN` / `LUNG_REQUIRE_CHANGE` / `LUNG_VERIFY_ROUNDS` (the finish gate), `LUNG_INBOX` (steering), `LUNG_BUDGET`, `LUNG_JOURNAL`. Subcommands: `models`, `limits`, `verify-journal FILE`, `--recover FILE`, `resolve KEY "answer"`, `grant PROJECT REQUEST merge`, `auth`, `--selftest`. `lung-sim` runs the scale and fleet simulations of the verified runtime (`--swarm N ROUNDS`, `--watchdog N`, `--ingress N`, `--speculate N`, `--fleet N PROMPT`).

`scripts/task` runs lung's own agent on a task in a Worktrunk worktree; see `docs/worktrees.md`.

Fleet: `LUNG_ROLE=steward` starts a steward that delegates tasks to crew (`scripts/task`), has them judged by a read-only
validator (`scripts/validate`), and lands them only with the principal's token (`lung-agent grant PROJECT REQUEST merge`);
see `docs/decisions/0005-fleet-model.md`.
