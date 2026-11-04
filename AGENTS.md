# AGENTS.md — lung

Lean 4 + C23 **verified bare-metal agent harness** (VBMA). Agent-built, no human code review.
Direction and scope: `docs/decisions/0001-direction.md` (read first).
Architecture: `~/donald-azkg/lean4c.md`. Review/CI model: `~/donald-azkg/lean4c-sdlc.md`.
Integration: `~/donald-azkg/trunk-based-dev.md`. This file is the operative summary.

## Status
Greenfield. Toolchain: Lean 4.35.0 pinned in `mise.toml` (release tarball via mise; no elan) and `lean-toolchain`. Run gates with `mise exec -- scripts/tier1.sh`. Build is `lakefile.lean` (C23 substrate in `substrate/http.c`: HTTP/1.1 over TLS via the toolchain's static OpenSSL; see `docs/trust-boundary.md`).
First call: `doppler run -p fleet -c dev_work -- mise exec -- lake build lung-agent && LUNG_MODEL='~deepseek/deepseek-v4-flash-latest' doppler run -p fleet -c dev_work -- mise exec -- .lake/build/bin/lung-agent "prompt"`.
Done: toolchain, `lakefile.toml`, Tier 1 gate (`scripts/tier1.sh`). Next (0001 staging): walking-skeleton stub agent with bytes/agent measurement, then the loop spec.

## Topology
**Topology A** (ephemeral branch + merge queue) until throughput exceeds ~60 commits/day
and the queue becomes the bottleneck; then record a decision in `docs/decisions/` and move to B.
Until a remote exists, `main` is local: land by fast-forward only after Tier 1 passes.

## Workspace & branches
- **Every change is made in a worktree created by Worktrunk**, through `scripts/wt` (docs/worktrees.md): `scripts/wt switch -c agent/<task-id>`. The primary clone stays on `main` and is never edited directly. Land with `scripts/wt merge` (rebase, Tier 1 as the `pre-merge` gate, merge, remove the worktree; Tier 2 runs after on main).
- Rebase on `origin/main` before landing. Never force-push `main`; ephemeral branches use `--force-with-lease`.
- TTL 45 min without a passing build: abort, decompose. Diff ≤150 lines of production code; larger → decomposition plan.
- Conventional Commits `type(scope): summary` with trailers `Task-ID:`, `Agent-Run:`, `Feature-Flag:`.

## Live model calls cost money: rules for anything that spawns agents
- Never test a component that **starts agents** (stewards, crews, schedulers) against a live paid model without hard caps in
  place and a watcher: `LUNG_MAX_TASKS`, the fleet depth guard, the call breaker (`LUNG_CALLS_PER_HOUR`, default 300, machine-wide),
  and a short `timeout`. Test orchestration with caps of 1-3 first.
- Check a build succeeded (`&&`, not `;`) before running what it built, and read the first minute of output, not the last.
- A guard that exists only as a theorem does not count until the runtime enforces it at the process boundary and Tier 1 checks it.

## Three invariants (docs/decisions/0006-one-core.md, 0007)
1. **Lean and formal verification are at the core of everything.** Behaviour lands as a spec and proofs first; driver code is for I/O, not policy.
2. **One agent core.** There are no distinct kinds of agent: every agent has the full capability set (context management, parallel tool calling, long-term memory, inbox and queues, journals, recovery, quotas and limits). A role is a **profile** (data), never a code path. **No new role-specific code in the driver.**

3. **Everything outside the core is a port** (docs/decisions/0007 §11): a contract in the spec, at least one implementation, a conformance suite; theorems are generic over every compliant implementation; the core names no concrete backend (journal, model provider, tool executor, memory, transport, signer, credentials, ...).

## Defensive coding
- Every commit builds with zero warnings and passes Tier 1.
- New behavior behind a feature flag defaulting off. Branch by abstraction; expand-and-contract for any schema/interface change.

## Verification gates (VBMA replaces tests with proofs)
- **Tier 1 (pre-land, ~2.5 min):** `lake build` incremental (.olean), zero warnings, spec-lock + axiom scan, and every quick ratchet: symbol gate
  (no unbounded libc symbol), generated-C gate, closure gate incl. handler mass, ledger gate.
- **Tier 2 (post-merge, <5m):** the slow checks only: `leanchecker --fresh`, axiom gate, nanoda, then hardware telemetry (`perf`) on bare-metal.
- No ASan/TSan/soak tests: proofs replace them. Tier 2 failure on main → revert (`scripts/tier2-revert.sh <sha>` opens the revert PR; the CI `watchdog` job runs it, scripts/tier2-watchdog.sh), then fix in a worktree.

## The spec lock (most important rule)
- `spec/` and the FFI trust boundary (`@[extern]` decls, `docs/trust-boundary.md`) are the governance surface.
  Changes need the captain's approval (CODEOWNERS); implementation agents must not edit them to make a proof pass.
- Forbidden anywhere without a spec-level change: `sorry`, `admit`, new `axiom`, `unsafe`,
  `[implemented_by]`/`[csimp]` without an equivalence proof.
- Spec PRs are reviewed by the council on the **spec diff only**: Soundness Auditor (vacuity, axioms),
  Intent Alignment (blind back-translation), Adversarial Spec-Fuzzer (liveness gaps), Substrate Reviewer (lowering/FBIP).
- A proof is hard? Decompose the task; never weaken the statement.

## Context is golden
Context window economy and prompt-cache coherence are first-class goals alongside safety, correctness and efficiency (`docs/decisions/0002-context-economy.md`): every request extends the previous one byte for byte; tool results are bounded at admission and immutable afterwards; full content lives out of line.

## Layout
`spec/` locked specs · `impl/` Lean · `substrate/` C23 (the trusted, unverified part) · `docs/` decisions, trust boundary · `scripts/` gates.
