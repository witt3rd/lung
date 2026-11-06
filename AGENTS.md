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
**Topology B, decided** (`docs/decisions/0012-land-direct.md`): lung has NO pull requests; commits land direct to main through `scripts/land-direct`, which takes no lock (`docs/decisions/0020-lander-without-lock.md`). Topology A (ephemeral branch + one serial PR lander, and the landing Action) is retired and deleted.

## Landing: trunk-based, zero human (docs/worker-brief.md is the short form pasted into worker briefs)
There is no human reviewer: the gates are the reviewer, and `main` must be green at every commit. Mechanical rules, in the order you meet them:
- **Worktree.** Every change is made in a worktree made by `scripts/wt switch -c agent/<task-id>` (never raw `git worktree add`; docs/worktrees.md). The primary clone stays on `main` and is never edited. Start from a fresh `git fetch origin && git rebase origin/main`.
- **Size and time.** Diff ≤150 lines of production code, TTL 45 min without a passing build; over either: stop and write a decomposition plan, then land the pieces in order (a bigger diff needs a `Diff-Budget:` waiver trailer) (coming).
- **One lander.** You commit locally and land with `scripts/land-direct`; never open a PR, never push a branch. It takes no lock: any number of landers run at once, each in its own scratch directory, and git's refusal of a push that is not a fast-forward is the arbiter (rebase onto origin/main, `--write` regeneration, baseline-monotone and gate-diff, Tier 1 on the rebased combination, then a plain fast-forward push to `main`; exit 11 = your rebase conflicts: resolve it in your worktree and run it again; 17 = main moved faster than the lander could validate, nothing landed: run it again). Never merge anything yourself, never `scripts/wt merge` (docs/worktrees.md), never push to `main` yourself, never force-push it. `scripts/land-direct --hold "<reason>" --owner <name> --for <duration>` writes the marker that stops a landing (a named owner and an expiry), also one in flight; `--release` lifts it.
- **Trailers** (Conventional Commits `type(scope): summary`): `Task-ID:`, `Agent-Run:`, `Feature-Flag:`. The lander adds `Base-Certificate: <sha256>` to the squash commit: a certificate (`scripts/certify.py`) (coming) binds a Tier 1 pass to a base, a diff hash and the files touched; a certified PR whose delta on main cannot touch it lands without a second Tier 1. A certificate is never edited by hand.
- **Tier 1** (`scripts/tier1.sh`, the script CI runs; target <60 s, today ~2.5 min: what you add must pay for its seconds) before you push; zero warnings, no forbidden construct. **Tier 2** (`scripts/tier2.sh`: leanchecker, axiom gate, nanoda) runs on main after the merge; it does not re-run Tier 1.
- **Red and freeze.** Main is red when the Tier 1 job of a push to it failed. Red does not stop landing: `scripts/land-direct` reads no CI, and a Tier 1 that fails only with failures the bare base also has lands (inherited red); a landing must not add a failure. A Tier 2 failure on main makes `scripts/tier2-watchdog.sh` revert the failing commit (`scripts/tier2-revert.sh`). Never hotfix on main: pull the revert, reproduce in a new worktree, resubmit. A Tier 2 failure that also fails on the parent is infrastructure red: an issue, no revert. Landing stops only by the captain's explicit hold or freeze: a named owner and an expiry (`scripts/land-direct --hold`).
- **Features.** New behaviour is behind a flag defaulting OFF. Branch by abstraction is lung's order: the **spec PR lands first**, as an unwired module (proved, imported by no `impl/`), then a wiring PR switches `impl/` to it. Expand-and-contract for any interface or schema: add beside the old, migrate callers in small PRs, delete only at zero references.
- **Determinism.** Sort every listing: `LC_ALL=C sort`, `export LC_ALL=C` in every script, no readdir or glob order (`scripts/lint-determinism.sh` fails Tier 1). The same input gives the same bytes on every box.
- **Conflict.** Rebase onto `origin/main`; for a generated file (`scripts/generated-paths.txt`: baselines, `docs/proof-ledger.md`) take main's and regenerate with `scripts/regen-baselines.sh` (the gates' own `--write`); never hand-merge one and never hand-edit a baseline (`scripts/baseline-monotone.py`: no baseline worse than on main unless `scripts/baseline-approvals.txt` on main already allows it). Any other conflict: you resolve it in your worktree.
- **Escalation.** Decide everything reversible yourself and log it. Only an irreversible or high-consequence matter goes up (deleting data or history, spending past the caps, secrets, anything outside this repo and its branches); say so in one line and stop.

## Live model calls cost money: rules for anything that spawns agents
- Processes: signal only a pid you started yourself in the same command; never `pkill -f` or `killall` with a pattern (the session guard refuses it, and an orphan's parent is the user manager); never poll in a background loop.
- Never test a component that **starts agents** (stewards, crews, schedulers) against a live paid model without hard caps in
  place and a watcher: `LUNG_MAX_TASKS`, the fleet depth guard, the call breaker (`LUNG_CALLS_PER_HOUR`, default 300, machine-wide),
  and a short `timeout`. Test orchestration with caps of 1-3 first.
- Check a build succeeded (`&&`, not `;`) before running what it built, and read the first minute of output, not the last.
- A guard that exists only as a theorem does not count until the runtime enforces it at the process boundary and Tier 1 checks it.

## Three invariants (docs/decisions/0006-one-core.md, 0007)
1. **Lean and formal verification are at the core of everything.** Behaviour lands as a spec and proofs first; driver code is for I/O, not policy.
2. **One agent core.** There are no distinct kinds of agent: every agent has the full capability set (context management, parallel tool calling, long-term memory, inbox and queues, journals, recovery, quotas and limits). A role is a **profile** (data), never a code path. **No new role-specific code in the driver.**

3. **Everything outside the core is a port** (docs/decisions/0007-system-proof-architecture.md §11): a contract in the spec, at least one implementation, a conformance suite; theorems are generic over every compliant implementation; the core names no concrete backend (journal, model provider, tool executor, memory, transport, signer, credentials, ...).

## Defensive coding
- Every commit builds with zero warnings and passes Tier 1. New behaviour behind a feature flag defaulting off (see Landing).

## Verification gates (VBMA replaces tests with proofs)
- **Priorities** (`~/donald-azkg/lean4c.md` §0): verified by construction first, footprint and speed second, never at the cost of the first. Every executable definition is **specified** (a Lean definition with theorems, or derived from one) or a **boundary** (I/O only, named, with a written contract and a conformance suite); there is no third class. **A boundary never decides**: if a different correct implementation could change what the system does, it is deciding and belongs in `spec/`. Relabeling is not verification.
- **Specified share** is a gate: the closure gate (`scripts/ClosureGate.lean`, in Tier 1) prints it on every run and it may only rise; handler mass, unverified modules and trust-ledger entries (`docs/trust-ledger.md`) may only fall. The deciding-code detector (the G2 classifier: boundary vs plumbing vs deciding) is coming; until then judge it yourself and put deciding code in the spec.
- **Tier 1 (pre-land):** `lake build` incremental, zero warnings, spec-lock + axiom scan, and every quick ratchet: symbol gate, generated-C gate, closure gate incl. handler mass, ledger gate, baseline-monotone, the determinism lint.
- **Tier 2 (post-merge):** the slow checks only: `leanchecker --fresh`, axiom gate, nanoda, then hardware telemetry (`perf`) on bare-metal. No ASan/TSan/soak tests: proofs replace them.

## The spec lock (most important rule)
- `spec/` and the FFI trust boundary (`@[extern]` decls, `docs/trust-boundary.md`) are the governance surface, with the gates and baselines in `scripts/protected-paths.txt`.
  There is no owner to approve: a change to them lands through `scripts/land-direct` under the mechanical gates (`scripts/protected-set.sh` names what is touched, every gate passes, every baseline moves only in its improving direction: `scripts/gate-diff-improving.sh`), as its own commit. An implementation agent never edits `spec/` or a gate to make a proof pass, and never mixes such a change into an implementation PR.
- Forbidden anywhere without a spec-level change: `sorry`, `admit`, new `axiom`, `unsafe`,
  `[implemented_by]`/`[csimp]` without an equivalence proof.
- Spec PRs are reviewed by the council on the **spec diff only**: Soundness Auditor (vacuity, axioms),
  Intent Alignment (blind back-translation), Adversarial Spec-Fuzzer (liveness gaps), Substrate Reviewer (lowering/FBIP).
- A proof is hard? Decompose the task; never weaken the statement.

## Context is golden
Context window economy and prompt-cache coherence are first-class goals alongside safety, correctness and efficiency (`docs/decisions/0002-context-economy.md`): every request extends the previous one byte for byte; tool results are bounded at admission and immutable afterwards; full content lives out of line.

## Layout
`spec/` locked specs · `impl/` Lean · `substrate/` C23 (the trusted, unverified part) · `docs/` decisions, trust boundary · `scripts/` gates.
