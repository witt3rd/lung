# AGENTS.md — lung

Lean 4 + C23 **verified bare-metal agent harness** (VBMA). Agent-built, no human code review.
Direction and scope: `docs/decisions/0001-direction.md` (read first).
Architecture: `~/donald-azkg/lean4c.md`. Review/CI model: `~/donald-azkg/lean4c-sdlc.md`.
Integration: `~/donald-azkg/trunk-based-dev.md`. This file is the operative summary.

## Principles (read first: high-velocity trunk-based development)
- The product is `spec/`, `impl/` and `substrate/`: the Lean spec, its proofs, and the code they verify. Everything else is development machinery.
- Agents change the product and the machinery alike (scripts, pool, goldens, tests, docs). Only what decides whether a change may land is protected ("What is protected" below): an agent must not be able to switch off the check that judges it.
- **Code decides; a model judges; there is no third way.** CODE is deterministic: a function of typed data, specified and proved. JUDGMENT (did the change do what was asked? what did the agent mean? is this a secret?) is a model's: a decision model's typed answer through the Judge port (decision 0026), and a truth table in `spec/` turns it into the decision and fails closed. **No heuristics, anywhere**: no word lists, no regex or string-prefix matching on free text (an agent's report, a log, a diff), no guessing by shape, no numeric threshold standing in for understanding. A harness decision never comes from reading prose: it comes from typed data (a record in the journal, a field of a typed summary, an exit code) or from a judge's typed answer. **This holds in every language** (Lean, C, Python, shell): never a string match, a regular expression or a word list over text written for a reader, and never a parse of a human-readable log (the producer emits typed data and the log stays for people). Where text cannot be avoided, the judge model (Jev) interprets it into one of the conforming types, and an unreachable or undecodable judge fails closed. Carrying text (copying a report into a record) is fine; deciding on it is not. Reading a format with a grammar (JSON against its decoder, a path, git's plumbing) is parsing, not prose.
- Everything runs before the push, once, on the commit rebased onto main. Nothing runs after the push.
- Proofs, not tests. A test exists only for what Lean does not prove: the product binary at its process boundary. Never a test of the development tooling.
- A failure is a root-cause question, never a reason to add a check, gate, script or document. Nothing is added to the process without deleting something.
- The worker owns its change: when the lander refuses it, the worker fixes it and lands again until it converges.

## Status
Greenfield. Toolchain: Lean 4.35.0 pinned in `mise.toml` (release tarball via mise; no elan) and `lean-toolchain`. Run gates with `mise exec -- scripts/tier1.sh`. Build is `lakefile.lean` (C23 substrate in `substrate/http.c`: HTTP/1.1 over TLS via the toolchain's static OpenSSL; see `docs/trust-boundary.md`). The `vbm-*` Lean libraries lung composes (`vbm-simd`, `vbm-json`, `vbm-llm`, `vbm-journal`, `vbm-context`, `vbm-work`, `vbm-orchestrator`, `vbm-dispatcher`, plus `land-ledger` from `.land/tool/lean`) are vendored under `vendor/` at signed releases, locked in `.land/pins.lock`, mapped in `scripts/pin-roots.txt`, and required flat by path in `lakefile.lean` (decision `docs/decisions/0036-lung-takes-the-family.md`; never fetched at build time). `spec/` composes their specs/proofs and `impl/` binds their pure machines to I/O ports (`lung-agent`, `lung-orchestrate`, `lung-dispatch`, `lung-queue`, `lung-check`); see `README.md` ("Composition") and `lakefile.lean`.
Where the unverified mass is (handler and UNVERIFIED nodes by component, the carve-outs with their trust-ledger keys, and the plan-first rule for new behaviour): `docs/verified-map.md`.
First call: `doppler run -p fleet -c dev_work -- mise exec -- lake build lung-agent && LUNG_MODEL='~deepseek/deepseek-v4-flash-latest' doppler run -p fleet -c dev_work -- mise exec -- .lake/build/bin/lung-agent "prompt"`.

## Topology
**Topology B, decided** (`docs/decisions/0012-land-direct.md`): lung has NO pull requests; commits land direct to main through `scripts/land-direct`, which takes no lock (`docs/decisions/0020-lander-without-lock.md`). Topology A (ephemeral branch + one serial PR lander, and the landing Action) is retired and deleted.

## Landing: trunk-based, zero human (docs/worker-brief.md is the short form pasted into worker briefs)
> **Migrating (stage 1 done, 2026-11-10):** lung vendors vbm-land v0.9.0 in `.land/` (settings in `.land/land.conf`, read from main) and the pool lands lung items through `.land/land-direct`. `scripts/land-direct`, `protected-set.sh` and `protected-paths.txt` below are retired in stage 2.

There is no human reviewer: the gates are the reviewer, and `main` must be green at every commit. Mechanical rules, in the order you meet them:
- **Worktree.** Every change is made in a worktree made by `scripts/wt switch -c agent/<task-id>` (never raw `git worktree add`; docs/worktrees.md). The primary clone stays on `main` and is never edited. Start from a fresh `git fetch origin && git rebase origin/main`.
- **Size and time.** Keep a diff small (about 150 lines of production code) and a change quick to build; the lander prints the number and never refuses on it.
- **One lander.** You commit locally and land with `scripts/land-direct`; never open a PR, never push a branch. It takes no lock: any number of landers run at once, each in its own scratch directory, and git's refusal of a push that is not a fast-forward is the arbiter (rebase onto origin/main, the whole Tier 1 on the rebased combination, then a plain fast-forward push to `main`; exit 11 = your rebase conflicts: resolve it in your worktree and run it again; 17 = main moved faster than the lander could validate, nothing landed: run it again). Never merge anything yourself, never `scripts/wt merge` (docs/worktrees.md), never push to `main` yourself, never force-push it. `scripts/land-direct --hold "<reason>" --owner <name> --for <duration>` writes the marker that stops a landing (a named owner and an expiry), also one in flight; `--release` lifts it.
- **Commit messages**: no rule refuses a message, a subject, a trailer or a size; `Task-ID: <id>` names the work.
- **Tier 1** (`scripts/tier1.sh`, about 50 s) runs once, in the lander, on your commit rebased onto main: zero warnings, no forbidden construct.
- **Red main.** Nothing runs after the push. If main is ever red, whoever sees it reverts the offending commit with `git revert`; the author reproduces in a new worktree and lands a fix.
- **Features.** New behaviour is behind a flag defaulting OFF. Branch by abstraction is lung's order: the **spec change lands first**, as an unwired module (proved, imported by no `impl/`), then a wiring change switches `impl/` to it. Expand-and-contract for any interface or schema: add beside the old, migrate callers in small PRs, delete only at zero references.
- **Conflict.** Rebase onto `origin/main`; for a generated file (`scripts/generated-paths.txt`: baselines, `docs/proof-ledger.md`) the lander takes main's and regenerates the maps; never hand-merge one. Any other conflict: you resolve it in your worktree.
- **Escalation.** Decide everything reversible yourself and log it. Only an irreversible or high-consequence matter goes up (deleting data or history, spending past the caps, secrets, anything outside this repo and its branches); say so in one line and stop.

## Live model calls cost money: rules for anything that spawns agents
- Processes: signal only a pid you started yourself in the same command; never `pkill -f` or `killall` with a pattern (the session guard refuses it, and an orphan's parent is the user manager); never poll in a background loop.
- Never test a component that **starts agents** (stewards, crews, schedulers) against a live paid model without hard caps in
  place and a watcher: `LUNG_MAX_TASKS`, the fleet depth guard, the call breaker (`LUNG_CALLS_PER_HOUR`, default 300, machine-wide),
  and a short `timeout`. Test orchestration with caps of 1-3 first.
- Check a build succeeded (`&&`, not `;`) before running what it built, and read the first minute of output, not the last.
- A guard that exists only as a theorem does not count until the runtime enforces it at the process boundary and Tier 1 checks it.

## No caps, no limits of our own (docs/limits.md)
**Do not add a cap, limit, budget, timeout, page size, truncation or numeric default for what a model reads, produces or does**: not in `spec/`, `impl/`, the guest, `pool/`, a script or a profile. The model's own window is the ceiling and nothing is derived below it by a typed number. A result too big to show becomes a **pointer** (stored whole; the context shows an excerpt and a handle; `recall` reads it back), never a hole and never a refusal. The only limits that exist protect the machine or the money (a hung connection, a runaway process, a spend or call breaker); each is named in `docs/limits.md` with the harm it prevents. A change that adds a number says in its message which harm the number prevents; if there is none, delete the number. Measured cost of ignoring this: 40,000 tokens of working context and an 8 KB cut in the middle made an agent re-read one file 121 times, 247 model calls for a 94-line change.

## Three invariants (docs/decisions/0006-one-core.md, 0007)
1. **Lean and formal verification are at the core of everything.** Behaviour lands as a spec and proofs first; driver code is for I/O, not policy.
2. **One agent core.** There are no distinct kinds of agent: every agent has the full capability set (context management, parallel tool calling, long-term memory, inbox and queues, journals, recovery, quotas and limits). A role is a **profile** (data), never a code path. **No new role-specific code in the driver.** **Identity is not a kind** (`docs/decisions/0028-agent-identity-and-memory.md`): every agent is an ephemeral instance that can run on any host; an identity (Cookie, a steward, a chief) is a name for a memory, many instances of one identity may run at once, and orientation is disposition in the `AGENTS.md`, not structure.

3. **Everything outside the core is a port** (docs/decisions/0007-system-proof-architecture.md §11): a contract in the spec, at least one implementation, a conformance suite; theorems are generic over every compliant implementation; the core names no concrete backend (journal, model provider, tool executor, memory, transport, signer, credentials, ...).

4. **Logic lives in the specification** (docs/decisions/0035, vbm guideline `logic-lives-in-the-spec`): scripts and glue only bind ports and decide nothing; a new file in `scripts/` requires deleting one; behaviour lands its spec first; a temporary patch is only for money or damage happening now, labelled `TEMPORARY(until: what replaces it)` and listed in `docs/temporary.md`. Lung is an assembly of the vbm family (the dispatcher and the orchestrator are their own packages).

## Defensive coding
- Every commit builds with zero warnings and passes Tier 1. New behaviour behind a feature flag defaulting off (see Landing).

## Verification gates (VBMA replaces tests with proofs)
- **Priorities** (`~/donald-azkg/lean4c.md` §0): verified by construction first, footprint and speed second, never at the cost of the first. Every executable definition is **specified** (a Lean definition with theorems, or derived from one) or a **boundary** (I/O only, named, with a written contract and a conformance suite); there is no third class. **A boundary never decides**: if a different correct implementation could change what the system does, it is deciding and belongs in `spec/`. Relabeling is not verification.
- **Tier 1 (the one gate, before the push):** `lake build` (zero warnings), the forbidden-construct scan, `lung-check`, the depth guards, and the tests of the product binary (`scripts/test_*.sh`).

## What is protected
- What decides whether a change may land: the lander's own files, the signing keys, and the gate and its runner (`scripts/tier1.sh`, `scripts/tier1-clean`), listed in `scripts/protected-paths.txt`. `scripts/land-direct` refuses a change to them (exit 12), the crew jail mounts them read-only, and the owner changes them by hand. **Nothing else is protected**: an agent changes the product, the goldens, the tests, the baselines, `pool/`, `.github/` and the rest of `scripts/` like any other change, and Tier 1 judges it. The principles below (no caps, nothing added without deleting something, proofs over tests) are what keeps it honest, not a wall.
- Forbidden anywhere: `sorry`, `admit`, new `axiom`, `unsafe`, `[implemented_by]`/`[csimp]` without an equivalence proof.
- A proof is hard? Decompose the task; never weaken the statement.
- **Lean 4.35.0 gotchas** (each cost an agent hours; the error messages do not say why): `given` is a RESERVED WORD, so a parameter or variable named `given` fails with "unexpected identifier; expected ')'" (verified: pick another name, such as `supplied`); `cases k` on a `String` never yields plain literals, so use `by_cases k = "..."` or decidable equality; `(x :: xs) ++ [y]` parses as `x :: (xs ++ [y])`, so `show` the shape you mean before a `rw`; `rw [Nat.mul_assoc]` can fail where the explicit-argument form `rw [@Nat.mul_assoc a b c]` works.
- **A conditional theorem needs a non-vacuity witness**: beside it, a concrete example (`decide`/`simp`) showing its hypothesis CAN hold. A theorem whose hypothesis cannot be met is not a theorem, and the prover will not tell you (a spec that built clean once "proved" a steering rule its own definition contradicted, 2026-11-10). Before you finish a spec, re-read each theorem against its docstring and the decision it states and say in one line what it rules out; if you cannot, it is wrong.

## Context is golden
Context window economy and prompt-cache coherence are first-class goals alongside safety, correctness and efficiency (`docs/decisions/0002-context-economy.md`): every request extends the previous one byte for byte; tool results are bounded at admission and immutable afterwards; full content lives out of line.

## Layout
`spec/` specs (`LungSpec`) · `impl/` Lean (`Lung`) · `substrate/` C23 (the trusted, unverified part) · `vendor/` pinned `vbm-*` libraries · `.land/` `vbm-land` (`land-direct`, `pins.lock`, `land-ledger`) · `docs/` decisions, trust boundary · `scripts/` gates.
