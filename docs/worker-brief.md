# Worker brief: lung (paste into every lung worker brief; the long form is AGENTS.md, "Landing")

Lean 4 + C23 verified agent harness; no human reviews code: the gates do, and `main` is green at every commit.

1. Work only in a worktree made by `scripts/wt switch -c agent/<task-id>` (never raw `git worktree add`). Start from `git fetch origin && git rebase origin/main`. Run commands with `mise exec --`.
2. Diff ≤150 lines of production code, 45 minutes without a passing build: over either, stop and write a decomposition plan.
3. Spec first: the spec PR lands before the implementation that uses it, as an unwired proved module; a later PR wires `impl/` to it. New behaviour is behind a flag that defaults OFF. Interface change: expand, migrate, contract.
4. A boundary never decides: parsing, choosing, interpreting and rendering go in `spec/`, not in a handler. The closure gate's specified share (`scripts/ClosureGate.lean`) may only rise; handler mass may only fall. The deciding-code detector is coming.
5. Forbidden without a spec-level change: `sorry`, `admit`, new `axiom`, `unsafe`, `[implemented_by]`/`[csimp]`. A hard proof: decompose, never weaken the statement. Never edit `spec/` or a gate or a baseline to make something pass.
6. Determinism: sort every listing (`LC_ALL=C sort`, `export LC_ALL=C`); `scripts/lint-determinism.sh` fails Tier 1.
7. Before pushing: `mise exec -- scripts/tier1.sh` green (zero warnings; target <60 s). Commit with a `Task-ID:` trailer (the revert watchdog finds the author by it); no rule refuses a message or a size (decision 0022).
8. Land with `scripts/land-direct`, never open a PR, never push a branch: commit locally, run it, read its last JSON line (exit 11: your rebase conflicts, resolve it in your worktree and run it again; 17: main moved faster than the lander could validate, nothing landed, run it again; 13: Tier 1 failed, nothing landed). Never merge anything, never `scripts/wt merge`, never push or force-push `main` yourself.
9. Conflict: rebase on `origin/main`; regenerate a generated file with `scripts/regen-baselines.sh` (the gates' own `--write`) (never hand-merge or hand-edit one or a baseline); resolve any other conflict in your worktree.
10. Main red (Tier 1 of a push failed) does not stop landing and landing reads no CI: a Tier 1 that fails only with failures the bare base also has lands (inherited red), one that adds a failure stops (13); a Tier 1 push red is reverted by `scripts/land-revert` and a Tier 2 failure by `scripts/tier2-watchdog.sh`; never hotfix on main; reproduce in a new worktree. Landing is frozen only by the captain's hold: `scripts/land-direct --hold "<reason>" --owner <name> --for <duration>` stops a landing, also one in flight (`--release` lifts it).
11. Paid model calls: never test anything that starts agents against a live model without the caps (`LUNG_MAX_TASKS`, `LUNG_CALLS_PER_HOUR`) and a short `timeout`. Signal only a pid you started; never `pkill -f`.
12. Decide everything reversible yourself and log it; only an irreversible or high-consequence matter (deleting data or history, spend past the caps, secrets, anything outside the repo) goes up: one line, then stop.
