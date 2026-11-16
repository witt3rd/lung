# Temporary patches (decision 0035)

Each entry: what it is, why it exists, what replaces it, and the step that deletes it. An entry with no
replacement is a defect. Reviewers read this list.

| patch | why | replaced by | deleted when |
|---|---|---|---|
| `usd_cap` 10 in host.json | the old fixed limit killed productive runs | money enforcement: allowance, judge, fuse (decision 0032, item 3ad58e) | the money step lands |
| `LUNG_BUDGET` units | the old per-run budget | the same money step | the same |
| `review_enforce` flag and the reviewer seams in `pool/claim` | the hook placement was wrong (0035) | the orchestrator runs reviewers | the orchestrator lands |
| `pool/claim`, `scripts/task` as logic-bearing scripts | they predate the rule | the dispatcher and the orchestrator | M4 and M5 |
| building the vendored libraries first and alone (`scripts/build-all.sh`) | vbm-json's link objects name vbm-simd's modules a second way, and one `lake build` of many targets intermittently corrupts a module's output | vbm-json builds without that second path (vbm-json issue 1) | the issue is closed and a clean build of every target in one `lake build` passes repeatedly |

Resolved 2026-11-12: the per-host `prep` commands (a workaround for the nested dependency layout) are deleted from every host's `host.json`; the libraries are vendored (decision 0036), a fresh worktree copies the vendored build products and its first build is incremental. The `prep` hook in `pool/claim` is now unused and goes with the dispatcher rewrite (decision 0035).
| `Lung.OrchestrateTaskAgent`: the agent step runs `scripts/task` with the claim's command and environment as data | the agent's launch policy (jail paths, verify command, launcher, environment) is shell in `pool/claim` and `scripts/task`; specifying it is its own work and the orchestrator should be in production first (decision 0041, group 1) | the jail policy as a specification and `Lung.OrchestrateAgent` launching the agent itself | the jail policy is specified and `scripts/task` is deleted |
| `Lung.OrchestrateMain` adopts the worktree the claim made, and leaves its teardown to the claim | the claim holds the lease and the worktree today | the dispatcher's use of `Lung.OrchestrateWorkspace` (group 3) | the dispatcher makes and removes the worktree |
| `classes.<c>.fuse_usd` read by `pool/claim` (a model class may name its own money fuse) | frontier costs more per call but finishes hard items in about 25 calls instead of 800 (measured: $0.64 and $0.47 against $2.00 and a failure), so a host-wide fuse sized for it would let every cheap item run away to the same ceiling | the lung-work profile: `LungSpec.WorkEnv.Profile.fuseUsd` (landed) chosen by class when the interpreter replaces the claim (decision 0043) | `pool/claim` is deleted (0043 slice 5) |
| `pool/claim` calls `.land/land.d/prepare` before its prebuild (seeds the worktree's build caches from the host's warm copy) | a pool item's prebuild was a 100 to 190 s cold build | the workspace port's prepare step in lung-work (decision 0043) | `pool/claim` is deleted (0043 slice 5) |
