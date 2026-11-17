# 0043: the worker is prepared by a program, not by the claim script

Status: accepted 2026-11-15 (the owner: "keep going"). Builds on 0041 (deploying the orchestrator), 0042 (the dispatcher and the supervised run).

## Context
After 0042 the claim script `pool/claim` no longer claims (the Lean dispatcher does), no longer holds the lease or finishes the item (the supervisor does) and no longer decides the outcome (the orchestrator's typed report does). What is left in it, on the supervised path, is **preparing one worker**: pick the repository and a branch, make the worktree, run the project's prep and prebuild, ask the router, assemble the agent's environment and the orchestrator's spec, start `lung-orchestrate`, hand back its report. About 300 lines of bash that decide (which branch name, which environment members, which budget) and are not specified.

## Decision
`lung-work` is a Lean program the supervisor starts as the worker. Its decisions are pure functions in `spec/`, each with theorems and vectors; its effects are ports that exist (`OrchestrateWorkspace`, `OrchestrateAgent`, `OrchestrateLander`) plus two thin ones (prep/prebuild commands run as data, the router call).

Slices, each landing alone, spec first, each deleting something:
1. `LungSpec.WorkBranch`: the branch a retry gets: the item's own name unless taken, else the smallest numbered one that is not. Deletes the bash loop.
2. `LungSpec.WorkEnv`: the agent's environment and the harness's, as one pure function of (host profile, item, route, mode). Theorems: no harness-only key (`LUNG_TASK_*`) reaches the agent; the route's members come last; the fuse members are present exactly when the run is orchestrated; no key is defaulted (a missing profile number is a refusal, never 60 or 6). Deletes `aenv` and the launcher string.
3. `LungSpec.WorkSpec`: the prompt and the orchestrator's spec from the plan. Deletes the `jq` assembly.
4. `lung-work`: the interpreter (fetch, branch list, worktree, prep, prebuild, route, spec, orchestrate, report file). The supervisor's worker becomes `lung-work`; `pool/claim --run` is then unused.
5. Delete: `pool/claim` (all of it), `pool/pool-fold`, `pool/git/fold`, `pool/lung-q`, `pool/lung-q-git`, `pool/loop`, and the old-path tests; `test_pool_claim.sh` is replaced by an interpreter conformance run.
6. `scripts/task` (jail and finish check) stays as a TEMPORARY boundary until its own spec: `LungSpec.JailProtect` (landed) is its first piece.

Deleted without a replacement: the budget that follows the route (decision 0032's interim: the orchestrated agent runs under an exact money fuse), and the mock-worker pilot code in the run path (it moves to the tests that use it).

## Consequences
The supervised path is the only path. A host that cannot run `lung-work` skips, as today. Every number the worker uses is the host profile's, and a missing one refuses the run with a typed reason.

## Not decided here
Reviewers (group 2), capacity, the observer and the agent library: they start when `pool/claim` is gone, and the first two can be specified in parallel, since they touch none of this.

## Status (2026-11-17)
Slices 1 to 3 are specs (`JailProtect`, `WorkBranch`, `WorkEnv`, `WorkPrompt`, `WorkSpec`, and since: `WorkItem`, `WorkProfile`, `WorkSetup`, `WorkPlan`, `WorkOutcome`, `WorkLaunch`). **Slice 4 is built, behind a switch:** `lung-work run` is the supervised worker (the environment is the supervisor's: `LUNG_CLAIM_FROM`, `LUNG_REPORT_FILE`) and `lung-work reap ID` keeps and destroys what a killed worker left. It runs the specs' decisions and does only I/O: the branch (`WorkBranch.pick`), the setup steps and their failure kinds (`WorkSetup`), the router and the plan (`WorkPlan.planWith` with `WorkLaunch.envList`), the orchestrator under `timeout`, the report written atomically where the supervisor named it, the evidence kept (`change.patch` from a throwaway index), everything it made destroyed. `scripts/test_work.sh` pins it (37 cases, a real clone and a real `git worktree`, three stubbed outside tools). The switch is the host profile key `work` = 1 (default absent: `pool/claim --run` as before); the re-attach reaps with `lung-work reap` under the same key. Nothing is deleted yet: slice 5 waits for a canary on each host.

What the interpreter still decides itself (the scoreboard counts it: 39.9% specified at landing) is the next refactor: the router's fallback, the layout of paths, the lander's choice, the cleanup order and the retention count belong in the spec.

### Slice 5 begun (2026-11-17)
`lung-serve PROFILE QUEUE LEASE_S BEAT_S` is a pool host's tick as one program: it reaps the run records whose worker is dead (`LungSpec.Reattach` decides; `lung-work reap` does it), ticks (`Lung.DispatchTick`), decodes the claim with typed refusals (`LungSpec.ServeRead`), makes the run record, composes the supervised run's spec (`LungSpec.ServePlan`) and supervises the run (`Lung.DispatchRunCli`) whose worker is `lung-work run`. `scripts/test_serve.sh` pins it at its process boundary (fake `psql` and fake `lung-work`, 26 cases). `pool/loop` calls it when the host profile says `serve` = 1 (absent: `pool/claim --run` as before). It is its own binary because linking the interpreter into `lung-dispatch` put 5,800 deciding nodes into that binary's closure (measured). **What is left of slice 5:** a canary of `serve` on each host, then the deletion of `pool/claim`, `pool/pool-fold`, `pool/git/fold`, `pool/lung-q`, `pool/lung-q-git`, `pool/git/queue-git`, the shell-claim tests (`test_pool_claim`, `test_pool_claim_review`, `test_pool_route`, `test_task`'s claim cases, `test_provider_stall` and `test_session` where they run `claim`) and the key `work`/`serve` switches themselves. Those tests exercise features the live path does not use (the mock worker, the non-orchestrated repair loop, review enforcement, the shell `choose`); what the live path needs from them is covered by `test_work.sh`, `test_serve.sh` and the Lean suites.

