# 0049. Retire the chief and the steward

Status: accepted (2026-11-17, the owner: "retire! that was the wrong model anyway"). Supersedes the role parts of 0007, 0010 and 0028; builds on 0006 (one core), 0043 and 0047.

## Decision

The chief and the steward, with everything that existed only to run them, are retired. One agent core, and a role is a profile (0006): the chief and the steward were the last role-specific code in the driver, a model of delegation by named roles that the pool replaced (a queue, a dispatcher, an orchestrator, a worker that is one program).

## What goes

- The handlers: `Lung.Chief`, `Lung.Fleet`, `Lung.Wake` and the modules only they used (`Lung.Members`, the spawner of crews; `Lung.Ledger`, the GitHub ask ledger), with their suites.
- The tool verbs of both roles (`Ports`), the two role branches of `Roles.setupKit`, and the principal's chief channel in the CLI (`resolve`, `away`, `grant`, `wake`): each is refused in words with exit 2 (`Lung.Retired`), as is `LUNG_ROLE=chief` or `steward`. `stop-all` without a directory now stops every unretired member of the home.
- The tests that were about them: `test_chief_run`, `test_core_chief`, `test_core_steward`, `test_standing_grant`, `test_feasibility`, `test_wake_diff`, and part B of `test_steer`; the scripts `chief-run`, `standing-grant`, `deliver-pr`, `wake_diff.py`, `grants/standing.json`.
- Their trust entries (T20, T27, T28, T29, T30, T36) and the stale parts of T11, T14 and T22.

## What stays, and why

- `scripts/test_off_switch.sh` is rewritten for a solo agent: the property (an agent stops at the next call boundary when the switch is set, with at most the in-flight call, typed; `stop-all` ends it typed-cancelled) is the agent's, and AGENTS.md requires a guard to keep a test at the process boundary. `test_mesh_boot.sh` boots a named solo coder (a "keeper") where it booted a steward: the boundary of booting from a profile is the same.
- **The proved specs of the actor and delegation model** (`Actor`, `Delegation`, `Topology`, `RoleGuard`, `Refusal`, `Projection`, `Preamble`, `RoleSetup`, and the Chief and Steward specs themselves) are untouched: their theorems stand, and removing the concept from every statement is a proof refactor of its own. Those no longer reached from `main` are dead weight; phase 2 deletes them one at a time with the compiler as the judge (a pool work item).

## Measured (the scoreboard, the gate's strict "deciding")

lung-agent deciding 21,942 to **20,895** (exactly `Fleet`'s 1,047: `Chief` was already measured as 0), reachable spec definitions 2,694 to 2,072, trust entries 45 to 39 and gaps 17 to 13. The specified share's floor is **reset by hand** from 77.90% to 77.66%: the retired handlers' proved specs left the closure with them, so a proved numerator shrank along with an unproved denominator. The ratio fell while the debt fell; the ceiling on deciding is the meaningful one and it moved the right way.

A correction to the sizing: the "15,465 nodes" quoted for these two modules before this decision was the gate's handler-mass view, not its strict deciding count (1,047). The win is the removal of 469 lines of unverified handler code and about 3,000 lines in all, not a 70% cut of the deciding debt.

## Not done here

The fleet-ops units (`lung-chief-tick`, the dead-man) and `lung_chief_tick_enabled`; the dead specs.

**Done since (mesh-wiring step 1 item 4):** the grammar of the retired commands is deleted: `resolve`, `away`, `grant` and `wake` are no verbs (a line opening with one is a prompt, as any non-verb word is), `Lung.Retired` is gone, and `models` lists `crew`, `validator` and `solo` only. `LUNG_ROLE=chief|steward` is no longer refused in words: the role plan has no solo part for it, so setup stops with `no role`.
