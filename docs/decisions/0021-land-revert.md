# 0021 land-revert: a red Tier 1 push on main is reverted, through the lander, by a watchdog (port of vbm-land's `bin/land-revert`)

Status: built on branch `fm/lung-revert`, NOT landed (protected: the lander family, the workflow, the ledger). Source: vbm-land v0.5.0 `bin/land-revert` and `tests/test_land_revert.sh`; context: decision 0020 (the lander has no lock and no longer stops for a red main; "landing stops only by the captain's explicit hold or freeze: a named owner and an expiry").

## In plain words
After 0020 nothing reverted a red *Tier 1* push on main (`scripts/tier2-watchdog.sh` reverts Tier 2 failures only, through a PR). `scripts/land-revert --bad SHA --good SHA` is the missing piece: it runs the whole Tier 1 on `--bad` (a failure that does not reproduce is nobody's: exit 0, nothing reverted; an infra failure, `scripts/infra-re.sh`, is not a commit's either: alert), bisects `good..bad` with the whole Tier 1 for the first failing commit, reverts it as a commit of its own (`revert: <subject>`, `This reverts commit <sha>.`, the culprit's `Task-ID`, `Agent-Run: land-revert`, a `Diff-Budget:` trailer) and lands the revert through `scripts/land-direct` like any change. `--culprit SHA` reverts exactly that commit (no reproduction, no bisection): the manual path and the re-run after an approval. `--dry-run` names the culprit and stops.

## Rules
- **Through the lander.** The revert lands through `scripts/land-direct` like any change (the whole Tier 1 on the rebased tree; nothing else asks, decision 0022). It never pushes by itself (a test greps for it) and never forces.
- **No inherited red for a revert.** land-revert runs the lander with `LAND_FAIL_PATTERN` set to a pattern that matches nothing: the revert's own Tier 1 must be green. A revert that does not cure the red (a second culprit, a later commit that depends on the culprit) is an alert (the lander's exit 13), never a landing.
- **The hold is the only manual stop.** The marker (`scripts/land-direct --hold`) is read first: a held repository costs no Tier 1 run (exit 3), an expired hold is not in force, and the lander checks it again right before the push. On the hosted runner the stop is the repository variable `LUNG_REVERT` (`off`).
- **Nothing asks.** There is no approval, record or trailer. The one thing the lander refuses is a change to its own files (`scripts/protected-paths.txt`): a culprit that touches one is an alert (exit 3) and the owner lands that revert by hand.
- **A conflict only in generated paths takes main's side** (`scripts/generated-paths.txt`; the lander regenerates the maps); a conflict elsewhere reverts the later commits that touch the same files too, newest first, at most 5; past that, an alert.

## What is not bisectable, and what happens (exit 3, an issue on the runner, nothing changed)
| case | result |
| --- | --- |
| Tier 1 is green on `--bad` (flake, or fixed since) | exit 0 `green`, nothing reverted |
| the failure is infrastructure (runner, network, auth) | alert, not reverted |
| the first failing commit is itself a revert, or carries `Watchdog-Skip:` | alert |
| two culprits (reverting the first leaves Tier 1 red) | alert (the revert is not landed) |
| the culprit conflicts with more than 5 later commits | alert |
| held | alert before any Tier 1 |
| the culprit touches the lander's own files | alert (the owner lands that revert by hand) |
| the lander refuses for another reason (moved faster than it could validate: 17, a conflict: 11, ...) | alert with the lander's exit code |



## The workflow
`.github/workflows/land-revert.yml` (workflow_run of `ci`, conclusion failure, event push; a fleet runner; `LUNG_BOT_TOKEN`; one watchdog at a time; OFF unless the variable `LUNG_REVERT` is `on`) finds the last green push run with `gh`, runs `scripts/land-revert`, and opens an issue on an alert. It is not run on a runner by any test: first use is `scripts/land-revert --dry-run` by hand. Trust-ledger entry T32.

## Not done
No relabel attack was added (the suite's cost is paid by every gate-defining landing; `scripts/test_land_revert.sh` carries the negatives and is in the protected set). The Tier 2 watchdog stays as it is (PR based).
