# 0060: the v0 charters, the weekly budgets, and the decisions of the first planning session

Status: accepted (2026-11-18, as recommended by the agent and accepted by the owner). Builds on 0053 (the steward), 0055 (the charter as mutable data), 0058 (scorecards), 0059 (the theory).

## What this records
The first planning session, held for lung and the vbm family before the first product's. The owner accepted the agent's recommendations on all four questions, and this decision writes them down.

## The charters (data, in `docs/charters/`)
One file per project, in the format `LungSpec.Charter.decode` reads (a proved decoder; every file below decodes): the project, its repository URL, a version, a budget (an amount in pico-dollars per window in seconds), weighted goals, and the autonomy the owner grants. They are the owner's MUTABLE data: nothing about a budget or a goal is fixed in code, a change is a new version of the file (git history is the audit trail for now), and the file moves to the control plane's registry when that exists. The `autonomy.alone` list is `landInProject` and `spend` (within the budget); the always-ask actions of `Charter.needsOwner` (delete data, touch secrets, act outside the project, edit a charter or the decisions) can never be widened by data.

## The weekly budgets (a window of 604,800 seconds)
| project | per week | reason |
|---|---|---|
| lung | $500 | the fleet's measured run-rate was about $620 a week across all projects (24 h: $89 for 81 items, $1.29 a landing) |
| first product | $100 | planning and the first foundations |
| vbm-scoreboard | $40 | the library is being built through the pool |
| vbm-land | $20 | the landing tool: shared fixes for the whole family |
| the other nine vbm repositories | $4 each | scorecard upkeep and small fixes |
| **total** | **$696** | |
These are starting envelopes, set low on purpose and changed by the owner at any time; enforcement (a steward reads the budget at every wake, the dispatcher's spend breaker reads it) is wired by `StewardPlan`, not yet.

## The goals as drafted
Lung: (1) a steward keeps each queue fed, safely, from a typed backlog and the scorecard; (2) the fleet powers and builds the first product (the mesh, tenant isolation, an interactive lane, a deployment that is data); (3) everything that decides is a proved specification (deciding mass 0, specified share rising); (4) lung is generic and vendorable. The first product: (1) a coherent plan, (2) a running foundation on the chosen stack, (3) the first launch milestone the plan defines. Each library: (1) pass the standard's Level 1 floors, (2) signed releases others can pin, (3) the goals its own scorecard states. The weights are the owner's to change.

## Decisions taken, as recommended
- The hub's decisions 10, 11 and 15 accepted; 13 decided: the Level 2 host is a credential-free ephemeral microVM host in an empty, capped cloud account, built only when that account exists; 20 added: a CARD is the standard's score and a SCORECARD is a project's own, with the card's Level 1 floors as the family's common core (recorded in the hub's decisions file).
- The first product's plan runs as a pipeline on the fleet (corpus, goals, features and technology, then sequence and timeline, then a one-page brief), every claim sourced or marked `[not stated]`.
- Targets are NOT set here: each scorecard draft ends with questions only the owner can answer; the owner sets three to five per project.

## Next
A gate that decodes every charter file on every landing (like the backlog's); `StewardPlan` reads the charter and the scorecard; the family-wide fixes the twelve scorecards found, taken once in the shared tool (the pairing of each theorem with a witness, one shared contract for the trust entries every library repeats, the proof replay done once per module, landing metrics recorded on every landing).

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
