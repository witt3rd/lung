# 0038: lung is an assembly: every component is its own repository, specified and verified alone

Status: decided 2026-11-12 (captain). Extends 0035 (the family; the two machines), 0033 (elastic capacity), 0029 (one inbox), 0037 (`vbm-work`).

## The direction

There is to be very little of lung as such. Each part of the system is its own repository, **specified and verified on its own**, then assembled.
Lung ends as the composition root: the bindings to the real world (the queue, the jail, git and the lander, the model provider, secrets), the wiring,
the command line, and the statement of what the assembly guarantees. This decision names the components, their order, and the rules that make them fit.

## The components

| component | what it is (the pure core) | its ports (it owns them: it calls them) | status |
|---|---|---|---|
| `vbm-work` | the shared words: the typed outcome, the review words, later the task | none | **released** |
| `vbm-memory` | scoped, append-only memory; recall that returns only what was retained | storage | exists (M1) |
| `vbm-orchestrator` | carries ONE task through its cycle: worker, checks, reviewers, repair, close-out (0035) | `Agent` (run a session to an outcome), `Checks` (the lander's definitions as data), `Landing` | next |
| `vbm-dispatcher` | ONE host's work: load and capacity, claim, lease, heartbeat, hand-over (0035) | `Queue` (send, claim, renew, finish, snapshot; the laws of `Pool.lean`), `HostLoad`, `Orchestrator` | planned |
| `vbm-capacity` | the capacity of the WHOLE fleet, fixed and elastic: the host lifecycle and the pure `reconcile` (0033) | `Provider` (provision, status, terminate, list), `HostStatus`, `Demand` | planned |
| `vbm-agent` | the agent core (0006, 0028): the session, context, tools and parallel calls, memory use, recovery | `Model`, `Tools`, `Journal`, `Memory` | extracted LAST (0035) |
| gateways | how an outside channel (Telegram, mail, ...) meets the one inbox (0029): what must happen to a message in and an event out | `Channel` | planned |
| `vbm-observer` | a read-only view of the fleet, the runs and the journals: the pure projection from typed state to a view; the UI is a boundary | `Feed` | planned |
| judge, money, route, host | extracted when a second consumer appears (0035) | | later |
| lung | the composition root: bindings, wiring, the command line, the assembly's guarantees | | shrinks to this |

The names of the planned repositories are proposals; a name is final when its repository is created. One is already settled: the capacity component is `vbm-capacity`, not `vbm-fleet`: a public repository's name must pass the public-readiness lint, which bans "fleet" (it is an internal word). Every public name and text of the family avoids the words the lint bans.

## Rules

1. **A repository is created when its specification is ready and a second consumer exists** (0035). This table is the plan, not licence to create empty repositories.
2. **A port is owned by the component that calls it** (dependency inversion): the consumer states the contract it needs, as a type with laws; any implementation that meets the laws is correct, and the component's theorems hold for every one of them. **Shared data lives in `vbm-work`**, which depends on nothing. The two machines depend on `vbm-work` and on nothing of each other's; the dispatcher reaches the orchestrator only through its `Orchestrator` port.
3. **Every component has the same shape**: a sans-I/O core (state and events in, actions out), proofs generic over its ports, a reference model, conformance vectors, a signed release; and a boundary that only moves bytes and decides nothing (`logic-lives-in-the-spec`).
4. **A gateway or a UI is mostly a boundary.** What is verified is what it MUST do (a message in becomes exactly one inbox item, addressed; a duplicate delivery is recognised; a reply routes to its `reply_to`; the view is the pure projection of the typed state); the channel's own protocol is a binding with a conformance suite, not a proof.
5. **Assembly proves no new fact about a component.** What holds of the whole (for example: an item's outcome is recorded exactly once across the dispatcher and the orchestrator) is stated as a theorem over the COMPOSED specifications, in lung's `spec/`, from the components' theorems and the contracts the bindings meet. Where a binding is the weak link, the ledger says so.
6. **Each step deletes something** in lung (a script, a duplicated type, a hand-run procedure); a step that deletes nothing is not finished.

## Order

0. `vbm-work` released (done); lung takes its outcome vocabulary and review words from it (0037, S2, done).
1. The task type, and the two machines' ports, specified: the orchestrator's input contract first.
2. `vbm-orchestrator`: the cycle, specification first, then its interpreter; it deletes the worker, repair and landing parts of `pool/claim` and `scripts/task`.
3. `vbm-dispatcher`, from `Pool`, `ClaimPlan`, `Lease`, `Heartbeat`, `Host`, `HostLife`, `Admission`; it deletes the claim script.
4. `vbm-capacity`, in 0033's order: typed host status and the host conformance check for the FIXED fleet first, then the elastic provider.
5. The first gateway, when the inbox is wired (the Mesh flip and the Inbox wiring of 0029 are the prerequisite); the observer once the typed feeds it reads exist (the host status table of 0033).
6. `vbm-agent`, last: the agent core is extracted once everything around it has a contract to meet.

## Open

- Whether each channel is its own repository or one gateway contract with channel bindings in lung (recommendation: one contract library; a binding gets its own repository only if a second application reuses it).
- Where the assembly's composition theorems live while lung's `spec/` shrinks (recommendation: a small `System` module in lung, the only specification it keeps).
- Where the identity registry lives (0029).

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
