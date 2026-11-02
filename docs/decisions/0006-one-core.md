# 0006 — One agent core; roles are profiles; verification at the core

**Status: decided (the captain, 2026-11-02).** Two invariants, stated first, then an honest audit of where the code stands against
them and the order in which it is brought into line.

See also 0007 (the system proof architecture) for how the invariants are made structural.

## The invariants
1. **Lean and formal verification are at the core of everything we do.** The verified core is small and everything else is
   behind a named, audited boundary (`docs/trust-boundary.md`). New behaviour lands as a spec and its proofs first; driver code is
   for I/O, not for policy.
2. **There is one agent core, and everything is built around it.** There are no distinct kinds of agent (crew, steward, chief,
   validator, cookie, augur, forge, ...). Every agent is the same core with the **full** capability set: context management
   (admission, elision, compaction, recall), parallel tool calling, long-term memory (Prospecta), inbox and queues
   (mailbox, steer, follow-up), journals, recovery, and quotas, budgets and limits. A **role is a profile**: data (system text,
   tool bundle and capability policy, model route, limits, memory scope, continuation policy), never a different code path.

## Audit: where the code stands (2026-11-02)
| Invariant | Today | Verdict |
|---|---|---|
| 2: roles are profiles | `Main.lean` (1,163 lines) has 18 role-specific branches (`chiefOn`, `stewardOn`, `pyOn`, `nativeOn`...), each with its own preamble, its own tool set and its own execution block. Chief and steward are modes of a monolithic driver. | **Violated** |
| 2: full capability everywhere | Context management and budgets are shared (good). Parallel tool calls are **not** built: calls run one after another (`Gate.lean` is proved and unwired). Long-term memory: none. The inbox is a file directory read by the driver. | **Uneven** |
| 2: journals and recovery for everything | The agent's journal is hash-chained, signed and replayed. The chief's `items.jsonl`, the steward's `tasks.jsonl`, the inbox files and the authority tokens are **outside** it: not chained, not signed, not replayed. | **Violated** |
| 2: members are agents | Members are OS processes started by shell scripts (`scripts/task`, `scripts/validate`) and watched by file polling. The verified actor runtime (topology, mailbox, mandate, cancel) is not what runs the fleet. | **Bypassed** |
| 1: verification at the core | The agent loop, journal, recovery, context economy, delegation ladder and delivery are specified and proved. But the unverified glue has grown faster than the proofs: the verifier gate, the finish nudges, repeat guards, drift, orientation, steering and the fleet verbs are ad hoc code in `Main.lean`/`Fleet.lean`/`Chief.lean`. Only the *transitions* (`Task.step`) are the spec's. | **Drifting** |
Honest reading: the last stretch (fleet, chief, steward, inbox, gates) proved the *design* by running it live, and found real bugs,
but it was built as stopgaps beside the core instead of inside it. Those files are kept as working prototypes and are to be
re-expressed; **no new role-specific code goes into the driver** from now on.

## The target
1. **A profile record and one driver.** `Profile := {system text, tool bundle, capability policy, model route, limits, memory
   scope, continuation policy, queue config}`. `chief`, `steward`, `crew`, `validator`, `cookie`, `augur`, `forge` are named
   profiles in data. One `LUNG_PROFILE=<name>` selects it; the driver contains no role names.
2. **One tool path.** Every verb (`python`, `delegate`, `steer`, `validate`, `land`, `memory_*`, `read_*`) is a typed tool in a
   registry: name, schema, effect type (reversible / irreversible), capability. One total, proved dispatch (`Tools.dispatch`), one
   execution path with **parallel batches** (`Gate`) and results paired in call order. Starting another agent is a tool whose effect
   is a *commission message to an actor*, not a block in the driver.
3. **Members are actors of the same core**, under the verified runtime (topology, mailbox, steer/follow-up, cancel, mandate and
   budget). The transport between OS processes and hosts is a narrow boundary (verified framing, signed journals); no shell
   script sits in the control path.
4. **Queues and ledgers are journal projections.** Items, tasks, inbox items and holds are folds of journal events (replayable,
   signed), not side files. An external ledger (GitHub) is a reference, as before.
5. **Memory is a capability of the core.** Prospecta access is a typed effect (reads and writes), its results are journaled so a
   replay is deterministic, its scope is part of the profile, and recall enters the context through the same admission and
   cache-coherence rules as any input.
6. **The verified core** is: agent step, tool dispatch and batching, mailbox and queues, journal and recovery, budgets and limits.
   HTTP, the jail, process spawning, the Prospecta client and `gh` stay outside it, each a named trust-boundary item.

## Order of work
- **M1 (now):** this decision; freeze role-specific driver code (AGENTS.md invariant); record Fleet/Chief/Inbox/scripts as
  prototypes.
- **M2:** the profile record and the tool registry (spec and impl); move `python`, fleet and chief verbs into the registry; delete
  the role branches from `Main.lean`.
- **M3:** parallel tool batches in the core (wire `Gate`, prove ordering and pairing for the batch).
- **M4:** queues as journal projections (items, tasks, inbox, holds, tokens); delete the side files.
- **M5:** members as actors under the verified runtime, with a process transport; retire the control-path scripts.
- **M6:** memory (Prospecta) as a capability, with its profile scope.
- **M7:** the continuous host (event intake, ticks, supervision) as the same core fed by sources; profiles for cookie, augur and
  forge.
