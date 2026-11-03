# 0008. The goal, and what we measure it by

**Status: accepted (the captain's statement, 2026-11-03).**

## The goal
**VBMA** (`~/donald-azkg/lean4c.md`, `lean4c-sdlc.md`) is the approach and the meta: specify the *entire system* in Lean and generate C that is correct by
construction, blazingly fast, resource-efficient and safe. Lung is that system: a harness, a fleet (chief, steward, crew), the beings built on it (Cookie, Augur,
Forge), swarms, long-term memory, self-improvement. The blueprint is what we learned from pi, codex, opencode, grok, deepseek, firstmate, rung and the rest; the rung-fleet
proposition ledger (`docs/proof-ledger.md`) is **one input to the blueprint, not the blueprint**.

## The yardstick
Progress is the distance between the *generated C* and the VBMA claims, not the number of ledger entries or the mass of "handler" code. Concretely:

1. **What runs is what was specified**: the machine's behaviour is the spec's functions; the driver only performs I/O through ports.
2. **Guarantees about the emitted C**: no panic path, no allocation on the hot path, in-place update (FBIP), erased proofs leave no residual checks; checked on the C Lean
   emits (`scripts/cgate.py`), with the compiler's translation trusted until it is validated.
3. **A verified boundary**: the C substrate and every FFI contract.
4. **Bare metal**: thread-per-core, arenas, ring mailboxes, no libc malloc.

## Where we are against it (2026-11-03)
`scripts/cgate.py` follows the calls in the C Lean emits, from the entry points the driver uses (the host step, the inbox decision, the fleet verbs, recovery), and counts
what the machine *can run*: **121 functions, 403 allocation sites, 6 indirect calls, 0 panics, 132 in-place reuse checks.** (Counting whole modules, as the first version of
the gate did, gave 868 sites and 448 indirect calls: mostly eliminators and match splitters the compiler emits for proofs, never called.) The earlier allocation ratchet (76
sites) named the old runtime's functions and measured nothing that runs; it is gone.

`hostStep` used to reach the core's step through a function-valued field of the `Core` record (`journaled turnCore` is built at run time), one `lean_apply` per step. It
and recovery's replay now call the same step as plain functions (`hostTurn`, `replayHost`, with `hostTurn_eq` and `replayHost_eq` proving they are the journaled core).
What is left indirect is profile data (the tool registry and rules are function-valued) and the generic `State.modify`.

Where the allocation is: the fleet verbs (`Chief.verb` 106, `Steward.verb` 79 sites: they rebuild an item list per verb), `agentStep` 43, `turnStep` 30, `Task.step` 25.
Those are `List`-shaped state; zero allocation needs bounded, in-place structures.

The 73-claim ledger is at 31 proved / 26 partial / 8 open / 8 limit (re-based from 34 on 2026-11-03, owner ruling: "proved" means proved about code the binary runs; the generated `reached by lung-agent` column and the demotion of the three model-only claims are in `scripts/LedgerGate.lean`). It stays as a coverage list for the blueprint.

## Consequences
- The old "handler mass" ratchet stays (it keeps deciding code from growing outside the spec), but it is not the measure.
- Next work is ordered by the yardstick: (a) done for the host step and replay; next the verbs' item lists; (b) bounded, in-place data structures in the spec
  (ring mailbox, fixed arrays) so allocation can reach 0, which needs the mailbox cap; (c) move deciding glue (verb dispatch, wording) into the spec; (d) verify
  `journal.c` and state the HTTP contract; (e) the bare-metal runtime.
