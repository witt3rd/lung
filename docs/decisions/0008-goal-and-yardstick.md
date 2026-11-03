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
Generated C of the machine (`cgate.py`, 16 spec modules, 38k lines): **868 allocation sites, 448 indirect calls, 0 panics, 170 in-place reuse checks.** The earlier
allocation ratchet (76 sites) named the old runtime's functions and measured nothing that runs; it is replaced. `hostStep` reaches the core's step through a
function-valued field (`lean_apply`), so the compiler cannot specialise it: genericity over the `Core` record costs an indirect call per step.

The 73-claim ledger is at 34 proved / 23 partial / 8 open / 8 limit. It stays as a coverage list for the blueprint.

## Consequences
- The old "handler mass" ratchet stays (it keeps deciding code from growing outside the spec), but it is not the measure.
- Next work is ordered by the yardstick: (a) specialise or monomorphise the machine so the hot path has no `lean_apply`; (b) bounded, in-place data structures in the spec
  (ring mailbox, fixed arrays) so allocation can reach 0, which needs the mailbox cap; (c) move deciding glue (verb dispatch, wording) into the spec; (d) verify
  `journal.c` and state the HTTP contract; (e) the bare-metal runtime.
