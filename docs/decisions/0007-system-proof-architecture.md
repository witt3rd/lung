# 0007 — The system proof architecture

**Status: PROPOSED, awaiting the captain's approval** (it is a spec-level design: it decides what `spec/` is for). It makes
invariants 1 and 2 of decision 0006 structural, so that drift is a build failure rather than a review finding.

## The premise (docs: `lean4c.md`, `lean4c-sdlc.md`)
Specify and prove in Lean; generate C that is **closed** under those proofs. The one claim of the whole project is a single theorem
about the program that runs, and it must be statable in one screen. Today it is not: the spec is 28 modules proved in isolation,
and the executable is a large driver outside them. This decision replaces "a pile of modules" with **one system definition** that
every module is a part of, and a **closure rule** that ties the binary to it.

## 1. One machine, one alphabet, one proof tree
There is exactly one agent machine. A role (crew, steward, chief, validator, cookie, augur, forge) is a **`Profile` value**; no
function in the verified core takes a role.

```
Profile  := data: system text · tool bundle · capability policy · model route · limits · memory scope · queue/continuation policy
State    := the agent's whole state: context, budget, phase, steer/follow-up queues, tool batch in flight, memory cursor, journal cursor
Event    := closed alphabet: deliver · llmReply · llmFailed · toolDone · memoryReply · tick · cancel
Effect   := closed alphabet: send · callLlm · runTools (a batch) · memory · persist · timer · commission (start a child)
step     : Profile → State → Event → State × List (Checked Effect)
```
`Checked p s e` is `e` together with a proof `permitted p s e` (proof-carrying actions, `lean4c.md` §5.2): the only way to build an
effect is through the policy check, so an unpermitted effect does not typecheck. Today `Effect` has two constructors (`send`,
`callLlm`) and the whole tool loop, memory, persistence and delegation live in the unverified driver. They move into `step`.

## 2. Five layers, each a Lean interface with laws, each composing into the next
| Layer | Contents | Proves |
|---|---|---|
| **L0 Types** | ids, `Payload`, `Block`, bounds | well-formedness |
| **L1 Kernels** | admission (`intake`), context elision and compaction, cost, redaction, journal chain, bounded queues | each kernel's functional correctness (e.g. `intake` covers its input, `elideUntil` fits or is stuck) |
| **L2 Core** | `Profile`, `State`, `Event`, `Effect`, `step`, `Inv` | `Inv p s → Inv p (step p s e).1` for every `p` and `e`; every effect is permitted; tool calls are paired; budget never exceeded; journal-before-effect |
| **L3 World** | many cores, mailboxes, topology, scheduler; journal, replay, recovery; protocols between cores (delegation, delivery, validation, leases, supervision) | channel rule; replay reproduces the world; recovery settles every in-flight call; the protocols' ladders hold as **trace properties of messages between identical cores**, not as separate agent kinds; liveness under a fair scheduler |
| **L4 Boundary** | one `HandlerSpec` per `Effect` constructor, and the interpreter that runs `step` against handlers | **conditional safety**: if every handler meets its `HandlerSpec`, every execution satisfies the L2 and L3 properties |

## 3. The system theorem (the whole claim, one statement)
For every `Profile` set, every fair schedule and every input, if the handlers satisfy their `HandlerSpec`s, then in the running
system: (1) every agent's `Inv` holds at every step; (2) every effect that ran was permitted by its profile's policy; (3) replaying
the journal reproduces the state; (4) memory and allocation are within bound; (5) every commission ends with a result or a journaled
`interrupted`; (6) no tool call is unpaired and no irreversible call runs twice; (7) no message crosses a forbidden channel;
(8) the budget is never exceeded. Everything in L4 that is *not* a handler is verified; the handlers are the trust boundary.

## 4. The handlers are the only unverified code, and they are few
`callLlm` (HTTP/TLS, streaming), `runTools` (the jail and its executors), `persist` (journal file, signature), `memory` (Prospecta),
`timer`/clock, `commission` (starting another core, in-process or over a process transport). Each has a written `HandlerSpec`
(what it promises: e.g. `callLlm` returns exactly one completion; `persist` is durable before it acknowledges). Each is a named
item in `docs/trust-boundary.md` and the future target of C verification (RefinedC or VST), not a hole.

## 5. Closure rule (the mechanism that ends drift)
`main = interpret step handlers` and nothing else. A Tier 2 gate walks every definition `main` depends on and classifies it as
**spec** (L0 to L3, proved), **handler** (the named list), or **unverified**. The build fails unless the unverified set is empty;
until the migration ends it is a ratchet that may only shrink and is printed on every run. Three further structural gates follow
from the architecture:
- `Effect` is a closed inductive and the interpreter is an exhaustive match: a new effect in the spec breaks the build until its
  handler exists.
- No role name appears in `impl/` (a role is data).
- A spec change needs a captain token (`wt merge` refuses a diff touching `spec/` or the FFI boundary without one); the council
  reviews the spec diff only (`lean4c-sdlc.md` §1).

## 6. Where today's modules go
Actor, Journal, Recovery, Live → L3. Agent, Handoff, Context, Admission, Cost, Redact → L1/L2. Tools, Gate, Async → L2 (the tool
batch is part of `State` and `step`). Delegation, Delivery, Validator, WorkItem, Mandate, Supervisor, Lease, PeerGrant,
Continuation → L3 message protocols. Ingress, Watchdog, Schedule, Speculation → L3 event sources (a tick and an arrival are
`Event`s). Provider → the `callLlm` `HandlerSpec`. Roles → `Profile` values. A module that cannot be placed is removed or wired.

## 7. Obligation ledger (honesty about what is proved)
The system theorem is stated first and **proved incrementally**. Each open obligation is a named `Prop` definition (never `sorry`,
never an axiom) registered in `docs/proof-ledger.md`, generated from Lean, with its status (proved, open). Tier 1 prints
"N of M obligations proved" and the open count may only fall. A report may not say "verified" about anything outside the proved
set.

## 8. Order
1. Captain approves this design.
2. `spec/LungSpec/System.lean`: `Profile`, the closed alphabets, the `Core` obligations and the `HandlerSpec`s, with the system
   theorem *stated* (signatures and obligations only; compiles; no proofs claimed).
3. The closure gate and the obligation ledger (they measure the truth immediately).
4. Migrate by layer: tools and the batch into `step`; commission and delegation into protocols; queues and ledgers into journal
   projections; the driver shrinks to the interpreter; role branches are deleted.
5. Memory (Prospecta) and the continuous host land as an Effect, a handler and a Profile each, not as new machinery.
