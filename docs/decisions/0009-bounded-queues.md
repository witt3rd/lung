# 0009. Bounded, in-place queues: the mailbox design

**Status: slice 1 landed with this note; the owner's rulings below are binding (the owner's ruling of 2026-11). Default values are a policy proposal.**

## Why
Allocation cannot reach 0 while the agent's state is `List`-shaped: every append rebuilds a list, and nothing bounds it (the "bounded memory" ledger claim is a ratchet, not a proof).
The structures below are fixed storage with a bound that is a printed limit, a refusal that is typed and journaled, and theorems stated over a list model that the array refines.

## Binding requirements (the owner's ruling)
1. **Separate bounds per queue.** A steer is never refused because follow-ups filled a shared bound.
2. **A batch limit** on tool calls per model reply.
3. **The memory bound is items times `admitCap`, not item count alone**, with a minimum block weight of 1 so empty blocks cannot defeat the count (`Ring.weight_le`).
4. **Refusals are typed and journaled**: the sender is told why; nothing is silently dropped, nothing is evicted.
5. Each cap is a **printed limit** (`lung-agent limits`, `docs/limits.md`), stored in the journal's record 1.

## Structures, bounds, refusals
| State | Structure | Bound (Limits field) | When full |
|---|---|---|---|
| follow-ups (`later`) | `Ring Block` | `followCap` (**slice 1, done**) | `queueFull` to the sender |
| steers (`pending`) | `Ring Block` | `steerCap` | `queueFull` to the sender |
| host event queue (`Host.queue`) | `Ring` of events | derived: `batchCap` + the steer and follow-up caps + 1 (it cannot overflow: proved from the other bounds, so it never refuses) | n/a (a theorem, not a refusal) |
| tool calls per model reply | batch | `batchCap` | the calls past the limit are answered with a typed refusal result (`batchTooLarge`) in call order; none is dropped |
| `hist` (doom-loop history) | fixed window `Array`, overwrite-oldest | `histCap` (at least the doom guard's repeat limit; the guard compares recent calls only) | oldest forgotten, by construction not by refusal |
| `ctx` | fixed `Array` of blocks | `ctxCap` blocks; bytes already bounded by `limit` (elision, handoff) | elision/handoff makes room; if neither can, `contextFull` ends the turn with a typed failure |

Refusal types (`FailureKind`, journaled in the codec, round-trip proved): `queueFull` (new: the receiver's queue for this class is full; unlike `notAccepting` it says "retry later"),
`notAccepting` (finished), `oversized`, and in a later slice `batchTooLarge`, `contextFull`. A refusal is an effect of a **recorded** event: `journaled` writes every input before the step runs
(`hostStep_record_first`), so replay sees the same event and reaches the same state (`hostStep_consistent`); `refusal_is_journaled` states the actions of a refused delivery: record, acknowledge, report `queueFull`.

## The ring (`LungSpec.Ring`)
`buf : Array α`, `head`, `len`; the capacity is `buf.size` and never changes. `push'` writes one slot in place (`Array.set`, bounds proved, so the C has no panic path) and needs a proof of room
(erased), so the compiled step has no `Option` and no residual check; `push` returns `none` when full; `pop` moves the head; `clear` keeps the storage. `toList` is the model: all theorems are about it
(`push'_toList` FIFO, `pop_toList`, `push_none_iff` refused exactly when full, `len_le_cap`, `weight_le` the memory bound).

## Slice list (ordered)
1. **Follow-up ring** (this PR): `Limits.followCap`, `Ring`, `Agent.follow`, typed `queueFull`, theorems (bound never exceeded, FIFO, refusal when full and journaled, a steer never refused for the follow-up ring's fullness, memory `cap * max 1 admitCap`), a compiled scenario suite with two broken steps that must be rejected.
2. **Steer ring** (`pending`, `steerCap`): the same, plus `injectAll` (tool results delivered as steers) must respect the bound: a batch's results are at most `batchCap`, so `steerCap >= batchCap` is a `Profile.Wf` condition, proved.
3. **Batch limit** (`batchCap`, `batchTooLarge`): refuse the calls past the limit with ordered typed results; fixed arrays for `batch`/`got`.
4. **`hist` window** (`histCap`): fixed overwrite-oldest array; the doom-loop theorems restated over it.
5. **`ctx` array** (`ctxCap`) with `contextFull`; elision and rebase in place.
6. **Host queue ring** (`Host.queue`) with the derived bound proved; `hostStep` takes and enqueues in place.
7. **Thread `FollowOk` (and the matching steer/ctx invariants) through `agentInv`/`Turn.Inv`**, so the bounds are `Reach` theorems of the whole machine and the ledger claim `system.memory-and-allocation-bounded` can move from open to proved for these structures.
8. Route the report to the **sender** (see "Found along the way"), and give inbox items a sender and channel, so follow-ups are reachable through the driver.

## What is proved, tested, trusted (slice 1)
- **Proved** (`LungSpec.Ring`, `InboxIntake`, `Host`, `Mailbox`): FIFO, refusal exactly when full and the refused state unchanged, a steer's outcome is independent of the follow-up ring's fullness, the refusal is journaled and reported, the capacity is constant across `agentStep`/`agentStepH`, under `FollowOk` the ring holds only admitted user blocks so `len <= cap` and weight `<= cap * max 1 admitCap`; the codec round-trip with the new failure kind.
- **Tested** (`lung-check`, `MailboxCheck`): the compiled step through a scenario at caps 0, 1, 3 and a replay, and two deliberately broken steps (silent drop, steer refused on full follow-ups) that the suite rejects. `test_limits.sh`: the limit is printed and overridable.
- **Trusted**: the Lean compiler (that `push'` updates the array in place is *not* proved: the generated C has a reuse check, `lean_is_exclusive`, and the array copy happens when the array is shared). `FollowOk` is proved for the two step functions but not yet threaded through `Turn`/`Reach` (slice 7).

## Found along the way (class-level notes)
- **`actsOf` drops the recipient.** `.send _ p` becomes `HostAct.report p`, which goes to the commissioner. A refusal addressed to a non-commissioner sender is therefore reported to the commissioner, not to the sender. Class: every `send` the machine emits to someone other than its parent (`oversized`, `notAccepting`, `forbidden` as well). Remedy: carry the recipient in `HostAct.report`, route in the driver (slice 8).
- **Every inbox item is a steer from actor 1** (`Interp.pollInbox`), so a follow-up cannot arise through the driver today; the follow-up bound is exercised by the machine and its suite, not yet by an end-to-end run. Class: the "sender/channel per inbox item" gap in HANDOFF section 9.
- **`scripts/cgate.py` does not count `lean_mk_array`** (a fixed array's one-time allocation at `Ring.empty`), so the allocation ratchet under-reports by exactly the rings it is meant to encourage. Remedy: add it to `ALLOC` when the baseline is next re-based on purpose.
- **cgate numbers rise in slice 1** (323 -> 329 allocation sites against main after #18; `agentStep` fresh 22 -> 23): the ring sits beside the lists it will replace, the refusal effect is new code, and the drain still builds a list for `ctx`. The closure gate's handler mass also rises (125337 -> 125539, +202: the new limit's plumbing in `Lung.Limits`/`Env`, a handler). **Both baselines are re-based on purpose, with a recorded target** (the owner approved a deliberate re-base): the cgate baseline records `alloc_target 323` (main's value; `scripts/cgate.py` prints `alloc sites are N above target` on every run while above, and fails a baseline with no target), the fbip baseline takes `agentStep` 22 -> 23, and the handler-mass target stays 125337. The first bounded structure (`Ring`) sits beside the lists it replaces; **slice 2 (the pending ring) must bring allocation back to the target, else the owner decides.**
