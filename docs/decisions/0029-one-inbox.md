# 0029 — One inbox: every agent is addressed the same way

Status: delegation, authority and the one inbox decided 2026-11-10 (captain); the item's fields below are **proposed**, to confirm. Completes 0028 for delegation. Supersedes, as history, the chief/steward hierarchy (0001, 0005) and the standing grant (0017).

## Decided
1. **Delegation is a tool, not a role.** Any instance may send an item and read an outcome. What the steward's verbs (delegate, validate, rework, land, steer) and the chief's did collapse to `send` and `outcome`; the one validator is the lander (one Tier 1 before the push).
2. **No authority per agent**: no authority tokens, no standing grant. Limits sit on the machine and the money (the host slice quota, `usd_cap`, the call breaker), each named in `docs/limits.md` with the harm it prevents.
3. **One inbox concept** accounts for every variation: workers (no identity), stewards (identity = a project), chiefs (identity = a portfolio, a collection of projects), Cookie, Augur, Forge. An instance of any of them can process an item on any host. Steering a running instance is not a second channel.

## The inbox (proposed)
**One queue** (one table in the one database; today's pgmq `pool` queue grows into it), items addressed by an optional identity. An item: `to` (an identity, or none = a nameless worker), `profile` (needed only when `to` is none; otherwise it is the identity's), `domain` (the project or system the work is about), the brief, a priority, `reply_to` (an identity, or none), and `about` (an item this one follows up, or none).
- **One poller.** A host's poller takes the next claimable item whatever its address; it knows no kinds. The instance it starts is the profile plus an attachment (class, domain, and the identity named by `to`, which is `Memory.Attach` of 0028). A worker item, a steward's, a chief's and Cookie's are the same item, the same poller, the same instance; the difference is data.
- **No per-identity lock.** Many items for one identity may run at once (0028 §4).
- **Outcome.** An item's outcome is recorded; if it has a `reply_to`, the outcome is also an item addressed there. A report to a chief is an item to the chief. A nameless worker that sends work leaves the outcome in the record, which `outcome` reads.
- **Steer.** An item whose `about` is a running item is read by the instance working on it at its next boundary, and is not claimable as new work meanwhile. Once that item has ended it is claimable like any other, and a new instance continues from memory.
- **The identity registry** is data: name -> profile, memory banks, the orientation (its `AGENTS.md`). `Attach` is derived from it.

## Open
- Order within an identity (a conversation) is a property of the item (a thread key), not another inbox; not specified until a being needs it.
- Where the identity registry lives (beside `~/.lung/mesh.json`?).
- Who may send to whom (the relational beings): none per agent for now; revisit when a being goes live.

## Order of work
(1) Flip `Mesh.lean` to identity and scopes (expand, then contract: `MeshMemory.lean` is the bridge); (2) the `Inbox` spec, unwired (generic over the queue implementation: a port; `Pool.lean` is its claim side); (3) cut the chief, the steward, the role model and the old lander, each landing green. Nothing is cut ahead of its replacement being written down.
