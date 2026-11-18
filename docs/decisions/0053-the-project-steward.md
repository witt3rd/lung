# 0053: the project steward

Status: accepted in principle (2026-11-18; the owner answered the open questions, see the end). Builds on 0028 (identity and memory), 0029 (one inbox), 0049 (the old chief and steward retired), 0043 (the dispatcher and worker as programs).

## Why
For three days the pool was fed by one person-shaped loop: the owner and the agent talk, the agent splits the work, submits a tranche, and sits idle until the next conversation; the fleet drains and waits. On 2026-11-18 the fleet was idle for an hour with a backlog of known work. The loop that should have kept it moving is a ROLE, not a conversation: the **project steward**, the second role after the worker. The agent that has been doing it by hand is the specification: what follows is a duty inventory taken from that practice, not an invention.

## What a steward is
No new kind of agent (0028, 0006). A steward is the IDENTITY of one project: a name for a memory and an inbox address. Each wake is an ephemeral instance of the profile `steward` (data: instructions and tool set; no code path), attached to the project's scopes (`Identity.attach`). It wakes on an item addressed to it (`to`), orients from its memory and the repository, acts through the tools every agent has (`send`, `outcome`, the queue status, reading and writing the repository through workers), records what it learned, and sleeps. A worker commissioned by a steward replies to it (`reply_to`): the outcome of every item is an item in the steward's inbox, which is its wake event.

## The duties (from practice), with what decides each
Code decides on typed data; a model judges; nothing reads prose to decide.
1. **Orient.** Read the project's state: queue (ready, held, blocked), the outcomes since the last wake, the scoreboard and its floors, the open decisions, the backlog. Decision: none; reading. Inputs are typed (`pool snapshot`, `outcomes`, `lung-queue blocks`, `scripts/scoreboard.sh`).
2. **Plan.** Replenish the backlog from the project's goals (the roadmap), from studies that end in a plan, from the scoreboard (a number to drive down), from blocks (a root cause to remove), and from the owner's messages. JUDGMENT (a model): what is worth building, in what order.
3. **Factor.** Split a goal into items that are small, quick to build, and DISJOINT: each names the files it touches (the queue's `keys`), items that touch the same file are serialised, those that depend on another carry `deps`. Disjointness is CODE (a function of the file keys); the split itself is judgment.
4. **Brief.** Write the item first, then the common rules; state "done when" so a worker cannot finish early. Briefs are written JUST IN TIME from the current repository, never ahead of time (a brief written a day early describes code that has since changed).
5. **Submit and keep the trains moving.** The rule is code, over typed facts: while there is READY work in the backlog (deps landed, keys free) and the fleet has more free claim capacity than ready items in the queue, send the next ready items; when the backlog has nothing ready, plan (duty 2); when there is nothing worth planning, say so to the owner. Capacity is the machines' own (the claim's headroom), never a number chosen here.
6. **React.** On every outcome: a landing unblocks dependents and may change the plan (submit the next); a block is triaged (duty 7). One wake per outcome plus a periodic wake (a timer item), so nothing waits for a conversation.
7. **Triage a block.** By typed kind (see the `lung` skill, "A blocked pool item"): an infrastructure block is resubmitted once (already automatic, `lung-queue blocks --requeue`); a good change refused by a gate is RESCUED (apply the kept patch, run the gates, land), and the gate's cause is fixed if it was not the change's (a failure is a root-cause question); two blocks with the same cause in a row stop the feeding of that kind of work until the cause is understood.
8. **Integrate.** The things a worker cannot do for itself: bank improved scoreboard floors, keep the generated maps and ledgers current, roll a landed binary to the hosts that run it, apply a database or unit change. Each is a typed procedure; each that is mechanical becomes a worker item or a program, not a standing duty of the steward.
9. **Measure.** Cost, wall time, calls, cache hit, blocks, idle capacity: the project's own numbers, from typed outcomes. A steward notices that something is slow or dear and files the root-cause item.
10. **Report.** To the owner: the project's scoreboard FIRST, then what changed, then what is open, as an item to the owner's identity (a gateway delivers it). Not more often than something changed.
11. **Keep the charter true.** AGENTS.md, the decisions and the skills describe the project as it is; a duty that was done twice by hand becomes a line in them or a program.
12. **Escalate** what is irreversible, spends past the caps, touches secrets or lies outside the project (AGENTS.md "Escalation"), in one line, and stop on that thread.

## Safe: what keeps the trains from running away
- The steward changes the project ONLY by sending items, and an item lands only through the lander and its gates (the scoreboard and the trust ledger ratchet; a change that makes the product worse does not land). It has no way to push, to edit main, or to switch a gate off.
- The existing breakers are the limits that exist (money, calls, machine headroom: docs/limits.md); the steward adds none of its own to what a model reads or does. A new number it needs (a bound on feeding) is named in docs/limits.md with the harm it prevents.
- Two blocks of the same typed cause in a row stop the feeding of that kind of work and alert (duty 7); the alert port is the operator's command or an inbox item to an identity.
- Every duty that is code is a proved function in `spec/` with a witness; the interpreter only performs effects.

## How we build it (the way the worker was built)
1. **Specs, unwired** (small items): the backlog item format and its readiness and selection (deps landed, keys free); the pace rule (typed queue and capacity facts to "send these"); the wake events (the outcome item to `reply_to`, a timer item); the report. Beside the already landed `Identity`, `Addressing`, `SendTool`, `MemoryPort`, `Gateway`.
2. **Shadow.** The steward profile runs on a timer against the lung project and WRITES what it would submit, as an item to the owner's identity, without submitting. The agent that does the role today compares it with what it would have done.
3. **Assisted.** It submits; the agent keeps a veto window and reviews every tranche.
4. **Autonomous, soaked.** It runs alone; the agent watches the measures below and intervenes less and less.
Measures (all typed, from outcomes and the queue): idle-capacity-with-ready-backlog hours (target zero), block rate and rescues per day, owner interventions per day, cost and wall per landing, scoreboard regressions (must be none). The agent stops intervening on a duty when its measure has been clean through a soak the owner agrees is long enough.

## Then
The agent becomes the PORTFOLIO MANAGER: it oversees the stewards of several projects (each oversees its workers) through the same inbox, with the same soak; then the CHIEF role the same way. Nothing in this decision names a project, a host, a person or a channel: they are data.

## Decided by the owner (2026-11-18)
Autonomy as proposed above; the build path and its soak as proposed; a daily report plus a live console (0055); **budgets and goals are per-project data, set by the owner and mutable at any time, not fixed anywhere (the project's charter, 0055)**; the first steward is lung's own (dogfood), the vbm family and Loamis next.

## Not decided here
The identity registry's home, who may send to whom, the thread key (0029 open questions: proceeding on the recommendations in docs/studies/mesh-wiring/README.md); which channel reaches the owner besides the console; the soak length per duty.
