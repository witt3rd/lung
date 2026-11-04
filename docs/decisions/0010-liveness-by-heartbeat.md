# 0010. Liveness is proved by heartbeat, never read from a stale window or an endpoint

**Status: accepted (the owner's order, 2026-11-03). Slice 0a is built; 0b and 0c are later slices.**

## Why
On 2026-11-03 every remote fleet worker was dead for hours. The supervisor printed `endpoint: dead` and read it as *idle*; nothing
alarmed. In lung, "not seen" is **never** "idle" and never "ok": the absence of evidence of life is death, and death is loud.

## The beat
Every member runs a **sidecar** (a dedicated thread, not the agent loop), so a long model call cannot silence it. Every period
(10 s) it atomically rewrites `<journal>.beat`: `seq`, wall time (ms), journal record count and head, `progressAt` (when the
count last moved), `open` (a commission is open: true until the clean end; a per-call id is a later refinement), `ended` (written once, by a clean exit only: a killed process cannot).
Liveness = **fresh beat AND the journal lock held** (`<journal>.lock`; the kernel drops it on death, so it cannot lie).

## The states (spec `LungSpec.Heartbeat.state`, a total function of what the observer read)
- **alive**: beat fresh (age < 30 s = 3 periods), lock held, and (no open work, or progress within P).
- **stalled**: beat fresh, lock held, open work, no journal progress for P (default 600 s). Alive but not working: an alarm.
- **dead**: lock not held, or no fresh beat for 30 s.
- **unknown**: no beat file, or an unreadable one. **Unknown is dead**: it alarms exactly like dead and is never idle.
Only a member whose beat says `ended` and whose lock is released is **retired** (exempt); nothing else is, and `unknown` never is.
Theorems: `idle_needs_fresh_beat` (idle only with a fresh beat, the lock held and no open work), `never_idle_when_dead`
(dead and unknown are never idle), `unknown_alarms`, `ls_exit_zero_iff_quiet`.

## Who supervises, and what happens (slices 0b/0c, not built yet)
The chief supervises its stewards and a steward its crews, on its tick, wiring `Watchdog.judge` and `Supervisor.supervise`:
dead => restart from the journal (at most 2), then escalate automatically and plainly ("worker X has been dead since T").
Stalled => steer, then cancel, then escalate (`Delegation` `stall` edge). The supervisor does not decide from its own clock: it reads beats.

## What 0a gives now
`lung-agent ls` prints, per member, lock, state, beat age and progress age, and **exits non-zero if any member is stalled, dead or
unknown and not retired**. `lung-agent retire ID` is the owner's explicit exemption. A reader that cannot read a beat sees no beat: unknown, an alarm. The sidecar ends with the process by any road (`leaving`), so a failed
process cannot linger beating; a process that fails writes no `ended` beat and is dead. An empty index exits 0 (no member was ever registered): the
dead-man (0c) must name the member it expects.

## The external dead-man (slice 0c)
`lung-agent ls --check`, run by a timer *outside* the fleet (a fleet-ops user unit; a second host probing the first), alerts the
owner when the supervisor's own beat is stale or absent. It covers the whole host dying, which no in-fleet supervisor can.

## Consequences
The decision logic is spec (a pure function, proved); the writer and reader are I/O in `Lung.Instances` (a handler, suite in
`scripts/test_heartbeat.sh`). Tests kill a worker (`LUNG_CRASH_AFTER`, and a real SIGKILL) and require "dead, never idle" inside the bound;
a member with no beat is dead, not idle; and a negative self-test shows the gate can fail.
