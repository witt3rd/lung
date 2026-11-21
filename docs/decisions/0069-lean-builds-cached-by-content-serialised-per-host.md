# 0069: Lean builds are cached by content (Lake's artifact cache), serialised per host, and a landing over five minutes is a defect

Status: accepted (2026-11-20; the owner: "something is really broken with these 25 minute times ... we need a real solution ... we have never had this kind of problem before across lung and vbm-* development"). Supersedes the hand-copied warm directory (`post-tier1` and the seeding in `prepare`).

## What was measured
- One Loamis landing spent **1,441 s of a 1,532 s Tier 1 compiling a single module**, `ConsoleSpec.Machines.Action`. Across the 8 recorded builds of that module its best was 82 s and its median 1,205 s.
- On an idle host a COLD build of the whole `ConsoleSpec` library is 95 s; four modules are 80% of it (Action 91 s, Route 82, TaskPlan 68, Board 33; the other twelve under 11 s). In `Action`, the kernel's type checking is 76 of 77 s and two declarations (`invariant_check`, `invariant_check_can_fail`) are all of it: `checkInvariant` does a linear scan of the whole context domain for every step (quadratic).
- The same work cost 15 times more under load: several Lean processes at 2 to 5 GB each on a host with a 15 GB slice thrash the memory, and systemd-oomd killed pool-loop services.
- The hand-copied per-host "warm" directory went stale (each host's copy lagged the others' landings), so it did not help exactly when it was needed.

## Decisions
1. **Lake's content-addressed artifact cache** (`LAKE_ARTIFACT_CACHE=true`, `LAKE_CACHE_DIR` per host, `restoreAllArtifacts := true` in the root package so the `.olean` files are also in the build directories the landing gates read, for vendored libraries too) replaces the warm copy. A module is compiled once per host for a given content and restored everywhere else: a cold build populated it in 95 s, a second fresh checkout at another path restored it in 1 s with 0 modules compiled, on every host; a real landing's Tier 1 went from 1,532 s to 85 s. The cache is written ONLY by the landing gate and the pre-agent `prepare` hook (host side, on trusted base content), never from inside an agent's sandbox: a shared cache that an agent could write would let it poison what the lander trusts.
2. **Lean builds on a host are serialised** with a lock (`flock` on the cache directory) in the gate and in `prepare`: one build at a time, so heavy proofs cannot pile up and thrash.
3. **A landing over five minutes is a defect**, to be measured per module (Lake prints each module's time) and fixed at its cause: here the quadratic membership test in the machine framework (queued as an item with the measurements).
4. The cache directories are data (`LOAMIS_LAKE_CACHE`); copying a cache directory between hosts merges safely (content-addressed).

## What this does not claim
That lung's and the vbm libraries' Tier 1 (150 to 260 s, dominated by the proof replay `leanchecker`, not by compilation) are fixed: the cache removes recompilation, not the replay; that memo remains open. And that the cache is safe against a hostile host: it assumes the lander's host is trusted, as the gate does.

## Correction (2026-11-21): the cause named in decision 3 was inferred and is false
The text above says the slow landing is fixed "at its cause: the quadratic membership test in the machine framework". That was an inference from a profile (two declarations took the kernel's time), not a measurement of the cause. It was then measured on one module at a time: a componentwise-membership domain (no linear scan) took Action from 66 s to 43 s, Route from 58 s to 47 s and TaskPlan from 58 s to 113 s. The cost is the kernel evaluating `machine.step` for every state, context and event; the scan is a minor part. The refactor was reverted (Loamis `docs/experiments/invariant-check-cost.md`). Decisions 1 and 2 stand and are what made the landings fast: the content-addressed cache means the 95 s is paid once per host, and the 1,532 s to 85 s improvement was the cache and the one-build-at-a-time rule, not the framework change. Lesson: measure the cause on ONE module before queuing a refactor of thirteen.

A second finding the same day: the per-host build lock (decision 2) let a dead worker's build hold it for 2.5 hours and starve every other build on the host; a lock needs a known holder and a dead holder must be stopped (queued as its own item).
