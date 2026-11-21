# 0051. Each worker runs in its own scope

Status: accepted (2026-11-17, "as recommended"). Builds on the pool slice's swap cap and `systemd-oomd` (fleet-ops, 2026-11-16 and 17).

## Why

With swap capped at 0 and `systemd-oomd` watching the pool slice, a runaway is killed instead of swapping. But oomd kills the biggest *child cgroup* of the slice, and every worker of a host lived in the pool SERVICE's one cgroup: it killed the whole service. Once on each 6 GB host in an hour (56 and 76 processes). A Tier 1 validation peaks near 5 GB, so a validation plus a few other workers crosses the pressure line on a 6 GB slice, and the cost of the safety net was every worker on the host, not the offender.

## Decision

When the host profile names `scope_slice` (the pool slice, `lung-pool.slice`), `lung-serve` runs each worker as `systemd-run --user --scope --quiet --slice=S lung-work run` (`LungSpec.ServePlan.scopeCommand`). `--scope` registers the process in a new transient scope and then replaces itself with the command, so the pid, the pid file and the process group are the worker's as before and the supervisor is unchanged. oomd then kills the scope with the most pressure: the offending worker, with its orchestrator, agent and lander, and no other.

It is opt-in by host DATA, never a code default: a test or a host without a reachable user manager bus must still run (`scripts/test_serve.sh` pins both, with a fake `systemd-run`). `ServePlan.worker_command_unscoped` and `worker_command_scoped` state the two commands.

## Not done here

Per-scope limits (`MemoryHigh`, `MemoryMax` per worker) are not set: the slice's own caps still apply to the sum. A worker that dies this way is reported lost and redelivered, as before.

## Amended (2026-11-18): the scope's lifetime follows the loop

MEASURED: the scope lives outside the loop unit's control group, so when the loop was killed or restarted its workers survived as orphans (two ran for four hours on one host). The optional host-profile key `scope_bind_unit` (the name of the loop's own unit; DATA, no default) adds `-p BindsTo=UNIT -p After=UNIT` to the scope's command, so that the scope is stopped when the unit stops, fails or restarts (`ServePlan.scopeCommandBound`, `worker_command_bound`; absent, the command is exactly as before: `worker_command_unbound_unchanged`). It binds only when `scope_slice` is also set. `scripts/test_serve.sh` pins both with the fake `systemd-run`.

## Amended (2026-11-19): reaping an orphan stops its scope

MEASURED four times in one evening on three hosts: an orphan worker was "stopped" (TERM to its process group) yet its `lake build` and the `lean` processes lake spawned kept running 30 to 300 minutes in the pool slice at 4 GB each (13 to 14 GB per orphan); memory stall reached 50 to 57 percent and systemd-oomd killed healthy scopes. They are in the worker's scope but not in its process group. So the scope is named by its starter (`--unit=`, `ServePlan.scopeUnitOf`), the name is a typed file of the run record (`scope`), and the re-attach stops it (`ServeReattach.Entry.stopScope`, `stepOf_stopScope_iff`: exactly for an orphan or dead worker with a recorded scope, never for a held one). A sweep (`ScopeSweep`, behind the profile key `orphan_scope_grace_s`, absent = off and said so) stops scopes of the slice that no run record claims after the grace. `lung-serve`'s unspecified mass is re-banked from 23009 to 24098 (the interpreter's `systemctl` calls; every decision is in `spec/`, deciding mass 0). The executables of `lung-dispatch` and `lung-queue` grow by 64 bytes each (the new spec functions are linked into them): re-banked 79484224 to 79484288 and 84932072 to 84932136.

**Amendment 2026-11-21 (the build lock's holder).** A worker declared dead kept a `flock` on the host's build lock for 2.5 hours: its record had no `scope` file (a starter that did not name its scope; systemd named it `run-p<pid>-i<n>.scope`), so the reap's stop list (`ServeReattach.stopScopes`) did not hold it, and the dead worker's `lake build` held the lock that every landing's Tier 1 waited on. `ServeRun.scopeFor` now falls back to the worker's own cgroup under the pool slice (`scopeOfCgroup`); `buildLock` reads the lock's holders from `/proc/locks`, says `build lock held by UNIT for N seconds`, writes `.build.lock.holder` beside the lock and stops a holder no live record owns (`lockPlan_stop_iff`, `lockPlan_dead_stopped`). No timeout of ours. `lung-serve`'s unspecified mass is re-banked from 24098 to 25727 (the interpreter's `/proc` and `stat` reads and one more `systemctl` call; every decision is in `spec/`, deciding mass 0). The executables of `lung-dispatch` and `lung-queue` grow by 64 bytes each (the new spec functions are linked into them): re-banked 79484224 to 79484288 and 84932072 to 84932136.
