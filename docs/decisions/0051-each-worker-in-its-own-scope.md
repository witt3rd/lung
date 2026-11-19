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
