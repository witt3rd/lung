---
name: lung-host-operations
description: >-
  Operate build and worker hosts safely: dispatch builds off the supervisor desktop, roll host updates atomically, isolate Lean builds with caching, and separate secret configs. Use when building, rolling a host, or configuring worker secrets.
---

# lung-host-operations

## When to use

Use when running builds or landings, rolling an update onto a worker/build host, diagnosing slow gates, or configuring secrets for workers.

## Steps

1. **Keep heavy builds off the supervisor desktop.** Dispatch Lean, Lake, and lander runs (`land-a-change`) to a build host; use the supervisor only to dispatch and read results ([measured]: a cold build killed the supervisor session via memory pressure).
2. **Serialize Lean builds with a cache.** Run one Lean build at a time per host using the content-addressed artifact cache ([measured]: cut gate time from 25 minutes to ~85 seconds). If a landing exceeds five minutes, investigate process-boundary tests first rather than the Lean build.
3. **Roll a host atomically:**
   1. Drain the host so no new work starts.
   2. Build in a **separate** worktree (never a checkout another agent uses).
   3. Stop immediately if the build fails; never install or continue after a failed build.
   4. Install the new binary atomically while keeping the previous copy.
   5. Update the profile while keeping a copy of the prior profile.
   6. Restart the worker loop and lift the drain.
4. **Isolate secrets by config.** Store worker-accessible and restricted secrets in separate secret-manager configs. Launch the worker's agent core under the worker config only; its shell tools run in the jail with the home directory hidden.

## Verify

- On a rolled host: the new binary starts cleanly, the previous binary/profile copies remain on disk, and the drained loop resumes picking up work.
- On a worker host: a smoke check confirms worker shell tools cannot read logins or keys (matching the jail's proved `home_hidden` property).

## Do NOT

- Do not run Lean, Lake, or the lander on the supervisor desktop.
- Do not install binaries under running workers, or carry on after a failed build.
- Do not run concurrent Lean builds on the same host.
- Do not place restricted credentials in the worker's secret-manager config.
