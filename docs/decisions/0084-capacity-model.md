# 0084 — Unified Capacity Model Across Fixed and Elastic Pools

- **Status:** Proposed (spec landed; unwired)
- **Date:** 2026-12-03
- **Related:** `0080-state-lives-in-the-database.md`, `0083-lung-is-an-application-framework.md`, `spec/LungSpec/Capacity.lean`

## Problem

Capacity is currently fragmented across three uncoordinated places:
1. `lung.host_profiles.limits->>'slots'` — assumes every execution target is a fixed bare-metal host, and `lung-steward` blindly sums static rows there to compute `free_slots`.
2. `lung.scopes.slot_cap` — caps per-scope concurrency in Postgres, read by cloud dispatchers (`public.lung_ready_queue()`), but ignored by `lung-steward`'s `selectFreeSlotsSql`.
3. Provider runtime ceilings (e.g., Cloudflare Containers `max_instances`, Fly machine limits, K8s replica limits) — exist outside the database and outside the steward's view.

When a cloud deployment had no static `host_profiles` row (or an ad-hoc edit touched it), `lung-steward` saw `free_slots = 0` and stalled, even though an elastic pool with `slot_cap = 3` was ready to run. Conversely, fixed bare-metal hosts that go offline or begin draining must immediately drop to `0` available capacity without manual SQL edits.

## Decision

Model execution capacity formally in `spec/LungSpec/Capacity.lean` as a **single unified algebra** over two pool kinds and the fractal Scope DAG:

1. **Two pool kinds (`PoolKind`):**
   - `fixed (hostId) (slots) (heartbeatFresh) (draining)`: A persistent host (bare-metal LAN box, VM). Contributes `slots` iff `heartbeatFresh = true ∧ draining = false`, else `0` (fails closed).
   - `elastic (poolId) (minSlots) (maxSlots) (enabled)`: An on-demand pool (Cloudflare Containers, Fly, K8s) where workers are spawned per item and do not exist when idle. Contributes `maxSlots` iff `enabled = true`, else `0`.
2. **Scope-DAG monotonic cap (`chainRemaining`):**
   - Every dispatch target carries its ancestor chain `[scope, parent, ..., root]` in `lung.scopes`.
   - Each scope's remaining headroom is `if enabled then slotCap - active else 0`.
   - The chain's effective cap is the minimum remaining headroom across every ancestor. An empty chain or any disabled ancestor fails closed to `0`.
3. **Single effective dispatch budget (`effectiveDispatchBudget`):**
   - `min (chainRemaining chain) (fleetAvailable pools requiredLabels)`.
   - Proved invariants:
     - `empty_chain_fails_closed` and `disabled_ancestor_fails_closed`
     - `fixed_stale_zero`, `fixed_draining_zero`, `elastic_disabled_zero`
     - `effective_le_every_ancestor`: no child scope can ever exceed any ancestor's remaining cap
     - `effective_le_fleet`: dispatch never exceeds available fixed + elastic pool slots matching `requiredLabels`
     - `admit_respects_all_caps`: admitting `n` items preserves `active + n ≤ slotCap` for every ancestor scope and `n ≤ fleetAvailable`
4. **One projection, all consumers:**
   - A Postgres table `lung.capacity_pools` (migrated via `pgroll`) + `lung.capacity_projection(scope_id, required_labels)` becomes the single source of truth read by `lung-steward`, `lung-dispatch`, cloud Worker dispatchers, and `@lung/ui`.
   - No consumer sums `host_profiles.limits->>'slots'` directly, and no operator hand-edits `host_profiles` to adjust capacity.

## Rollout (Branch by Abstraction, Decision 0081)

1. **This commit (unwired spec):** `docs/decisions/0084-capacity-model.md` + `spec/LungSpec/Capacity.lean` with full proofs and non-vacuity witnesses.
2. **Next slice (schema + projection):** `pgroll` migration adding `lung.capacity_pools` (`fixed` | `elastic`, labels, heartbeat/drain/max_slots) and `lung.capacity_projection()`.
3. **Wiring slice:** Switch `lung-steward` (`selectFreeSlotsSql`), `lung-dispatch`, cloud Worker `lung_ready_queue()`, and `@lung/ui` to `lung.capacity_projection()`, deleting the legacy `host_profiles.limits->>'slots'` sum in the same commit.
