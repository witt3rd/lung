# 0086 — Single Gateway Core over Typed Ports (Zero LAN vs. Cloud Drift)

- **Status:** Accepted (slice 1 landing now)
- **Date:** 2026-12-05
- **Related:** 0007 (system proof architecture & ports), 0068 (Lean-first UI), 0080 (state in Postgres), 0083 (Lung as an Application Framework)

## Context

Previously, `lung` maintained two separate HTTP gateway implementations serving `@lung/ui`:
1. `gateway/server.ts` (~7,900 lines) for local LAN fleets, containing hand-written SQL and JSON field remapping.
2. `ui/src/lib/server/edge-gateway.ts` (~1,150 lines) + Postgres RPCs (`pool/migrations/0018..0025`) for Cloudflare Workers + Supabase cloud deployments.

This caused recurring drift: fields added in one path (`goal.project_id`, `users.v1.channel_links`, `today.v1.in_flight.project`, `item.v1` for synthetic `plan-*` tasks, `flight.v1`, `queue.v1.block_digest`) silently broke or diverged in the other deployment.

## Decision

1. **One canonical gateway core (`@lung/ui/server` `handleLungGateway`):** Every view (`/v1/views/*`), command (`/v1/commands/*`), and authz check runs through the single shared handler in `ui/src/lib/server/edge-gateway.ts` backed by the single canonical Postgres RPC contract (`public.lung_gateway_view`, `public.lung_gateway_*` in `pool/migrations/`).
2. **Only the edge ports are injected (`EdgeGatewayConfig`):**
   - **DB RPC port (`rpc`):** Cloud uses Supabase PostgREST (`fetch`); LAN injects a `psql` port calling the exact same `public.lung_*` functions directly.
   - **Auth port (`authenticate`):** Cloud verifies Supabase OAuth JWTs; LAN injects local/tailnet principal resolution.
   - **Tail port:** Cloud streams ClickHouse telemetry; LAN streams ClickHouse or local SSH journal tail.
   - **Attachments port:** Cloud uses Cloudflare R2; LAN uses local filesystem or R2.
3. **Contract:** Migrate `gateway/server.ts` onto `handleLungGateway` with injected LAN ports and delete the duplicate hand-written SQL/JSON view handlers at zero references.
