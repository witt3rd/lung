# Shared Lung Ops UI (4 of 4): Packaging for Reuse by New Projects

Status: design study (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.
Companion to [Part 1: The Gateway Contract](gateway.md), [Part 2: Components, Extraction Map, and Family Home](components.md), and [Part 3: First Slices and Rollout Plan](plan.md).

This document answers how other projects (**Product A**, **Product B**, and any new service) receive the complete oversight experience—database, gateway, and UI components—through typed data and one command, governed by Decision 0062 (**core first, then the family, then the product**) and the Rule of Two.

> **Visibility note:** Because repository visibility (`public` vs `private`) could not be verified from this environment, this document uses generic placeholders (**Product A**, **Product B**) rather than naming specific products or repositories.

---

## 1. Layers: Placement, Rationale, and Hub Cards

Applying Decision 0062 in order: (1) Lean core/`Std` first; (2) `vbm-*` family library in `witt3rd/vbm` when a second independent consumer exists; (3) `lung` product part when coupled to lung's queue/telemetry/gateway; (4) per-project part when specific to one product's domain or shell.

*(Note: `docs/plan/70-components.md` and `witt3rd/vbm` `lib/*/card.toml` were not present on disk in this worktree; the `card.toml` format below follows `vendor/vbm-{json,llm,simd}/card.toml`.)*

| Artefact | Placement | Reason | Hub `card.toml` |
|---|---|---|---|
| **Plan-state specs** (`PlanState`, `Backlog`, `StewardPlan`, `FleetProject`, `FlightRecord`, `ChatTrace`, `RegisterView`) | **Split:** generic work-DAG & plan lifecycle in **family library** (`vbm-work`); lung queue/telemetry projections in **lung product part** (`spec/LungSpec/`) | `Backlog` / `PlanState` lifecycle (`proposed -> active -> completed`) is general to any work tracker (`vbm-work` already exists in `.land/pins.lock`). `FleetView`, `FlightRecord`, `ChatTrace`, and `RegisterView` project lung's `pgmq` queue, `PoolEvent`, and `Charter` tables. | `vbm-work` (existing family library: `kind = "library"`, `license = "Apache-2.0"`). Lung-specific projections remain in `lung`. |
| **Gateway contract & view envelope** (`*.v1` envelope, `POST /v1/commands`, `Refusal`, `ChatTrace` SSE, `Away.surfaced`) | **Lung product part** (`spec/LungSpec/Gateway.lean`, `gateway.md`); domain view registrations are **per-project data** | Encodes lung's closed 9-view / 9-command operational contract and single-inbox semantics. Should a second non-lung product later need the generic envelope + idempotency bus without lung's queue, that core would incubate as `incubating: candidate vbm-gateway`. | None in `witt3rd/vbm` (ships with `lung`). |
| **UI state machines (WASM / Lean-to-TS)** (18 domain-free `ConsoleSpec` machines + presentation theory `Question`/`Section`/`Page`/`Domain`/`Site` + TS/vector generator) | **Family library** (`lib/vbm-ui/` in `witt3rd/vbm`) | Zero `lung.*` or product imports; already has 3 consumers (local fleet oversight app, Product A, Product B). Product-specific page machines stay **per-project**. | `name = "vbm-ui"`<br>`scope = "Domain-free Lean 4 UI interaction state machines, presentation theory, TS/vector generator, and Svelte 5 primitives."`<br>`kind = "library"`<br>`status = "incubating"` (becomes `"live"` at `v0.1.0`)<br>`license = "Apache-2.0"`<br>`consumers = ["lung", "product-a", "product-b"]`<br>`[links] docs = "lib/vbm-ui/docs"` |
| **Typed client** (`types.generated.ts`, `client.generated.ts`, `vectors.generated.json` — `LungGatewayClient`) | **Lung product part** (`packages/lung-ui/src/generated/` in `lung`, tagged `lung-ui/vX.Y.Z`) | Generated directly from `LungSpec.Gateway` and `LungSpec.JsonView` (handles `spentPico` decimal strings/`bigint`, `idempotency_key`, two-phase `Confirmation`, `chat.v1` SSE). Per-project domain views generate their own sub-decoders. | Packaged inside `lung-ui` in `lung` (not a `vbm-*` hub card). |
| **Svelte component package** | **Split:** headless primitives & `agent-elements` in **family library** (`lib/vbm-ui/svelte/`, `@vbm/ui`); lung ops views in **lung product part** (`packages/lung-ui/`, `@lung/ui`); host shell & `--lung-*` tokens **per-project** | `@vbm/ui` (`ChatThread`, `ToolCallCard`, `ReasoningBlock`, `CommandPalette`, `ConfirmationDialog`, `ToastRegion`, `Disclosure`, `TerminalView`) is domain-free and built on `@ui-sdk/svelte`. `@lung/ui` (`FleetBoard`, `QueueTable`, `FlightTimeline`, `SpendSummary`, `RegisterTree`, `DecisionCard`, `AskAnswerForm`) binds directly to `*.v1` lung views. | `@vbm/ui` is part of the `vbm-ui` card above; `@lung/ui` ships from `lung` (`lung-ui/vX.Y.Z`). |
| **Gateway program** (`lung-gateway` native binary + Cloudflare `workerd` Worker with `wasm32` pure closure + Telegram adapter) | **Lung product part** (`impl/Lung/Gateway*` + `gateway/` in `lung`) | Binds `QueueDBPort`, `TypedStatePort`, `TelemetryPort`, `EvidencePort`, authenticates callers to `Actor`, and runs proved `LungSpec` functions. Projects configure it by data, never by forking. | Ships with `lung` (no hub card). |
| **DDL and migrations** (`pool/sql/lung.sql`, `pool/sql/plan.sql`, `LungSpec.Migrations`, RLS policies) | **Lung product part** (`spec/LungSpec/Migrations.lean` + `migrations/` in `lung`); product business tables are **per-project** | Identical schema, migrations, and RLS run on both local LAN Postgres and managed cloud Postgres (`0080`). Each product's own application tables live in its own migrations. | Ships with `lung` (no hub card). |

---

## 2. Tenancy: Isolation, Scoped Credentials, and Cross-Project Visibility

### 2.1 Shared Postgres (`project_id` / `tenant_id`) vs. Database-per-Tenant

What `docs/studies/state-db/schema.md` (§4, §5.2) already provides:
- **Relational hierarchy:** `tenants` -> `organisations` -> `portfolios` -> `projects` using immutable UUIDv7 keys (soft-archived via `status`, never recycled).
- **Mandatory scope columns:** Every tenant- and project-scoped table carries `tenant_id uuid NOT NULL` (and `project_id uuid` where project-scoped).
- **Portable Row-Level Security (RLS):** Enabled and forced (`ENABLE ROW LEVEL SECURITY; FORCE ROW LEVEL SECURITY`) on all state tables. A single portable policy reads transaction-local settings:
  ```sql
  SELECT set_config('app.tenant_id', $tenant_id::text, true);
  SELECT set_config('app.project_ids', $project_ids, true);
  SELECT set_config('app.actor_role', $role, true);
  ```
  On managed Postgres with JWT claims, `app.current_tenant_id()` falls back to `auth.jwt()->>'tenant_id'`, keeping one policy definition across LAN and cloud.

**When to share vs. separate:**
- **Shared Postgres with `tenant_id` / `project_id` RLS (default for one operator's projects):** Allows multiple projects (e.g., `lung`, Product A, Product B) to share fleet capacity (`freeSlots`), cross-project dependencies (`cross_project_deps`), and portfolio views (`fleet.v1` with `project: null`).
- **Dedicated Postgres per cloud tenant:** Supported with **zero schema or code changes** (`0080`: identical DDL, migrations, and `StatePort`; only the connection pointer differs). Chosen when an external cloud tenant requires physical isolation, independent backups/PITR, or separate billing.

### 2.2 What the Gateway's Scoped Credential Must Enforce

- **Non-superuser role:** `lung-gateway` connects as a plain role (`lung_gateway` / `lung_view`), never superuser and never table owner (so `FORCE ROW LEVEL SECURITY` always applies).
- **Least-privilege permissions:** `SELECT` on state/queue views, `EXECUTE` on `lung.send`, `answerAsk`, and `holds` transitions—**never** DDL, **never** `lung.claim` / `lung.finish` (worker-only), and **never** root provisioning secrets (`0070` Amendment C/2).
- **Fail-closed transaction binding:** Every request authenticates the caller to `Actor = { id, role, scopes: List TenantProjectScope }`, verifies the requested `(tenant, project)` is in `Actor.scopes`, and sets `app.tenant_id` / `app.project_ids` / `app.actor_role` inside the transaction before any query runs. Unmapped users fail closed (`403 unauthorized`).

### 2.3 What a Cloud Tenant Needs

1. A `tenants` row and `principals` / identity mappings for its users.
2. A scoped Postgres role or JWT claim binding `tenant_id`.
3. A scoped ClickHouse read-only user filtered by `tenant_id` (primary sort key `(tenant, ts)`).
4. A scoped R2 read-only prefix token for `flight.v1` logs and `chat.v1` journals.
5. An isolated OpenRouter workspace/key and Credential Broker scope if financially separate (`onboarding.md` §4).

### 2.4 Who May See What Across Projects

Visibility is the intersection of `Actor.role` (`viewer | operator | admin | owner`) and `Actor.scopes`:
- **Portfolio-wide `Actor` (same `tenant_id`, multiple `project_id`s in `scopes`):** Can query `fleet.v1`, `queue.v1`, `costs.v1`, `decisions.v1` with `project: null` to see the combined portfolio, and drill into any authorized project.
- **Single-project `Actor`:** `app.project_ids` contains only that project's UUID; RLS hides all other projects' items, briefs, asks, and journals.
- **Cross-tenant:** Strictly zero visibility across `tenant_id` boundaries in Postgres (RLS), ClickHouse (`WHERE tenant_id = ...`), and R2 (prefix token).
- **Cross-project dependencies:** Exposed only through the narrow `SECURITY DEFINER` function `lung.upstream_status(p_project_id, p_kind, p_ref)`, which returns `(satisfied, satisfied_at)` without leaking upstream briefs, secrets, or items.

---

## 3. Extension: Adding Domain Views and Commands Without Forking

### 3.1 Mechanism: Namespaced, Product-Registered Views

The nine core lung views (`*.v1`) remain a closed, versioned set in `lung`. A project adds domain-specific views without forking `lung` or `lung-ui` by registering **namespaced domain views**:

- **Route & Naming:** `GET /v1/views/domain.<product_ns>.<view_name>.v<N>?tenant=...&project=...`
- **Registration:** Declared in the project's `ServiceDecl` / `domain_views` registry (pointing to the product's read-only view provider: an HTTP/Service Binding endpoint or registered SQL/wasm projection).
- **Same Envelope (`gateway.md` §1):** Every domain view returns the exact canonical envelope:
  ```json
  {
    "view": "domain.<product_ns>.<view_name>.v1",
    "tenant": "<tenant_id>",
    "project": "<project_id>",
    "as_of_ms": 1763800000000,
    "freshness": "live | snapshot",
    "data": { ... }
  }
  ```
- **Same Fail-Closed Decoding:** `lung-gateway` validates the outer envelope, `Actor` role/scope, and `tenant`/`project` match. On the client, `LungGatewayClient.getDomainView(viewId, params, decoder)` passes `data` through the product's Lean-generated fail-closed decoder (returning typed `Refusal` codes on missing fields, wrong types, or `unknownVersion`—never defaulting).
- **Same Inbox-Message Commands:** Domain views are **read-only**. Any action triggered from a domain view submits to `POST /v1/commands` using the existing closed command set (`submit`, `answer_decision`, `hold`, `send_chat`, `steer`), carrying `idempotency_key` and two-phase `Confirmation` when consequential. No per-product mutation endpoints are added to the gateway.

### 3.2 Worked Examples

#### Example 1: Product A (Field Operations Service)
- **Domain View (`domain.field_ops.parcel_status.v1`):**
  ```json
  {
    "view": "domain.field_ops.parcel_status.v1",
    "tenant": "t_01J...",
    "project": "p_product_a",
    "as_of_ms": 1763800123000,
    "freshness": "live",
    "data": {
      "parcels": [
        {
          "parcel_id": "P-42",
          "status": "needs_audit",
          "moisture_millionths": 185000,
          "last_sensor_at_ms": null,
          "season_cost_pico": "4200000000000"
        }
      ]
    }
  }
  ```
  - Rendered using `@vbm/ui` (`Page`, `Section`, `DataTable`) with Product A's own Lean-generated `ParcelStatus` decoder (`null` renders as `"—"`, `season_cost_pico` decoded to `bigint`).
- **Command from View:** Clicking **"Schedule Soil Audit"** calls `POST /v1/commands` with:
  ```json
  {
    "version": 1,
    "tenant": "t_01J...",
    "channel": "web",
    "idempotency_key": "web:01J...",
    "actor": { "id": "u_admin", "channel_user": "sub_123" },
    "confirmation_token": null,
    "command": {
      "kind": "submit",
      "project": "p_product_a",
      "profile": "field-auditor",
      "intent": "Run soil audit on parcel P-42",
      "done_when": "Audit report recorded in Postgres",
      "keys": ["parcel:P-42"]
    }
  }
  ```

#### Example 2: Product B (Cooperative / Settlement Service)
- **Domain View (`domain.coop.settlements.v1`):**
  ```json
  {
    "view": "domain.coop.settlements.v1",
    "tenant": "t_01J...",
    "project": "p_product_b",
    "as_of_ms": 1763800456000,
    "freshness": "snapshot",
    "data": {
      "batches": [
        {
          "batch_id": "B-2026-11",
          "quorum_millionths": 750000,
          "total_payout_pico": "125000000000000",
          "pending_decision_id": "ask_01J..."
        }
      ]
    }
  }
  ```
- **Command from View:** Clicking **"Approve Settlement Batch"** submits `POST /v1/commands` with `command: { kind: "answer_decision", decision_id: "ask_01J...", choice: "approve_batch" }`. Because settlement approval is consequential, the gateway enforces two-phase `Confirmation` (`confirmation_required` -> user confirms nonce -> inbox wake sent to the waiting steward).

### 3.3 Gateway Version Rule When a Product View Changes

1. **`.v1` is immutable:** Breaking changes (removing/renaming fields, changing field types or units) or semantic changes require a new version (`domain.<ns>.<name>.v2`).
2. **Fail-closed on unknown version:** Requesting an unregistered `.vN` returns a typed `Refusal` (`400` / `unknownViewVersion`); the gateway never coerces `.v1` into `.v2`.
3. **Expand-and-contract:** `.v1` and `.v2` may both be registered while clients migrate; `.v1` is removed only at zero references, and the product regenerates its `types.generated.ts` and `vectors.generated.json` on each version bump.

---

## 4. Adoption: Exact Steps and Data for a New Project

### 4.1 One-Time Account Prerequisites (Human, Once per Org)
Per `docs/studies/cloud-parity/onboarding.md` §3:
1. Install the Forge App (GitHub App: `Contents: RW`, `Metadata: RO`, webhooks off) and store its App ID + private PEM in the root secret store.
2. Create the model provider workspace + management key + daily guardrail.
3. Provision Postgres (`pgmq`), ClickHouse user, and R2 bucket (or LAN equivalents).
4. Register the owner's `principal_id` and channel binding in `principals`.

### 4.2 Project Data Inputs (Zero Secrets Inline)
1. **Service Declaration (`service.json`):** Typed `LungSpec.ServiceDecl` JSON naming `tenant`, `organisation`, `portfolio`, `project` (`slug`, `kind`, `repository`), `charter` (`owner_principal`, `budget`, `fuse_pico`, `wall_seconds`, `autonomy_cap`), `provider` routes, `secrets` ref, `steward` identity, and `execution` pool.
2. **Database Pointer:** Endpoint + secret reference for the shared Postgres instance.
3. **Scoped Credentials:** Non-superuser `lung_gateway` DB role + read-only ClickHouse/R2 tokens (never root secrets).
4. **UI Shell Config (if embedding in a product SvelteKit app):** `.land/pins.lock` entries for `vbm-ui` and `lung-ui`, plus `--lung-*` CSS custom properties.

### 4.3 The One Command
```sh
lung-onboard service.json
```
`lung-onboard` runs a read-only fail-closed preflight (schema validation, `schema_migrations` checksum check, port/credential probes, slug collision check), then atomically upserts `tenants` / `organisations` / `portfolios` / `projects` (UUIDv7), `charters`, `identities`, `project_assignments`, `impact_policy`, and the scoped RLS role, and enqueues the initial `pgmq.send` wake for the project steward (`onboarding.md` §2).

If the project mounts the UI inside its own SvelteKit app, it also runs `land-pin vendor` to populate `vendor/vbm-ui` and `vendor/lung-ui` and mounts `/admin/ops/*` behind an `Actor.role === 'admin' | 'owner'` guard with `setGatewayClient(client)` and its `--lung-*` tokens.

### 4.4 What It Gets on Day One (Zero Product Views)
With zero custom code or domain views written, the new project immediately has:
- All **9 core views** (`fleet.v1`, `queue.v1`, `flight.v1`, `costs.v1`, `health.v1`, `decisions.v1`, `backlog.v1`, `reports.v1`, `chat.v1`) plus `register.v1`.
- All **9 inbox commands** (`cancel`, `retry`, `resubmit`, `hold`, `submit`, `answer_decision`, `approve_confirmation`, `send_chat`, `steer`) with `idempotency_key` deduplication and two-phase `Confirmation`.
- The **`ChatDrawer`** (`chat.v1` SSE UI Message Stream) and **Telegram adapter** (`Away.surfaced` urgency filtering).
- Full **host theming** via `--lung-*` CSS custom properties.

---

## 5. Upgrades

| Shared Part | Upgrade Mechanism | Verification / Safety Gate |
|---|---|---|
| **UI & Spec Libraries** (`vbm-ui`, `lung-ui`) | Pinned, signed subtree releases in `.land/pins.lock` (`land-pin update <name>`), source-vendored into `vendor/vbm-ui/` and `vendor/lung-ui/`. | `.land` verifies signature, commit SHA, and tree hash; Vite compiles `.svelte` runes with the host's single Svelte 5 runtime. |
| **DDL & Migrations** (`LungSpec.Migrations`) | Numbered SQL files (`migrations/0001_*.sql`) emitted from Lean with SHA-256 checksums; applied by the chosen migration runner against `schema_migrations`. | Fail-closed startup check: every binary refuses to start if `schema_migrations` `(version, checksum)` does not match. Non-additive changes require `floor-unrecoverable` owner authorization. |
| **Typed Client & Vectors** (`types.generated.ts`, `client.generated.ts`, `vectors.generated.json`) | Regenerated directly from `LungSpec.Gateway`, `ConsoleSpec`, and product domain specs. | Tier 1 checks freshness (regenerate and diff) and runs `vectors.generated.json` in `vitest`/`jsdom` + `workerd` for byte-equality with native Lean. |
| **Gateway Program** (`lung-gateway`) | Local: binary roll (`roll-host`). Cloud: immutable digest-pinned Worker / container deploy running the `wasm32` pure closure. | Gateway conformance suite (`gateway.md` §6) must pass before deploy. |

---

## 6. Order of Extraction (Rule of Two, First Slice of Each)

Nothing is extracted before a second consumer needs it:

1. **Step 1 — Local Fleet Oversight App in `lung` (Consumer 1):**
   - *First slice:* `plan.md` Slice 1a–1c (~150 LOC each): read-only local `lung-gateway` (`fleet.v1`, `register.v1` via `RegisterView.toJson --json`) + minimal Svelte 5 shell in `lung/ui/`.
   - *Followed by:* Slices 2–8 (`queue.v1`, `costs.v1`, `decisions.v1`, `flight.v1`, commands, `chat.v1`).
2. **Step 2 — Extract `vbm-ui` to `witt3rd/vbm` (`lib/vbm-ui/`):**
   - *Trigger:* Consumer 1 (`lung/ui/`) and Consumer 2 (Product A's console) both need the 18 `ConsoleSpec` machines and `agent-elements`/kit primitives.
   - *First slice:* Tag `vbm-ui/v0.1.0` with `Confirmation`, `Toast`, `Copy`, `Disclosure`, and the TS/vector generator; vendor into `lung` and Product A; delete Product A's local duplicates at zero references.
3. **Step 3 — Package `lung-ui` and Adopt in Product A (`/admin/ops/*`):**
   - *Trigger:* `lung/ui/` ops views are proven across Slices 1–8 and Product A replaces its local ops pages + custom Ask gateway (2nd consumer of lung ops).
   - *First slice:* Tag `lung-ui/v0.1.0` (`packages/lung-ui/`) with `LungGatewayClient`, `FleetBoard`, and `QueueTable`; mount behind `admin`/`owner` in Product A; delete Product A's custom Ask gateway and direct `lung.*` DB proxies at zero references.
4. **Step 4 — `wasm32` Gateway Parity (`vbm-rt` bignum + `vbm-json` closure):**
   - *Trigger:* Cloud gateway deployment on `workerd` without Node.js.
   - *First slice:* Freestanding `lean_nat_big_*` in `vbm-json/runtime/rt.c` differentially tested against `libleanrt`, plus migrating `FleetView` from `Lean.Data.Json` to `LeanJson.Value`.
5. **Step 5 — Second Independent Product Adoption (Product B) + `lung-onboard`:**
   - *Trigger:* Product B onboards via data + one command.
   - *First slice:* Run `lung-onboard product-b.json`, vendor `vbm-ui` and `lung-ui`, mount `/admin/ops/*` with Product B's `--lung-*` tokens, and verify zero Product A coupling.
6. **Step 6 — Domain View Extension (`domain.<ns>.<view>.v1`):**
   - *Trigger:* Product A or Product B needs its first product-specific view inside the shared shell.
   - *First slice:* Add `domain.<ns>.<name>.v1` routing + envelope validation to `LungSpec.Gateway` and `LungGatewayClient.getDomainView`, exercised by one Product A view.

---

## 7. Risks and Open Questions for the Owner

### Risks
1. **Premature extraction before real use:** Extracting `lung-ui` before Slices 1–8 exercise the ops views in `lung` risks encoding Product A's assumptions into shared components. *Mitigation:* strictly hold Step 2/3 until Slices 1–8 prove the props.
2. **RLS bypass via privileged gateway role:** Connecting `lung-gateway` as a table owner or superuser would silently bypass `FORCE ROW LEVEL SECURITY` and leak across `tenant_id` / `project_id`. *Mitigation:* non-superuser `lung_gateway` role + `StatePortCheck` RLS isolation tests in Tier 1.
3. **Wasm bignum / `Lean.Data.Json` migration blocking early adoption:** Waiting for all 10 pure modules to leave `Lean.Data.Json` would delay desktop and Product A oversight. *Mitigation:* Steps 1–3 use the native `lung-gateway`; `workerd` `wasm32` lands in Step 4.
4. **Domain views growing side-channel mutations:** Allowing a `domain.<ns>.*` provider to accept `POST` mutations would bypass `Confirmation`, `idempotency_key`, and the single inbox. *Mitigation:* enforce read-only (`GET` only) domain view providers in the gateway conformance suite.
5. **Svelte 5 / `@ui-sdk/svelte` version skew across source-vendored hosts:** Mismatched runes compiler or peer versions across host apps. *Mitigation:* declare strict `peerDependencies` in `vbm-ui`/`lung-ui` and verify in Tier 1 `jsdom` tests.

### Open Questions for the Owner
1. **Tenancy topology for the first two products:** Should Product A and Product B share one Postgres instance isolated by `tenant_id` / `project_id` RLS, or does either require a physically separate Postgres database?
2. **Domain view provider runtime:** Should `domain.<ns>.<view>.v1` providers run as product-owned HTTP/Service Binding endpoints called by `lung-gateway`, or as product-compiled `wasm32` modules loaded by the gateway?
3. **Cross-project portfolio access:** Which `Actor` identities should hold portfolio-wide `scopes` (`fleet.v1` with `project: null`) versus strictly single-project `scopes`?
4. **Repository home for `lung-ui`:** Confirm creating `lib/vbm-ui/` in `witt3rd/vbm` at Step 2, and whether `lung-ui` remains a tagged subtree in `witt3rd/lung` permanently or graduates to its own repository later.
