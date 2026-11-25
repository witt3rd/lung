# Shared Lung Ops UI (3 of 3): First Slices and Rollout Plan

Status: rollout plan (documents only, 2026-11-24). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.
Companion to Part 1 (`docs/studies/shared-ui/gateway.md`) and Part 2 (the UI component and generated-artefact specification; see §8 for what was not present on disk when this was written).

---

## 0. Priority and Guiding Constraints (2026-11-24)

1. **A real running thing early.** No long chain of unwired specs before something usable sits on the owner's desktop. The plan layer is already live in Postgres (`pool/sql/plan.sql`: `lung.goals`, `lung.initiatives`, `lung.items`, `lung.item_deps`, `lung.asks`, `lung.ask_answers`, `lung.steward_cursors`), and `lung-queue register` (`LungSpec.RegisterRun`, `LungSpec.RegisterView`) plus `lung-queue fleet-view TENANT` (`LungSpec.FleetViewRun`) already run over those rows.
2. **Local fleet oversight app first, read-only first.** The first slices deliver a working local oversight console over the live pool database:
   - what is queued and what is in flight (host, item, age)
   - spend (by class and project)
   - what blocked and why
   - the work register (goals and initiatives with status)
   - what needs the owner's decision (open asks from `lung.asks`)
   All through the gateway's typed views—never a direct database connection from the browser or SvelteKit client.
3. **Commands second, through the one inbox.** Once the read-only oversight app is running on the owner's desktop, write actions (`answer_decision`, `cancel`, `resubmit`, `retry`, `hold`, `submit`, `send_chat`, `steer`) land one by one as inbox messages/typed events with preconditions and `Confirmation`.
4. **Extract only what was needed twice.** Shared UI components are *extracted* from what the local fleet oversight app proved useful, then consumed by the first host product (Loamis, mounted as an admin-only feature) and a second independent consumer to prove generality (rule of two, decision 0062).
5. **Small slices (~150 lines of production code each).** Every slice lands green on `main`, leaves everything working, and deletes what it replaces at zero references.
6. **Generic and open source.** Nothing in `spec/`, `impl/`, `pool/`, `scripts/`, or UI packages names a host, network address, project, forge owner, person, or chat service; all of those are data or ports.

---

## 1. The First Slice: Smallest Live Local Fleet Oversight UI

**Goal:** A real Svelte 5 + Vite/SvelteKit app running on localhost against the live pool database, showing the live fleet and open asks through the typed gateway—nothing mocked, no direct DB access from the UI.

### What already exists to build on
- `lung-queue fleet-view TENANT` (`spec/LungSpec/FleetViewRun.lean`, `spec/LungSpec/FleetProject.lean`) emits canonical JSON with sections `portfolio`, `workers`, `alerts`, `queue`, `trend`, `digest`.
- `lung-queue register` (`spec/LungSpec/RegisterRun.lean`, `spec/LungSpec/RegisterView.lean`) reads `lung.goals`, `lung.initiatives`, and `lung.asks` (`status = 'open'`).
- `pool/sql/lung.sql` (`lung.snapshot`, `lung.outcomes`, `lung.hold`) and `pool/sql/plan.sql` (`lung.goals`, `lung.initiatives`, `lung.asks`).

### Slice 0a–0c: Breaking the First Slice into ~150-Line Worker Units

Because a full gateway + Svelte shell + view adapter exceeds ~150 lines if combined, Slice 1 is three sequential ~150-line landings, each independently testable and green:

| Unit | Language / Area | Files Added / Changed | What It Does (~150 lines) | What It Deletes / Replaces |
|---|---|---|---|---|
| **Slice 1a: Read-only Gateway (`fleet.v1` + `register.v1` / `decisions.v1` preview)** | Lean or thin local HTTP boundary (`impl/` or `gateway/`) | `impl/Lung/GatewayHttp.lean` (or thin local Node/TS boundary calling `lung-queue fleet-view` and `lung-queue register --json`), `scripts/test_gateway_read.sh` | Exposes `GET /v1/views/fleet.v1` and `GET /v1/views/decisions.v1` (wrapping `fleet-view` + typed JSON output of `lung.goals`/`lung.initiatives`/`lung.asks`) with canonical JSON envelope (`docs/studies/shared-ui/gateway.md` §1) and scoped read-only DB role. | Replaces ad-hoc `lung-queue fleet-view \| jq` shell one-liners. |
| **Slice 1b: Typed Register JSON (`RegisterView.toJson`)** | Lean (`spec/` + `impl/`) | `spec/LungSpec/RegisterView.lean` (add canonical JSON encoder for `GoalRow`, `InitiativeRow`, `AskRow`), `impl/Lung/PoolQueue.lean` (`--json` flag on `register`) | Emits canonical, deterministic JSON for goals, initiatives, and open asks so the gateway serves typed data rather than parsing `lung-queue register` prose. (Strict rule: never parse text written for a reader.) | Eliminates any temptation to parse `register` text output. |
| **Slice 1c: Local Svelte 5 Fleet Shell (`ui/`)** | TypeScript / Svelte 5 (`ui/` area) | `ui/package.json`, `ui/src/routes/+page.svelte`, `ui/src/lib/gateway.ts`, `ui/src/lib/FleetSummary.svelte` | Mounts Svelte 5 + UI SDK headless primitives + Tailwind/shadcn-style tokens; fetches `fleet.v1` and `register.v1` from the local gateway; renders: (1) **In-flight workers** (`workers` section: host, item, age/idle_seconds), (2) **Queue & blocks** (`queue` + `alerts` sections), (3) **Spend summary** (`portfolio.spent_pico` formatted from pico-dollars), (4) **Register & open asks** (goals, active initiatives, open `lung.asks`). | First live desktop oversight surface; replaces manual `psql` + `lung-queue` terminal polling. |

**Definition of Done for Slice 1:**
- `lung-gateway` (local) serves `GET /v1/views/fleet.v1` and `GET /v1/views/register.v1` over a scoped read-only Postgres role.
- Opening `http://localhost:<port>` shows live `lung.snapshot`, `lung.outcome`, `lung.goals`, `lung.initiatives`, and `lung.asks` rows from the real pool database, auto-refreshing via `FleetView.diff` or polling.
- Zero database credentials in browser/UI code; zero prose parsing.

---

## 2. Ordered Next Slices (Measured Value After Each Landing)

Each slice is ordered by **what the owner can do right after it lands that they could not do before**, keeping dependencies linear and each unit ~150 lines.

| Order | Slice | Backing View / Command (`gateway.md`) | Spec vs TS / Boundary | What the Owner Can Do Next (Measured Capability) | What Is Deleted / Retired |
|---|---|---|---|---|---|
| **2** | **Queue & Block Drill-Down + Spend by Class/Project** | `queue.v1`, `costs.v1` (tail from `lung.outcome` + `routeClass`) | Spec (`Metrics` / `FleetProject` spend breakdown by `routeClass` + `project`) -> Gateway route -> Svelte `QueueTable` & `SpendBreakdown` | See every `ready`, `held`, `claimed`, `blocked`, and `landed` item with typed `RunFailedCause`, and see exact pico-dollar spend grouped by **project** and **model class** (closing telemetry gap G4). | Manual `lung-queue blocks` + `psql` ad-hoc spend queries. |
| **3** | **Open Asks & Register Detail Page** | `decisions.v1` (`lung.asks`, `lung.ask_answers`) + `backlog.v1` | Spec (`PlanState` read projection) -> Gateway route -> Svelte `AsksList` & `RegisterBoard` | Inspect each open ask's `question`, `reason_code`, `why_yours`, `worst_consequence`, `options`, `silence_default`, and linked initiative/goal status—prioritised by `priority_rank`. | Reading `docs/scorecard.md` "Questions for the owner" or querying `lung.asks` by hand. |
| **4** | **Run Flight Record & Verbatim Logs** | `flight.v1` | Spec (`FlightRecord.reconstruct`) -> Telemetry/Evidence port (`ClickHouse` / local `$LUNG_HOME/runs/<id>`) -> Svelte `FlightTimeline` | Click any in-flight or blocked item and see its complete reconstructed timeline (enqueue, claim, prepare, rounds, model calls, gate steps, outcome) plus scoped log pointers—without SSHing into a worker host. | SSHing to worker hosts to read `runs/<id>/` or `loop.log`. |
| **5** | **First Commands: Answer Decision, Cancel, Retry, Resubmit** | `answer_decision`, `cancel`, `retry`, `resubmit` (`POST /v1/commands`) | Spec (`Gateway.ingest`, `PlanState.step`, `Confirmation` machine) -> TS `ConfirmationDialog` + generated client | **Act from the oversight UI:** answer an open ask (appending to `lung.ask_answers` and notifying the waiting steward via inbox), cancel a stuck/claimed run (with two-phase `Confirmation`), retry an infra block (`-retry` once), or resubmit a blocked item. | Hand-running `lung-queue cancel` or manual SQL `INSERT` into `ask_answers`. |
| **6** | **Hold / Away Presence & Submit Work** | `hold` (`fleet \| project \| item \| away`), `submit` | Spec (`Away.awayOf`, `Addressing`) -> Gateway command handlers -> Svelte `HoldToggle` & `SubmitItemSheet` | Toggle `away` mode (governing Telegram urgency filtering), place/lift project or fleet holds with confirmation, and submit a new work item directly to the inbox. | Shell scripts (`pool/enqueue`) for manual task submission. |
| **7** | **Live Chat Drawer (`ChatTrace` Streaming)** | `chat.v1` + `send_chat` + `steer` | Spec (`ChatTrace.events`, `Session` turn lock) -> Gateway SSE (`x-vercel-ai-ui-message-stream: v1`) -> Svelte `ChatDrawer` | Have a multi-turn read-only conversation with an agent over a repository or project state, see tool calls/reasoning tokens/turn spend, reload without duplicating events, and steer a running item. | Per-product custom Node chat servers (`docs/chat-agents.md` §5 workarounds). |
| **8** | **Steward Reports & Fleet Health** | `reports.v1`, `health.v1` | Spec (`StewardReport`, `Health.report`) -> Gateway routes -> Svelte `ReportsFeed` & `HealthMetrics` | Read periodic typed steward reports (with outcome cursors, actions taken, and anomalies) and p50/p90 wall time, first-try share, cache share, and busy worker ratios across hosts. | Parsing `lung-serve` `say` lines and static markdown status summaries. |
| **9** | **Telegram Channel Adapter** | Same `decisions.v1`, `fleet.v1`, `POST /v1/commands` + `Away.surfaced` | Spec (`Away.surfaced`) -> Thin stateless webhook/poller adapter (`adapters/telegram/`) | Receive urgent notifications (`decision`, `review`, `failure`, `credential`) when `away = true`, answer asks via inline buttons (`decision_id` + `choice`), confirm consequential commands (`confirmation_id` + `nonce`), and reply in bound chat/steer threads—from mobile. | Ad-hoc alert scripts (`--alert CMD` text piping). |
| **10** | **Wasm Gateway Parity (`workerd`)** | `vbm-json` pure closure + `vbm-rt` bignum (`spentPico`) | Spec (replace `Lean.Data.Json` in `FleetView`, `FleetProject`, `Gateway`, `ChatTrace`) + `rt.c` bignum -> Cloudflare Worker gateway | Run the exact same proved Lean view projections and precondition checks as freestanding `wasm32` inside Cloudflare Workers (`workerd`), verified byte-identical to native in Tier 1. | Any divergence between local native gateway and cloud Worker gateway. |

---

## 3. Shared Component Extraction & Host Adoption

### Rule of Extraction
Shared components are **not** designed in a vacuum before Slice 1 runs. They are extracted into `@lung/ops-ui` (or `packages/lung-ops-ui`) **only after** the local fleet oversight app has used them in real workflows across Slices 1–7 ("extract only what the fleet app needed twice").

Expected extracted surface:
- **Generated layer (from Lean specs):** `types.generated.ts`, `client.generated.ts`, `vectors.generated.json` (covering the 9 views, 9 commands, `Refusal` codes, `ChatTrace.Body`, `Confirmation`, and `ConsoleSpec` UI machines).
- **Headless + shadcn-style Svelte 5 components (built on `@ui-sdk/core`):**
  - `FleetBoard` / `WorkerTable` / `QueueTable` (consuming `fleet.v1` / `queue.v1`)
  - `SpendSummary` / `CostBreakdown` (exact pico-dollar formatting, never floats)
  - `FlightTimeline` (consuming `flight.v1`)
  - `DecisionCard` / `AskQueue` (consuming `decisions.v1` and `Confirmation`)
  - `ChatDrawer` / `AgentElements` (consuming `chat.v1` UI Message Stream)
  - `CommandPalette` (driven by `Palette` machine)

### Host 1: Loamis Console (Admin-Only Feature)
Loamis already has a SvelteKit console with 18 pages, `ConsoleSpec` (18 domain-free Lean UI machines + 6 product page machines), an `agent-elements` library, and a custom Node Ask gateway.

**Order of adoption in Loamis (each step leaves Loamis working):**
1. **Mount `@lung/ops-ui` behind an admin guard:** Add `/admin/ops/*` routes in Loamis's SvelteKit app gated by `Actor.role === 'admin' | 'owner'` (invisible to farmer/end-user routes). Point Loamis's proxy routes at the shared `lung-gateway` using Loamis's `tenant` and scoped credentials.
2. **Swap Loamis's 5 ops pages onto `@lung/ops-ui`:** Replace Loamis's local implementations of Fleet (and per-worker), Costs, Problems, Asks (and ask detail), and Decisions with the shared components backed by `fleet.v1`, `costs.v1`, `queue.v1`, `flight.v1`, and `decisions.v1`.
3. **Swap Loamis's custom Ask gateway for `chat.v1` + `send_chat`:** Wire Loamis's Ask drawer to the shared gateway's `ChatTrace` SSE stream.
4. **Deduplicate `ConsoleSpec` machines:** Align shared UI machines (`Confirmation`, `Conversation`, `ToolCall`, `Reasoning`, `Palette`, `Toast`, `Session`, `Sync`) into the shared Lean spec / generated package so Loamis imports them rather than maintaining a second copy.

**What is deleted in Loamis at zero references:**
- Loamis's custom Node Ask gateway server (and its custom `lung-agent` spawning/env wrapper).
- Loamis's direct Postgres/ClickHouse proxy queries for `lung.*` tables.
- Loamis's hand-maintained fleet, costs, problems, asks, and decisions page components and duplicate `agent-elements` stream decoders.
- Loamis's legacy ask-ledger readers (`docs/studies/shared-ui/gateway.md` §7).

### Host 2: Proof of Reuse (Second Independent Consumer)
Per `AGENTS.md` (rule of two, decision 0062), a general component is proved general only when a second independent consumer mounts it unchanged:
- **Second consumer:** **`co-opt`** (or any independent project repository running on lung, mounted as its operator/ops panel) **plus the standalone local Lung Fleet App itself** (which runs with zero product pages—only the ops package + local shell).
- **What it proves:**
  1. **Zero product coupling:** Mounting `@lung/ops-ui` in `co-opt` (passing only `tenant`, `gatewayUrl`, auth token, and theme CSS variables) renders `co-opt`'s live queue, workers, spend, register, asks, and chat without a single reference to Loamis's 6 product machines (`Today`, `Attention`, `Brief`, `Kpi`, `NextAction`, `Facts`) or Loamis's domain schema.
  2. **Theme & layout isolation:** Each host keeps its own distinct shell, navigation, and styling tokens while sharing the exact same typed state machines and gateway contract.

---

## 4. How It Is Built in the Factory

Workers on the fleet execute every slice (~150 lines each). The build and verification split cleanly across Lean, TypeScript, visual checking, and repository areas:

### Division of Work: Lean vs TypeScript
| Layer | Language | What Workers Write | Verified By |
|---|---|---|---|
| **Domain, Views, Preconditions, State Machines** | Lean 4 (`spec/`) | View projections (`RegisterView`, `FleetProject`, `FlightRecord`), command preconditions (`Gateway`, `PlanState`), UI interaction machines (`Confirmation`, `ChatTrace`), JSON codecs (`vbm-json`), TS/vector generators. | `lake build` (zero warnings), `sorry`/`axiom` scan, `ClosureGate`, non-vacuity witnesses. |
| **Gateway Boundary** | Lean (`impl/`) + thin TS/Worker (`gateway/`) | Port bindings (`QueueDB`, `TypedState`, `Telemetry`, `Evidence`), HTTP/SSE framing, auth -> `Actor` mapping. Zero policy/decisions. | Gateway conformance suite (`vectors.generated.json` byte-equality, idempotency, fail-closed `Refusal` codes). |
| **UI Components & Host Shell** | TypeScript / Svelte 5 (`ui/`) | `@ui-sdk/core` bindings, shadcn-style Svelte 5 views, generated client consumption, CSS/theme tokens. Zero business logic or prose parsing. | TypeScript `tsc --noEmit`, generated vector tests (`vitest`), Svelte build, link/route audit. |

### Checking Rendered UI Without a Human Reading Code
Visual taste and layout quality are verified by automated tooling, not human code review:
1. **Shared Vector Conformance:** Every UI machine and data formatter (pico-dollar display, state badges, `ChatTrace` stream reducer) is tested against `vectors.generated.json` emitted by Lean.
2. **Deterministic Snapshots & Playwright / DOM Audits:** Existing snapshot, demo, and audit tooling (as established in the Loamis console: headless render against canonical fixture views, ARIA/keyboard/focus checks per `ui-sdk`, dead-link & item-link checks per `docs/chat-agents.md` §5, and visual screenshot diffs on demo fixtures).
3. **Human Taste Gate (Owner Review of Rendered App, Not Code):** The owner inspects the running local app (or rendered fixture screenshots) at visual milestones (Slice 1c, Slice 4, Slice 7) and files plain-language adjustments as new backlog items.

### Repository Areas: Keeping UI Changes Out of the Lean Gate
Per `scripts/lean-affects.sh` (`LAND_AFFECTS_CMD`) and `.land/land.conf`:
- `scripts/lean-affects.sh` treats `spec/*.lean` and `impl/*.lean` as Lean-affecting (triggering transitive Lean builds), and treats `lakefile.lean`, `vendor/*`, `substrate/*`, `scripts/*` as `*` (full validation).
- Placing the UI package and local oversight app under `ui/` (and gateway JS/TS under `gateway/`) means `lean-affects.sh` emits only the changed `ui/` or `gateway/` paths—**no Lean module is affected**.
- **Gate scoping:** Tier 1 (`scripts/tier1.sh`) checks `ui/` with fast TS typecheck + vector tests + Svelte build + snapshot audit (seconds), skipping `lake build` when no `.lean` / `substrate/` / `vendor/` file changed, while a change to `spec/` that regenerates `types.generated.ts` or `vectors.generated.json` triggers both Lean and UI checks.
- **Host application (Loamis):** The same area split applies—changing Svelte components in Loamis runs only the JS/TS + snapshot gates, never `ConsoleSpec` Lean proofs, unless `ConsoleSpec/*.lean` itself changes.

---

## 5. Safety & Security Model

1. **Commands are the only mutation path.** Every state change (`cancel`, `retry`, `resubmit`, `hold`, `submit`, `answer_decision`, `approve_confirmation`, `send_chat`, `steer`) enters `POST /v1/commands` as an inbox message or typed `TypedState` event. Every command carries `idempotency_key = <channel>:<external_id>` checked via `Gateway.ingest` / `lung.sent` (double-tap safe) and typed preconditions checked by Lean (fail-closed `Refusal`).
2. **Consequential actions require two-phase `Confirmation`.** Cancelling a `claimed` run, `resubmit`, `fleet`/`project` holds, `submit` over budget, and `answer_decision` modifying charters/goals (`Charter.needsOwner`) return `confirmation_required` with `{ confirmation_id, nonce, summary, expires_at_ms }` until explicitly confirmed.
3. **The UI never holds a long-lived secret and never touches a database.** The browser holds only a short-lived session/auth token to the gateway. It has no Postgres connection string, no ClickHouse password, no R2 key, and no OpenRouter key.
4. **The gateway holds only scoped credentials.**
   - **Local:** A dedicated Postgres role with read access to `lung.*` views and execute permission on `lung.send` / `lung.ask_answers` / `lung.asks` transitions—never superuser, never DDL, never `lung.finish`/`lung.claim`. Read-only access to local ClickHouse/evidence logs.
   - **Cloud (`workerd`):** Scoped Supabase role, scoped R2 read-only prefix token, read-only ClickHouse user. **Never** holds root provisioning keys, GitHub App private PEMs, or OpenRouter management keys (`docs/decisions/0070` Amendment C/2).
5. **What the Telegram adapter must NEVER do:**
   - **Never hold state or logic of its own:** No local SQLite/JSON state of open asks, no retry queues, no business rules.
   - **Never parse prose to infer commands:** No regex or keyword matching on free-text messages to decide `cancel` vs `retry` vs `approve`. Inline buttons carry exact typed payloads (`decision_id` + `choice`, `confirmation_id` + `nonce`); replies outside bound threads either route verbatim as `send_chat` / `submit` or fail with a typed usage message.
   - **Never bypass `Away.surfaced` or `Confirmation`:** When `away = true`, only `Notice.urgent` kinds (`decision`, `review`, `failure`, `credential`) are pushed; consequential commands still require explicit confirmation tap (`nonce`).
   - **Never run two pollers for one bot token:** Webhook or single-lease poller only, with `(telegram, update_id)` idempotency key so duplicate webhook deliveries never double-act.
   - **Never accept unmapped users:** Every `telegram_user_id` must map to a typed `Actor` in `TypedState`/config; unmapped users fail closed (`403 unauthorized`).

---

## 6. Owner Decisions & Key Risks

### Owner Decisions Needed per Stage
| Stage | Decision Needed from Owner |
|---|---|
| **Before Slice 1** | Confirm the local gateway port/host bind (localhost-only vs LAN) and the scoped Postgres role name for read-only + `lung.send` access. |
| **Before Slice 3 (Asks)** | Confirm who holds `owner` role vs `admin` role in the identity map (`Actor.role`) for `Charter.needsOwner` decisions. |
| **Before Slice 6 (Submit)** | Confirm whether `submit` from the UI requires `Confirmation` always, or only when a project charter budget is exhausted/absent. |
| **Before Slice 9 (Telegram)** | Supply bot token (in Doppler / secret store, never in repo) and the `telegram_user_id -> Actor` mapping; confirm which `away` urgency kinds push notifications. |
| **Before Host 1 Adoption** | Confirm the Loamis admin route prefix (`/admin/ops`) and schedule the cutover to delete Loamis's custom Ask gateway. |

### Key Risks and Mitigations
| Risk | Why It Happens | Mitigation |
|---|---|---|
| **UI grows a second source of truth** | Caching optimistic edits locally, storing UI-only "dismissed" flags, or computing queue/alert counts in TypeScript instead of reading `fleet.v1`/`decisions.v1`. | **Enforce:** Every mutation goes to `POST /v1/commands` and returns `202 Accepted`; UI updates only when the view/delta updates. All counts, alert predicates (`needsPerson`), and state transitions live in `spec/` and are proved once. |
| **Styling or component drift between hosts** | A host copies a component to tweak CSS, or adds a custom field to a view decoder. | **Enforce:** Shared package exports headless + tokenized shadcn-style components (`@ui-sdk/core` + CSS variables). Hosts customize via theme tokens and layout slots, never forking component logic. Generated decoders fail closed on schema mismatch. |
| **The gateway starts deciding** | Putting fallback defaults, retry logic, timeout guesses, or authorization heuristics into the HTTP/Worker layer. | **Enforce:** Gateway is a pure translator (`auth -> decode -> fetch ports -> call Lean -> write port`). Missing config is a typed refusal (`400`/`422`), never a default number (`docs/limits.md`). Conformance suite tests byte-equality against Lean vectors. |
| **Wasm bignum / `Lean.Data.Json` blocks early slices** | Waiting for the 17–21 landing wasm port (`docs/studies/wasm-spike/README.md`) before shipping Slice 1. | **Mitigate by ordering:** Slices 1–9 run against the **local native gateway** (using `lung-queue` / native Lean binary where `Nat` bignums already work). Wasm (`workerd`) is Slice 10, unblocked in parallel without delaying the desktop oversight app. |
| **Prose-parsing creeps into `register` or `fleet-view` integration** | Wrapping `lung-queue register` text output in regex/awk in the gateway. | **Prevent in Slice 1b:** Add `RegisterView.toJson` and `--json` to `lung-queue register` before wiring `register.v1` in the gateway. |

---

## 7. Summary of What Was Read & Doubts

- **Read:** `AGENTS.md`, `docs/chat-agents.md`, `docs/limits.md`, `docs/studies/shared-ui/gateway.md` (Part 1), `docs/studies/wasm-spike/README.md`, `docs/studies/steward-state/inventory.md`, `docs/studies/telemetry-audit/README.md`, `docs/decisions/0028`, `0029`, `0070`, `spec/LungSpec/FleetView.lean`, `FleetProject.lean`, `FleetViewRun.lean`, `ChatTrace.lean`, `RegisterView.lean`, `pool/sql/lung.sql`, `pool/sql/plan.sql`, `scripts/lean-affects.sh`, `.land/land.conf`.
- **Not present on disk in this worktree (doubts / assumptions):**
  1. **Part 2 of `docs/studies/shared-ui/`:** Only `gateway.md` (Part 1) was present under `docs/studies/shared-ui/`; Part 2 had not landed in this tree's base commit (`3351fc3`), so references to Part 2's component list are aligned with Part 1 (`gateway.md`) and the Loamis `ConsoleSpec` facts in the brief.
  2. **`Away.lean` and `Asks.lean`:** Neither file exists under `spec/LungSpec/` in this checkout (`Away` is referenced in `gateway.md` §4 and `Asks.lean` in `gateway.md` §7 / `steward-state/inventory.md`); `lung.asks` and `lung.ask_answers` exist in `pool/sql/plan.sql`.
  3. **Live DB row counts / UI directory:** No `ui/` directory exists yet in `lung`; Slice 1 creates it. No live database query, build, or test was executed (documents-only task).
