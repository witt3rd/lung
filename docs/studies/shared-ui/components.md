# Shared Lung Ops UI (2 of 3): Components, Extraction Map, and Family Home

Status: design specification (documents only, 2026-11-22; updated 2026-11-24 with local fleet oversight slices). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

This document specifies the component architecture, package boundaries, family placement, extraction plan from the Loamis console, testing contract, WebAssembly execution boundary, and the ordered implementation slices for the local fleet oversight app. It builds directly on [Part 1: The Gateway Contract](gateway.md).

---

## 0. Premises (Carried from Part 1)

1. **Every UI action is an inbox message or typed event.** Cancelling, retrying, resubmitting, holding, submitting work, answering a decision, approving a confirmation, sending a chat message, and steering a run all enter through `POST /v1/commands`. There is no side channel and no UI-only state of record.
2. **The UI never talks to a database.** Components never import database drivers, query Postgres/ClickHouse directly, or hold database credentials. Only the gateway talks to Postgres (`pgmq` + `lung.*` plan tables), ClickHouse, and object/evidence storage.
3. **One infrastructure everywhere.** Whether backing services run on a local LAN or in managed cloud services (Supabase Postgres, ClickHouse Cloud, Cloudflare R2), the gateway exposes the exact same views and commands, and the components render the exact same typed payloads.
4. **Code decides; a model judges; primitives feel.** Lean specifications decide state transitions and preconditions. `@ui-sdk/svelte` primitives decide keyboard navigation, focus management, ARIA attributes, dismissal, popups, and RTL behaviour.
5. **Extract only what is needed twice.** The local fleet oversight app is built first over the live pool and plan tables; shared components are extracted into the family package only when a second consumer (the fleet app itself across two views, or Loamis / co-opt) needs the same abstraction.

---

## 1. The Five Layers

The UI stack is split into five strict layers with one-way dependencies (each layer depends only on layers below it):

```
┌───────────────────────────────────────────────────────────────────────────┐
│ Layer 5: Thin Host App Shell                                              │
│   - Local Fleet Oversight App (SvelteKit, mounts all ops routes at `/`)   │
│   - Loamis Console (SvelteKit, mounts ops routes at `/admin/ops/*`)       │
│   - Co-opt / other hosts (SvelteKit, mounts ops routes under admin nav)   │
│   - Telegram Adapter (channel adapter over the same Gateway contract)     │
├───────────────────────────────────────────────────────────────────────────┤
│ Layer 4: Host Theming Tokens                                              │
│   - CSS custom properties (`--lung-*` / `--ui-*`) & Tailwind `@theme`     │
│   - Typography, spacing, surface, status & semantic color overrides       │
├───────────────────────────────────────────────────────────────────────────┤
│ Layer 3: Headless & Styled Svelte 5 Components (`lung-ui` + `vbm-ui`)     │
│   - `@ui-sdk/svelte` / `@ui-sdk/core` headless behaviors + shadcn styles  │
│   - Generic elements (`vbm-ui`): Chat, ToolCall, Reasoning, Palette,      │
│     Confirmation, Toast, Copy, Disclosure, Terminal, Section/Page shell   │
│   - Lung Ops views (`lung-ui`): FleetBoard, QueueTable, FlightDetail,     │
│     SpendSummary, RegisterTree, DecisionCard, AskAnswerForm, StewardPanel │
├───────────────────────────────────────────────────────────────────────────┤
│ Layer 2: Lung-Specific View & Interaction Machines (`LungSpec`)           │
│   - `fleet.v1`, `flight.v1`, `queue.v1`, `costs.v1`, `health.v1`,         │
│     `decisions.v1`, `backlog.v1`, `reports.v1`, `chat.v1`, `register.v1`  │
│   - Command preconditions, `Confirmation` binding, `Away` filtering       │
│   - Generated `types.generated.ts`, `client.generated.ts`, vectors        │
├───────────────────────────────────────────────────────────────────────────┤
│ Layer 1: Domain-Free UI Machines & Presentation Theory (`vbm-ui` spec)    │
│   - 18 `ConsoleSpec` machines: `Action`, `Ask`, `Board`, `Confirmation`,  │
│     `Content`, `Conversation`, `Copy`, `Disclosure`, `Palette`,           │
│     `Reasoning`, `Route`, `Session`, `Sync`, `TaskPlan`, `Terminal`,      │
│     `Theme`, `Toast`, `ToolCall`                                          │
│   - Presentation theory: `Question`, `Section`, `Page`, `Domain`, `Site`  │
│   - TypeScript + shared JSON vector generator                             │
└───────────────────────────────────────────────────────────────────────────┘
```

### Layer 1: Domain-Free UI Machines and Presentation Theory

- **18 Interaction Machines (`ConsoleSpec`):** `Action`, `Ask`, `Board`, `Confirmation`, `Content`, `Conversation`, `Copy`, `Disclosure`, `Palette`, `Reasoning`, `Route`, `Session`, `Sync`, `TaskPlan`, `Terminal`, `Theme`, `Toast`, `ToolCall`. Each is a pure Lean state machine with proved safety invariants (e.g., `Confirmation` cannot approve an expired or mismatched nonce; `Conversation` enforces one turn in flight; `Board` preserves selection across filter updates).
- **Presentation Theory:** `Question`, `Section`, `Page`, `Domain`, `Site`. Encodes the layout and information-architecture contract: every page answers a reader's question, presents glance-level status first and drill-down detail second, and uses plain words rather than internal identifiers where a human label exists.
- **Generator & Vectors:** A Lean-to-TypeScript emitter produces discriminated unions, pure `step(state, event)` reducers, and `vectors.generated.json` covering every state transition and refusal case.

### Layer 2: Lung-Specific Machines and Views

- **Typed Views (Part 1 + Plan/Register):** `fleet.v1`, `flight.v1`, `queue.v1`, `costs.v1`, `health.v1`, `decisions.v1`, `backlog.v1`, `reports.v1`, `chat.v1`, plus the plan/register projection over `lung.goals`, `lung.initiatives`, `lung.items`, `lung.asks`, and `lung.ask_answers` (matching `lung-queue register`).
- **Typed Commands & Preconditions:** `cancel`, `retry`, `resubmit`, `hold`, `submit`, `answer_decision`, `approve_confirmation`, `send_chat`, `steer`, each validated against proved preconditions and `idempotency_key` deduplication.
- **Client-Side Derived State:** `FleetView.apply` delta merging, exact `spentPico` decimal-string arithmetic/formatting (never `Number` floats), and `millionths` share formatting.

### Layer 3: Svelte 5 Components (Headless + Styled)

- **Behavior from `@ui-sdk/svelte`:** Every interactive widget (dialogs, popovers, command palette, tabs, disclosure/accordion, combobox, toast region, copy button) uses `@ui-sdk/svelte` (or `@ui-sdk/core` when composing a custom widget) for keyboard navigation, focus trapping, roving tabindex, ARIA roles, dismissal, and RTL support.
- **Styling in shadcn style:** Tailwind v4 utility classes referencing Layer 4 CSS custom properties, kept separate from behavior so hosts can restyle without touching state logic.
- **Machine-to-Primitive Binding:** The Lean-generated machine holds the authoritative state (`open`, `pending`, `confirmed`, `refused`); the `@ui-sdk/svelte` primitive receives that state and forwards user intents (Escape, Enter, click) back to the machine's `dispatch` or the gateway client.

### Layer 4: Host Theming Tokens

Hosts customize appearance purely through CSS custom properties defined in their root stylesheet before mounting any shared component:

| Token Group | Examples | Purpose |
|---|---|---|
| **Surfaces & Borders** | `--lung-bg`, `--lung-surface`, `--lung-surface-muted`, `--lung-border` | Match host app light/dark palette and card elevation |
| **Typography** | `--lung-font-sans`, `--lung-font-mono`, `--lung-text`, `--lung-text-muted` | Match host font stack and contrast scale |
| **Semantic Status** | `--lung-status-ok`, `--lung-status-warn`, `--lung-status-blocked`, `--lung-status-running` | Consistent state badges (landed, held, blocked, claimed) in host palette |
| **Interactive & Focus** | `--lung-accent`, `--lung-accent-fg`, `--lung-ring` | Buttons, active tabs, keyboard focus rings |
| **Radii & Density** | `--lung-radius`, `--lung-space-unit` | Compact operator tables vs. spacious product admin panels |

### Layer 5: Thin Local App Shell

A minimal SvelteKit application in `lung` (or mounted inside a host's SvelteKit app) that:
1. Configures the `LungGatewayClient` (pointing to the local gateway on LAN or cloud Worker URL).
2. Imports the host's token stylesheet.
3. Mounts the ops navigation (`Overview`, `Queue`, `Register`, `Asks`, `Costs`, `Runs`, `Chat`) and passes route parameters to Layer 3 page components.
4. Contains **zero** domain logic, **zero** direct database calls, and **zero** custom command state machines.

---

## 2. The Family Home and Vendoring Model

### Placement Analysis (`AGENTS.md` Decision 0062 & Rule of Two)

Applying the three placement questions from `AGENTS.md`:
1. **Lean core / `Std` first?** Neither UI interaction machines nor Svelte components belong in Lean core.
2. **General, useful unchanged to another product (`vbm-*` family)?**
   - **Rule of Two:** These parts already have **three** consumers: (1) the local lung fleet oversight app, (2) the Loamis console (18 pages + admin ops), and (3) co-opt.
   - Therefore, the domain-free layer belongs in the **`vbm` family hub** (`https://github.com/witt3rd/vbm`), as a new area directory `lib/vbm-ui/`:
     - `lib/vbm-ui/spec/`: the 18 domain-free `ConsoleSpec` Lean machines + the presentation theory (`Question`, `Section`, `Page`, `Domain`, `Site`).
     - `lib/vbm-ui/gen/`: the TypeScript & JSON test-vector generator (`types.generated.ts`, `machines.generated.ts`, `vectors.generated.json`).
     - `lib/vbm-ui/svelte/`: domain-free Svelte 5 UI primitives & `agent-elements` (Chat thread, ToolCall card, Reasoning block, Command Palette, Confirmation dialog, Copy button, Disclosure, Terminal view, Toast region, Page/Section layout).
3. **Specific to lung (`lung` repository)?**
   - Everything tied to lung's schemas, queue, telemetry, or gateway stays in **`lung`**:
     - `spec/LungSpec/`: `FleetView`, `FleetProject`, `FlightRecord`, `ChatTrace`, `PlanState`, `Gateway`, `Away`, etc.
     - `ui/` (or `packages/lung-ui/`): lung-specific generated gateway types/client (`types.generated.ts`, `client.generated.ts`, `vectors.generated.json`) and lung-specific Svelte 5 ops components (`FleetBoard`, `QueueTable`, `RegisterTree`, `DecisionCard`, `CostsPanel`, `FlightView`, plus the thin local app shell).

### Signed Subtree Tags & Source-Vendored Distribution

The `vbm` hub uses one area per directory with signed per-area tags (`vbm-ui/v0.1.0`) and subtree pins in `.land/pins.lock` (identical to `vbm-json`, `vbm-work`, `vbm-dispatcher`).

A host application (local lung shell, Loamis, co-opt) **vendors** both packages as source—never as pre-compiled npm tarballs—so the host's Vite/Svelte compiler compiles `.svelte` runes directly with a single Svelte runtime:

1. **Subtree Pinning:** The host's `.land/pins.lock` pins `vbm-ui` (from `lib/vbm-ui` at `vbm-ui/vX.Y.Z` with its git tree hash) into `vendor/vbm-ui/`, and pins `lung-ui` (from `lung`'s `packages/lung-ui` at `lung-ui/vX.Y.Z`) into `vendor/lung-ui/`.
2. **Workspace Resolution:** The host's `package.json` / `svelte.config.js` maps `@vbm/ui` -> `./vendor/vbm-ui/svelte` and `@lung/ui` -> `./vendor/lung-ui/svelte` via `alias` or workspace links.
3. **Mounting Ops Routes in a Host App:**
   - The host creates a route group (e.g., `src/routes/admin/ops/` in Loamis, guarded by `actor.role === 'admin' | 'owner'` in `hooks.server.ts` / `+layout.server.ts`).
   - `+layout.svelte` wraps the ops sub-routes in the host's admin shell, injects the host's `--lung-*` CSS tokens, and provides the `LungGatewayClient` context configured with the host's gateway endpoint and scoped session auth.
   - Individual routes (`+page.svelte`) are 5–15 line wrappers rendering `<FleetOverviewPage />`, `<QueuePage />`, `<RegisterPage />`, `<DecisionsPage />`, `<CostsPage />`, `<FlightPage id={params.id} />`, or `<ChatDrawer />`.

---

## 3. Extraction Map from the Loamis Console

Based on the Loamis console structure observed on 2026-11-22 (18 pages, kit, `agent-elements`, fleet feature, Ask gateway, Lean `ConsoleSpec` + presentation theory + 6 product page machines, snapshot/demo/audit tooling):

| Loamis Console Part | Classification | Destination | Entanglement / Untangling Needed |
|---|---|---|---|
| **18 `ConsoleSpec` Lean machines** (`Action`, `Ask`, `Board`, `Confirmation`, `Content`, `Conversation`, `Copy`, `Disclosure`, `Palette`, `Reasoning`, `Route`, `Session`, `Sync`, `TaskPlan`, `Terminal`, `Theme`, `Toast`, `ToolCall`) | **Generic — moves** | `vbm` hub: `lib/vbm-ui/spec/` | None; already domain-free. |
| **TS & test-vector generator** | **Generic — moves** | `vbm` hub: `lib/vbm-ui/gen/` | Decouple output path from Loamis repo layout; emit into `vbm-ui/svelte/generated/`. |
| **Presentation theory** (`Question`, `Section`, `Page`, `Domain`, `Site`) | **Generic — moves** | `vbm` hub: `lib/vbm-ui/spec/` | None; already domain-free. |
| **Kit primitives** (dialogs, buttons, badges, tabs, palette, toast, copy, disclosure) | **Generic — moves** | `vbm` hub: `lib/vbm-ui/svelte/` | Replace any hardcoded Loamis Tailwind colors with `--lung-*` / `--ui-*` tokens; ensure `@ui-sdk/svelte` backing. |
| **`agent-elements` library** (chat thread, tool-call, reasoning, usage rendering) | **Generic — moves** | `vbm` hub: `lib/vbm-ui/svelte/` | Ensure props match `ChatTrace` / UI Message Stream schema rather than custom Ask-gateway shapes. |
| **6 product page machines** (`Today`, `Attention`, `Brief`, `Kpi`, `NextAction`, `Facts`) | **Product-specific — stays** | Loamis repo | Stays in Loamis; consumes `vbm-ui` presentation theory (`Page`, `Section`). |
| **Product pages** (`Today`, `Docs`, `Command Palette` product entries) | **Product-specific — stays** | Loamis repo | Keep product pages; `Palette` shell moves to `vbm-ui`, product commands stay registered by Loamis. |
| **Ops pages** (`Fleet`, per-worker, `Costs`, `Problems` + detail, `Asks` + detail, `Decisions`) | **Generic but entangled — untangle then move** | `lung`: `packages/lung-ui/` | **Entanglement:** currently reads Loamis-local routes, product copy, or direct API shapes. **Untangle:** bind props strictly to `fleet.v1`, `queue.v1`, `costs.v1`, `decisions.v1`, `flight.v1` and `LungGatewayClient`. |
| **Ask gateway** (Node server running `lung-agent` chat + SvelteKit API proxy) | **Generic but entangled — replace & delete** | Replaced by `lung` Gateway (`gateway.md` §3) | **Entanglement:** custom Node process management + local filesystem session paths. **Untangle:** point Loamis API proxy / client to `POST /v1/commands` (`send_chat`) + `GET /v1/views/chat.v1/stream`. |
| **Snapshot, demo, and audit tooling** | **Split** | Generic vector runner -> `vbm-ui`; product demos/snapshots -> Loamis | Separate generic `ConsoleSpec` vector checks from Loamis-specific fixture pages. |

### Expand-and-Contract Migration Order (Zero-Breakage)

Every step keeps the Loamis console building and passing its checks:

1. **Publish `vbm-ui/v0.1.0` in the `vbm` hub:** Land the 18 `ConsoleSpec` machines, presentation theory, TS/vector generator, and base Svelte 5 `agent-elements` + kit primitives.
2. **Vendor `vbm-ui` into `lung` and Loamis (`vendor/vbm-ui`):** Both repos pin `vbm-ui/v0.1.0` in `.land/pins.lock`. Nothing is deleted yet.
3. **Migrate Loamis `ConsoleSpec` & `agent-elements` callers (Expand -> Switch -> Contract):** Point Loamis imports from its local `ConsoleSpec` / `agent-elements` / kit directories to `@vbm/ui`, verify all Loamis pages render identically, then delete Loamis's local copies.
4. **Publish `lung-ui/v0.1.0` from `lung`:** Once the local fleet oversight app proves the ops components (`FleetBoard`, `QueueTable`, `CostsPanel`, `DecisionCard`, `RegisterTree`, `FlightView`), tag `lung-ui`.
5. **Vendor `lung-ui` into Loamis (`vendor/lung-ui`):** Mount the shared ops pages under `/admin/ops/*` beside Loamis's existing Fleet/Costs/Problems/Asks/Decisions pages.
6. **Switch Loamis ops routes & Ask drawer to `LungGatewayClient`:** Wire Loamis's admin auth to `Actor` (`admin`/`owner`) and point its chat drawer at the shared `chat.v1` stream.
7. **Contract (Delete from Loamis):** At zero references, delete from the Loamis repository:
   - Local `ConsoleSpec` Lean files and TS generator.
   - Local `kit/` and `agent-elements/` duplicates.
   - Local `Fleet`, `Costs`, `Problems`, `Asks`, and `Decisions` page implementations and custom API routes.
   - The standalone Node **Ask gateway** server and its SvelteKit session-spawning proxy.

---

## 4. The Data Path

Components are pure views over typed data and an injected gateway client:

1. **Props in, intents out:** Leaf and section components (`QueueTable`, `DecisionCard`, `SpendBreakdown`) accept typed view data via `$props()` and callbacks (`onCommand` or `onSelect`). They never call `fetch()`.
2. **Injected Client Context:** Page-level components (`FleetOverviewPage`, `ChatDrawer`) obtain `LungGatewayClient` from Svelte context (`getGatewayClient()`) provided by the host shell (`setGatewayClient(client)`).
3. **Gateway Contract Only:** `LungGatewayClient` implements only the Part 1 endpoints:
   - `getView<K>(name: K, params)` -> `GET /v1/views/<name>.v1?...` returning canonical JSON decoded against `types.generated.ts`.
   - `streamChat(sessionId, afterSeq)` -> `GET /v1/views/chat.v1/stream?...` (SSE UI Message Stream).
   - `sendCommand(cmd)` -> `POST /v1/commands` with automatic `idempotency_key` (`web:<uuid>`) and two-phase `Confirmation` handling (`confirmation_required` -> prompt user -> resubmit with `confirmation_token` or `approve_confirmation`).
4. **No client-side retries on mutations without idempotency keys:** Because `idempotency_key` is generated once per user intent before the first POST, network retries are safe and never create duplicate inbox items.

---

## 5. Environment Facts for Component Authors

Component authors and agents working in `vbm-ui` or `lung-ui` must follow these runtime and toolchain facts:

1. **Svelte 5 Runes Only:**
   - Use `$state`, `$state.raw` (preferred for large immutable gateway view payloads like `fleet.v1` or `queue.v1` to avoid deep proxy overhead), `$derived`, `$effect`, and `$props`.
   - Use **snippets** (`{#snippet ...}` / `{@render ...}`), never legacy Svelte 4 `slot` syntax.
2. **SvelteKit on Cloudflare Workers (`workerd`):**
   - Host apps deploy with `@sveltejs/adapter-cloudflare`.
   - Server `load` functions and `+server.ts` routes must not import Node built-ins (`fs`, `path`, `child_process`, `net`). All persistence and process execution live behind the gateway HTTP/service binding.
3. **Pinned Agent Skills:**
   - `/tmp/skills/ui-sdk/SKILL.md`: Read `node_modules/@ui-sdk/svelte/docs/llms.txt` first, then only the needed component doc (`docs/components/<name>.md`). Never read `dist/*.js`.
   - `/tmp/skills/svelte-core-bestpractices/SKILL.md`: Rules for `$state.raw`, `$derived` vs `$effect`, and event handling.
   - `/tmp/skills/svelte-docs/SKILL.md`: Pinned offline Svelte 5 / SvelteKit snapshot (`references/llms-small.txt` first; search `references/llms-medium.txt` by term).
4. **Generated TypeScript & Vectors Location:**
   - Domain-free machines: `vendor/vbm-ui/svelte/generated/{types,machines}.generated.ts` and `vectors.generated.json`.
   - Lung gateway & views: `packages/lung-ui/src/generated/{types,client}.generated.ts` and `vectors.generated.json`.
5. **Test Runner (jsdom, Never a Browser):**
   - Component and vector tests run under Vitest + `jsdom` (with `@testing-library/svelte`).
   - **Never** require a headless browser (Playwright, Puppeteer, Chromium) in `scripts/tier1.sh` or any release gate.

---

## 6. What the Tests Are

Following `AGENTS.md` ("Proofs, not tests"):

- **What Lean proves (do NOT duplicate in JS/TS tests):**
  - Command precondition rules (`profileWithTo`, `retry_never_twice`, `turnInFlight`, `silence_never_approves`).
  - View projection semantics, canonical key sorting (`sortSec`), `null` vs `0` distinctions, and `spentPico` exactness.
  - `ChatTrace` ordering (`seq` = 1-based position) and `Away.surfaced` filtering.
  - `ConsoleSpec` machine safety invariants.
- **What component tests DO verify (what Lean cannot see):**
  1. **Vector Conformance in jsdom:** Run every entry in `vectors.generated.json` through the generated TypeScript `step` functions and view decoders to prove the generator and JS runtime match Lean.
  2. **Rendered DOM & Formatting:** `spentPico` decimal strings render as formatted currency without `Number` precision loss; `null` metrics render as `"—"` (never `"$0.00"` or `"0%"`); `unreadableRow` alerts are visible.
  3. **Accessibility & `@ui-sdk/svelte` Wiring:** Dialogs trap focus and close on Escape; tabs/lists support keyboard arrow navigation; ARIA attributes (`aria-expanded`, `aria-live`, `role="alert"`) are present.
  4. **User Interaction -> Gateway Call:** Clicking "Cancel" on a `claimed` item opens the `Confirmation` dialog rather than firing an unconfirmed command; clicking "Answer" submits `answer_decision` with a stable `idempotency_key`.
  5. **Layout / Glance-First Structure:** Critical blockers and open asks appear above fold/drill-down sections per the `Page`/`Section` contract.

---

## 7. WebAssembly Execution Boundary

As established in `docs/studies/wasm-spike/README.md` and `gateway.md` §5:

- **In the Gateway (`workerd` / local native):**
  - Pure Lean view projections (`FleetProject.viewOfLines`, `FleetView.diff`, `HealthReport.report`, `BlockDigest.digest`, `PlanState` transitions) and command precondition validators run as freestanding `wasm32` inside the Cloudflare Worker gateway (and natively in the local binary), producing **byte-identical** canonical JSON.
  - **Remaining unblockers:** (1) freestanding `lean_nat_big_*` limb arithmetic in `vbm-json/runtime/rt.c` for `spentPico > 2^31 - 1`, and (2) migrating the pure closure from `Lean.Data.Json` to `vbm-json` (`LeanJson.Value`).
- **In the Browser (optional client-side wasm):**
  - `FleetView.apply` (applying incremental deltas), `Flow.forecast` (~74 KB freestanding wasm), and `ConsoleSpec` machine reducers can run in-browser if desired, though generated TypeScript verified against `vectors.generated.json` already provides zero-drift execution without wasm startup overhead for UI state.
- **What WebAssembly Removes:**
  - Eliminates hand-written TypeScript reimplementations of `FleetProject`, `BlockDigest`, `Charter` validation, and command preconditions.
  - Eliminates drift between `lung-queue` CLI outputs and web console views.
  - Eliminates the need for a separate Node.js backend service in cloud deployments to run Lean logic.

---

## 8. Priority Slices: Local Fleet Oversight App (2026-11-24)

Because the plan layer (`pool/sql/plan.sql`: `lung.goals`, `lung.initiatives`, `lung.items`, `lung.item_deps`, `lung.asks`, `lung.ask_answers`, `lung.steward_cursors`) is now applied to the live pool database and the work register is imported (`lung-queue register`), the first slices deliver a **working local fleet oversight app** on the owner's desktop, **read-only first**, then **commands as inbox messages**.

Each slice is scoped to **~150 lines of production code** and reads **only** through the gateway's typed views (the UI never touches the database).

### Phase A: Read-Only Oversight (Desktop Usable After Slices 1–5)

| Slice | Capability | Gateway View(s) | UI Components & Scope (~150 LOC each) |
|---|---|---|---|
| **1. Shell + Client** | Thin local SvelteKit shell + `LungGatewayClient` + `--lung-*` tokens | `fleet.v1` (health/ping) | `LungGatewayClient` context, top nav, tenant/project selector, connection/error banner. |
| **2. Queued & In-Flight** | Live view of what is queued and what is running (host, item, age, idle time) | `fleet.v1`, `queue.v1` | `InFlightTable` (host, item id, project, age, `idle_seconds` with `null` -> `"—"`) + `QueuedList`. |
| **3. Blocked & Alerts** | What blocked and why, plus unreadable-row alerts | `queue.v1`, `fleet.v1` | `BlockedList` rendering typed `RunFailedCause` / `WorkOutcome` + `UnreadableAlerts` banner. |
| **4. Spend Breakdown** | Exact spend by class and project (pico-dollars formatted safely) | `costs.v1`, `fleet.v1` | `SpendPanel` formatting `spentPico` strings + charter budget/allowance bars (`null` when unpriced). |
| **5. Register & Open Asks** | Goals & initiatives with status (`lung.goals`, `lung.initiatives`) + open asks needing owner decision (`lung.asks`) | `register.v1` / `backlog.v1`, `decisions.v1` | `RegisterTree` (goal -> initiative -> status / `next_step` / `waiting_on_kind`) + `OpenAsksList` (question, reason, options, worst consequence). |

At the end of Slice 5, the owner has a complete, live, read-only oversight console for the local pool and register.

### Phase B: Commands as Inbox Messages (Slices 6–8)

| Slice | Capability | Gateway Command / Stream | UI Components & Scope (~150 LOC each) |
|---|---|---|---|
| **6. Answer a Decision** | Resolve an open ask (`lung.ask_answers` append-only + inbox message) | `answer_decision` (+ `Confirmation` when charter/goal) | `AskAnswerForm` (`@ui-sdk/svelte` radio/select + note + `Confirmation` modal + `idempotency_key`). |
| **7. Item Controls** | Cancel, resubmit, retry, and hold/away toggles | `cancel`, `resubmit`, `retry`, `hold` | `ItemActions` toolbar with `Confirmation` gating on `claimed` cancel, `resubmit`, and `fleet`/`project` holds. |
| **8. Chat Drawer** | Interactive lung chat session over the repo/fleet | `chat.v1/stream`, `send_chat` | `ChatDrawer` consuming UI Message Stream SSE, `after_seq` reconnect, `notice` vs `user`, `toolCall`/`toolResult`, `usage` cost. |

### Phase C: Extraction to `vbm-ui` & Loamis Adoption

- **After Slices 1–8:** Audit which components were needed at least twice (e.g., `Confirmation` dialog, `DataTable` / `Board`, `Copy` handle, `ChatDrawer` / `agent-elements`, `AskAnswerForm` / `DecisionCard`).
- **Extract:** Move domain-free elements to `vbm` hub (`lib/vbm-ui`) and lung ops views to `packages/lung-ui`, then begin the Loamis console expand-and-contract migration (§3).
