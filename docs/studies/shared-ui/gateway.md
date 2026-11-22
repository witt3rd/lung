# Shared Lung Ops UI (1 of 3): The Gateway Contract

Status: design specification (documents only, 2026-11-22). No `spec/`, `impl/`, `pool/`, `scripts/`, or profile files are modified by this document.

This document specifies the contract between any client (a Svelte 5 web console, a Telegram adapter, a terminal CLI) and lung. Every state, view, command precondition, and channel routing rule is defined so that it can be written as a proved Lean 4 specification, compiled to both native binaries and freestanding WebAssembly (`wasm32`), and paired with generated TypeScript types, a generated TypeScript client, and shared test vectors.

---

## 0. Premises and Architectural Invariants

1. **Every action is an inbox message or typed event.** Cancelling, retrying, resubmitting, holding, submitting work, answering a decision, approving a confirmation, sending a chat message, and steering a run all enter through the single inbox (`LungSpec.Addressing`, `LungSpec.Gateway`). There is no side channel and no UI-only state of record.
2. **Channels are adapters with no logic.** Web, Telegram, and terminal clients translate between their transport and the gateway's typed views and commands. They hold no state machine of their own and never parse prose.
3. **The UI never talks to a database.** Only the gateway talks to the queue database, typed state tables, analytical telemetry store, and object/evidence store, using a scoped credential.
4. **Same code everywhere; only data differs.** Whether the backing infrastructure is on a local network or in managed cloud services (Postgres with `pgmq`, ClickHouse, object storage), the gateway runs the exact same proved Lean logic.
5. **Code decides; a model judges.** Deterministic rules (preconditions, canonical projections, idempotency, presence filtering) live in `spec/`. Judgment (planning, triage, answering questions) belongs to model runs invoked through the inbox.
6. **Exact integers, canonical JSON, fail-closed decoders.** Money is represented in pico-dollars (`spentPico`: `Nat` or decimal string where values exceed `2^53` in JSON transport; never floating-point). Shares are integer millionths (`0..1000000`). Timestamps are epoch seconds or epoch milliseconds as declared per field. Missing or unmeasured numbers are `null`, never `0`.

---

## 1. The Views (Closed, Versioned Read Model)

The gateway exposes a closed, versioned set of nine named views. Each view returns a canonical JSON document with a top-level envelope:

```json
{
  "view": "<name>.v1",
  "tenant": "<tenant_id>",
  "project": "<project_id | null>",
  "as_of_ms": 1763800000000,
  "freshness": "live | snapshot",
  "data": { ... }
}
```

Every section or list whose order is semantic (e.g., `FlightRecord` events by `seq`, `ChatTrace` events by `seq`) is ordered by that key; every keyed collection (`FleetView.Section`) is sorted by key (`sortSec`) with distinct keys so identical underlying state produces **byte-identical canonical JSON** (`LeanJson.printBytes`).

### View Catalogue

| View ID | Parameters | Scope | Freshness & Strategy | Backing Port(s) |
|---|---|---|---|---|
| `fleet.v1` | `tenant`, `project?`, `bucket_seconds`, `alert_window_seconds?`, `auto_retry_kinds?` | Tenant (optional project filter) | **On-demand + incremental delta (`FleetView.diff`)**. Computed live by `FleetProject.viewOfLines` over `lung.snapshot`, recent `lung.outcome`, charters, and worker activity timestamps. Fast (thousands of rows, sub-millisecond in wasm). | `QueueDB` (`lung.snapshot`, `lung.outcome`), `TypedState` (charters), `Evidence` (`.beat` / journal mtime) |
| `flight.v1` | `tenant`, `run_id`, `include_logs?` | Tenant + Run | **On-demand over immutable/append-only run stream** (cacheable once terminal). Reconstructed by `FlightRecord.reconstruct` (`seq`-sorted, deduplicated, gap-checked). Full stdout/stderr & journal are returned as scoped pointers/URLs, not inlined. | `TelemetryStore` (run events), `EvidenceStore` (journal chunk index, log pointers) |
| `queue.v1` | `tenant`, `project?`, `state?`, `block_kind?`, `cursor?` | Tenant (optional project) | **On-demand**. Projects `lung.snapshot` + `lung.outcome` + `lung.hold` + dependency state (`FleetProject.queueRows`, `BlockDigest`) so board state (`ready`, `held`, `claimed`, `blocked`, `landed`, `cancelled`) and typed block causes (`RunFailedCause`, `WorkOutcome`) are always current. | `QueueDB` (`lung.snapshot`, `lung.outcome`, `lung.hold`), `TypedState` (holds) |
| `costs.v1` | `tenant`, `project?`, `window_start_s`, `window_len_s` | Tenant (optional project) | **Snapshot / analytical query + live tail**. Aggregates historical `modelCall` / OpenRouter broadcast records from `TelemetryStore` over the window, reconciled against charter `budget_pico` / `Allowance` / `Fuse` settings and `lung.outcome.spentPico`. | `TelemetryStore` (ClickHouse), `TypedState` (charters, budgets), `QueueDB` (`lung.outcome`) |
| `health.v1` | `tenant`, `project?`, `window_start_s`, `window_len_s` | Tenant (optional project) | **Snapshot / periodic or cached on-demand** (TTL = bucket or invalidated on outcome). Computed by `HealthReport.report` over finished rows in `[start, start + len)`: counts, day buckets, median & p90 wall time, first-try share, cache share, failure share, busy workers (`millionths`), grouped by host and project. | `TelemetryStore` (ClickHouse) + `QueueDB` (`lung.outcome`) |
| `decisions.v1` | `tenant`, `project?`, `status?` (`open \| resolved \| all`) | Tenant (optional project) | **On-demand**. Reads open asks, goal-change proposals (`StewardPlan.proposeGoalChange`), escalations (`askOwner`), clarifications (`needsClarification`), and active holds from `TypedState`. Never reads legacy GitHub issue ledgers. | `TypedState` (`decisions` table, `holds` table) |
| `backlog.v1` | `tenant`, `project` | Tenant + Project | **On-demand**. Projects the project's dependency DAG (`LungSpec.Backlog`), combined with live `queue.v1` state (`ready`, `queued`, `landed`, `blocked`) and the latest `StewardPlan` actions (`submit`, `plan`, `quiet`, `alert`). | `TypedState` (`backlog_entries`, `steward_plans`), `QueueDB` (`lung.snapshot`, `lung.outcome`) |
| `reports.v1` | `tenant`, `project?`, `steward_id?`, `limit?` | Tenant (optional project) | **Snapshot (append-only records)**. Returns typed steward reports (`StewardReport`) with their outcome cursors (`last_seen_at_us`, `last_seen_msg_id`), metric summaries, and actions taken since the prior report. | `TypedState` (`steward_reports`, `steward_cursors`) |
| `chat.v1` | `tenant`, `session_id`, `after_seq?` | Tenant + Session | **On-demand incremental tail**. Reads the session's journal from `EvidenceStore` via `ChatTrace.events` starting at `seq > after_seq`, plus session lock status (`idle` vs `in_flight` run id) from `QueueDB`. | `EvidenceStore` (session journal), `QueueDB` (active session turn) |

### Canonical Representation Rules

- **Numbers:** All currency values are `spentPico` (`Nat` in Lean; serialized as a decimal string `"123456789012"` whenever exact 64-bit/53-bit JS integer precision could be lost, or exact integer where bounded). All ratios/shares (`cache_share`, `failure_share`, `busy_micro`) are integer millionths (`Nat`).
- **Unreported measurements:** Absent or unrecorded measurements serialize as `null`, never `0` (preserving `PoolEvent` / `HealthReport` semantics).
- **Refused/corrupt rows:** In `fleet.v1` and `queue.v1`, unreadable rows do not abort the view; each becomes a typed `unreadableRow` alert (`FleetProject.Unreadable`) carrying `{ list, position, reason, message_id, project }`.

---

## 2. The Commands (Typed Actions -> Inbox Messages)

Every mutating action is submitted to `POST /v1/commands` (or equivalent adapter call) as a typed command envelope:

```json
{
  "version": 1,
  "tenant": "<tenant_id>",
  "channel": "web | telegram | terminal",
  "idempotency_key": "<channel>:<external_id>",
  "actor": { "id": "<identity>", "channel_user": "<raw_user_id>" },
  "confirmation_token": "<token | null>",
  "command": { "kind": "<command_kind>", ... }
}
```

### Command Catalogue

| Command | Payload Fields | Inbox / Event Mapping | Proved Preconditions (State Function) | Confirmation Required? |
|---|---|---|---|---|
| `cancel` | `queue`, `item_id`, `reason?` | Enqueues/records a `cancel` event for `(queue, item_id)` (archives if pending; signals lease cancellation if claimed). | Item exists in `queue.v1` and its state is `pending`, `held`, `ready`, or `claimed` (not already `landed`, `blocked`, or `cancelled`). | **Yes** if item state is `claimed` (stops a running worker and discards in-flight work); **No** if `pending`/`held`. |
| `retry` | `queue`, `item_id` | Submits a new inbox item with `id = <item_id>-retry`, copying `original(queue, msg_id)` body, `about = null`. | Item ended `blocked`; `item_id` does not end with `-retry` or `~retry` (`Requeue.plan_never_twice`); no retry item is already in flight or landed (`FleetProject.retryExists`). | **No** (bounded by the once-per-item rule). |
| `resubmit` | `queue`, `item_id`, `intent?`, `done_when?`, `files?`, `profile?` | Submits a new inbox item with a fresh `id`, referencing `supersedes = item_id`, `to = null` (or explicit target). | Original item exists in `queue.v1` (any terminal state, or `blocked`). If `profile` is set, `to` must be `null` (`Addressing.profileWithTo`). | **Yes** (creates a new billable run; uses `Confirmation` machine). |
| `hold` | `scope` (`fleet \| project \| item \| away`), `target_id`, `active: Bool`, `reason`, `ttl_seconds?` | Writes a typed hold or `Away` presence record (`Away.awayOf`) to `TypedState` / `lung.hold` and emits an event. | `target_id` exists in scope; `ttl_seconds` (if present) is a positive integer; if `active = false`, an active hold exists (idempotent if already in target state). | **Yes** for `fleet` or `project` hold/release; **No** for `away` presence toggle. |
| `submit` | `project`, `to?`, `profile?`, `intent`, `done_when`, `files?`, `keys?`, `depends_on?`, `reply_to?`, `thread?`, `priority?` | Calls `lung.send(queue, generated_id, body)` via `Gateway.ingest`. | `project` has a valid charter (if project-scoped); `to` and `profile` are not both set (`Addressing.profileWithTo`); if `to` is set, identity exists in registry (`unknownIdentity`); `intent` and `done_when` are non-empty. | **Yes** if charter budget is exhausted/missing or operator policy marks `submit` consequential; **No** for standard backlog/worker submission within budget. |
| `answer_decision` | `decision_id`, `choice`, `note?` | Writes typed resolution to `TypedState` (`decisions`) AND sends an inbox item to the waiting steward/identity (`to = decision.requester`, `about = decision.run_id?`, `thread = decision.thread`). | `decision_id` exists and `status == "open"`; `choice` is one of the decision's declared options (or valid typed schema for `proposeGoalChange` / `needsClarification`). | **Yes** when the decision modifies a charter, budget, goal, or protected rule (`Charter.needsOwner`). |
| `approve_confirmation` | `confirmation_id`, `approved: Bool`, `nonce` | Advances the `Confirmation` state machine (`pending -> approved | rejected`) and, if approved, releases the gated command to the inbox. | `confirmation_id` exists, `status == "pending"`, `nonce` matches, `actor` matches or has authority, and confirmation has not expired. | This *is* the confirmation step. |
| `send_chat` | `session_id`, `project?`, `text`, `profile?` | Maps to an inbox item / session turn (`to = session_identity`, `thread = session_id`, `reply_to = actor.id`, `profile = chat_profile`). | `text` is non-empty; session `session_id` has **no turn currently in flight** (otherwise refused with `409 Conflict` / `turnInFlight`, never queued behind a lock). | **No**. |
| `steer` | `item_id`, `text` | Submits an inbox item with `about = item_id` (`Addressing.about`), `to = null`, `reply_to = actor.id`. | Target `item_id` exists and is currently `claimed` (running). Once `item_id` ends, `Addressing.claimable` becomes `true` for follow-up. | **No**. |

### Confirmation, Idempotence, and Return Contract

1. **Two-phase confirmation (`Confirmation` machine):** Consequential commands submitted without a valid `confirmation_token` do not execute; the gateway returns `202 Accepted` / `409 ConfirmationRequired` with `{ status: "confirmation_required", confirmation_id, nonce, summary, expires_at_ms }`. The client renders the `Confirmation` UI machine and resubmits with `confirmation_token` (or calls `approve_confirmation`).
2. **Idempotence (double-tap safety):** Every command carries `idempotency_key = (channel, external_id)`. The gateway checks `Gateway.ingest(seen, m)` backed by `lung.sent(q, id)`. A duplicate key returns `200 OK` with `{ accepted: true, status: "duplicate", message_id, idempotency_key }` and creates **no second inbox item** and **no second state mutation**.
3. **Return value:** On a fresh, valid command, the gateway returns `202 Accepted`:
   ```json
   {
     "accepted": true,
     "status": "queued",
     "message_id": 4219,
     "item_id": "cmd-01J...",
     "idempotency_key": "web:01J...",
     "view_hint": "queue.v1"
   }
   ```
   The gateway **never guesses** the outcome of the command. The resulting state change arrives asynchronously as a typed event observed through the views (`queue.v1`, `decisions.v1`, `chat.v1`, `fleet.v1`).
4. **Typed refusals:** Failed preconditions return `400` / `409` / `422` with a closed `Refusal` enum (`notObject`, `wrongType`, `profileWithTo`, `unknownIdentity`, `invalidTransition`, `alreadyResolved`, `turnInFlight`, `retryExhausted`, `unauthorized`, `confirmationRequired`).

---

## 3. Chat (Sessions, `ChatTrace`, and UI Message Streaming)

A chat is an ordinary lung run with a profile (`docs/chat-agents.md`):
- **One session = one append-only, hash-chained journal** (`LUNG_SESSION=1`, `LUNG_JOURNAL=<session>.jsonl`, `LUNG_ORIENT_FILES=<disposition>.md`, `LUNG_REPLY_ENDS_ROUND=1`).
- **One turn at a time:** Sending a message while a turn is in flight is refused (`turnInFlight`, HTTP 409). Closing a UI drawer does not stop a running turn.
- **Read-only by default:** The chat agent's workspace is read-only; if a user asks for a code or config change, the agent proposes an inbox item (which the user submits via `submit` + `Confirmation`).
- **Accounted, not limited:** `LUNG_PRICE_*` (or provider-reported `usage.cost`) prices every call into `spentPico`. No artificial turn or token cap is imposed; only machine-protection bounds (`docs/limits.md`) apply.

### Streaming Protocol (AI SDK UI Message Stream)

Web clients consume `GET /v1/views/chat.v1/stream?session_id=...&after_seq=N` as Server-Sent Events (`Content-Type: text/event-stream`, `x-vercel-ai-ui-message-stream: v1`). Each `LungSpec.ChatTrace.ChatEvent` (`seq`, `turn`, `body`) maps deterministically to UI Message Stream chunks:

| `ChatTrace.Body` | UI Message Stream Chunk(s) | Notes |
|---|---|---|
| `user { text }` | `start` (new message `id = turn:<turn>:user`, `role: "user"`), `text-start`, `text-delta { delta: text }`, `text-end`, `finish` | Never contains `LUNG_ORIENT_FILES` disposition text. |
| `notice { text }` | `data-notice { data: { seq, turn, text } }` | Harness reminders (`Outcome.reminderKind`); never rendered as a `user` message. |
| `thinking { text, tokens }` | `reasoning-start { id }`, (`reasoning-delta` if `text != null`), `reasoning-end { id }`, `data-thinking-tokens` | `text` is `null` when journal stores only hash/size. |
| `toolCall { id, tool, input }` | `tool-input-start { toolCallId: id, toolName: tool }`, `tool-input-available { toolCallId: id, toolName: tool, input }` | Emitted when `llm_reply` envelope is journaled. |
| `toolResult { id, ok, output, size, pointer }` | If `ok`: `tool-output-available { toolCallId: id, output: { output, size, pointer } }`; else `tool-output-error { toolCallId: id, errorText: output }` | `pointer` is a recall handle when excerpted. |
| `assistant { text }` | `text-start { id }`, `text-delta { id, delta: text }`, `text-end { id }` | Plain assistant prose or envelope `content`. |
| `usage { promptTokens, cachedTokens, outputTokens, spentPico }` | `data-usage { data: { seq, turn, promptTokens, cachedTokens, outputTokens, spentPico } }` | `spentPico` is decimal string or `null` (never `0` when unpriced). |
| `turnEnd { outcome, reason }` | `finish { finishReason: outcome, messageMetadata: { turn, outcome, reason } }` | `outcome` is `answered \| failed \| aborted`. |
| `refusal { reason }` | `data-refusal { data: { seq, turn, reason } }`, `error { errorText: reason }` | Spend governor stops (`fuse`, `unpriced`, `noProgress`). |

### Reconnect and Deduplication

Every SSE event sets `id: <seq>`. On reload or reconnect, the client passes `after_seq=<last_seen_seq>` (or `Last-Event-ID`). Because `ChatTrace` proves `seq` equals 1-based position and the journal is append-only, replaying from `after_seq` yields only new events with no duplicates; clients still deduplicate by `seq` and surface any `seq` gap as a typed stream notice.

---

## 4. Channels as Adapters

Web, Telegram, and terminal clients are **pure adapters** implementing `LungSpec.Gateway`:

| Responsibility | Web Adapter | Telegram Adapter | Terminal Adapter (`lung-queue` / CLI) |
|---|---|---|---|
| **Inbound** | HTTP/JSON -> `submit` / `answer_decision` / `send_chat` / `cancel` with `channel: "web"`, `external_id: <uuid>` | Bot webhook/update -> inline button `callback_data` or message reply -> typed command with `channel: "telegram"`, `external_id: <update_id>` | CLI args -> typed command with `channel: "terminal"`, `external_id: <uuid>` |
| **Outbound** | JSON views + SSE `ChatTrace` / `FleetView.diff` deltas | Renders typed `Notice` / `AlertRow` / `Decision` filtered by `LungSpec.Away.surfaced(away, notice)` | Canonical JSON on stdout (or formatted table from JSON) |
| **State held** | None (UI state only) | None (bot offset / webhook only) | None |

### Telegram Adapter Rules (`LungSpec.Away`)

- **Presence filtering:** Outbound notifications consult `Away.awayOf` from `TypedState`. When `away = true`, `Away.surfaced true n` pushes **only** `Notice.urgent` kinds (`decision`, `review`, `failure`, `credential`); `progress` and `info` are recorded in views but not pushed.
- **No logic in the adapter:** Telegram never parses free-text replies with regexes or keyword lists to guess intent. A reply in a thread bound to a chat session maps to `send_chat`; a reply to a running item prompt maps to `steer`; an inline button payload carries the exact typed `decision_id` + `choice` or `confirmation_id` + `nonce`. Unstructured text outside a bound thread is either routed verbatim as a `send_chat` / `submit` brief to the configured default identity or rejected with a typed usage message.

### Identity and Authorisation

Every channel authenticates its caller and maps the channel principal (`web_sub`, `telegram_user_id`, `os_user`) via the gateway's **identity map** (data in `TypedState` / config, never hardcoded) to a typed `Actor`:

```
Actor = { id: String, role: viewer | operator | admin | owner, scopes: List TenantProjectScope }
```

- **`viewer`**: read-only access to scoped views (`fleet.v1`, `queue.v1`, `flight.v1`, `health.v1`, `costs.v1`, `reports.v1`).
- **`operator`**: `viewer` + `submit`, `retry`, `resubmit`, `cancel` (non-running), `steer`, `send_chat`.
- **`admin`**: `operator` + `cancel` (running), `hold` (project/item), `approve_confirmation` (non-charter). (In a domain product's console, Lung Ops is mounted as an `admin`-only feature, invisible to end users.)
- **`owner`**: `admin` + `hold` (`fleet`/`away`), `answer_decision` for charter/budget/goal changes (`Charter.needsOwner`).

Unmapped channel users fail closed (`403 unauthorized`).

---

## 5. The Gateway Implementation, Deployment, and Wasm Path

### What the Gateway Is

The gateway is a thin, stateless translator:
1. Authenticate caller -> resolve `Actor` + tenant/project scope.
2. Decode request body with Lean-generated fail-closed decoder.
3. Fetch required rows from ports (`QueueDBPort`, `TypedStatePort`, `TelemetryPort`, `EvidencePort`).
4. Call the proved Lean function (view projection, precondition check, `Gateway.ingest`, `Away.surfaced`).
5. Execute resulting port writes (`lung.send`, `TypedState` append) or stream response.

### Where It Runs and Its Credentials

| Mode | Runtime | Backing Ports | Credential Posture |
|---|---|---|---|
| **Local** | Local gateway process on the LAN | Local Postgres (`pgmq`), local `EvidenceStore` (filesystem/R2), local ClickHouse | Scoped DB role (read views + `lung.send` / typed state writes; no superuser), read-only telemetry/evidence keys. |
| **Cloud** | Cloudflare Worker (`workerd`) | Supabase Postgres (`pgmq`), Cloudflare R2, ClickHouse Cloud | Scoped Supabase role, scoped R2 read/prefix token, read-only ClickHouse user. **Never** holds root provisioning keys, GitHub App private keys, or OpenRouter management keys (decision 0070 Amendment C/2). |

### Same Lean Functions in Both: The WebAssembly Route

As established in `docs/studies/wasm-spike/README.md`, compiling pure `Init`-only Lean modules (`Flow` + `vbm-json`) produces a **74 KB freestanding `wasm32` module** with **zero imports** that is **byte-identical to native** (27/30 vectors). Using this same wasm module inside the Cloudflare Worker gateway guarantees that cloud views and preconditions cannot drift from the native binary.

**What currently blocks the full gateway wasm build (and the ordered path to unblock it):**
1. **Bignum support in `rt.c` (~3 landings):** `wasm32` traps on `Nat > 2^31 - 1` (`LEAN_MAX_SMALL_NAT`), whereas `spentPico` values are `~10^12`. Add a freestanding limb-array `lean_nat_big_*` implementation in `vbm-json/runtime/rt.c` (`vbm-rt`), differentially tested against native `libleanrt`.
2. **Replace `Lean.Data.Json` with `vbm-json` (`LeanJson.Value`) in the pure closure (~8–12 landings):** `FleetView`, `FleetProject`, `Charter`, `PoolRowsRead`, `BlockDigest`, `QueueCli`, `Requeue`, `ChatTrace`, `Addressing`, and `Gateway` currently import `Lean.Data.Json` (pulling 463 toolchain modules). Introduce `LungSpec.JsonView` over `LeanJson.Value` and migrate the pure closure module-by-module so `ClosureGate` verifies `Init + LeanJson` only.
3. **Pin `workerd` in Tier 1 (~2 landings):** Run the shared byte-equality vector suite against both the native binary and the `workerd` wasm isolate in `scripts/tier1.sh`.

---

## 6. Generated Artefacts and Conformance Suite

From the Lean specification, a generator (following the `ConsoleSpec` pattern) emits three artefacts into the shared UI package:

1. **TypeScript Types (`types.generated.ts`):** Exact discriminated unions and interfaces for all 9 views, all 9 commands, `Refusal` codes, `ChatTrace.Body`, `Notice`, `Confirmation` states, and `Actor` roles (with `spentPico` typed as `string` / `bigint` wrapper, never `number`).
2. **TypeScript Client (`client.generated.ts`):** Typed `fetchView(name, params)`, `subscribeViewDelta(name, params)` (`FleetView.apply`), `sendCommand(cmd)` (with automatic `idempotency_key` generation and `Confirmation` challenge handling), and `streamChat(sessionId, afterSeq)` (consuming the UI Message Stream).
3. **Shared Test Vectors (`vectors.generated.json`):** Generated from the Lean reference functions:
   - View projection & canonical JSON byte-identity vectors (including `null` metrics, `unreadableRow` alerts, and `spentPico > 2^53`).
   - `FleetView.diff` and `FleetView.apply` delta composition vectors.
   - Command precondition & `Refusal` vectors for every command.
   - Idempotence double-tap vectors (`Gateway.ingest`).
   - `ChatTrace` -> UI Message Stream mapping vectors (including `notice` vs `user`, `toolCall`/`toolResult`, `refusal`, `seq` replay).
   - `Away.surfaced` notification filtering vectors.

### Gateway Conformance Suite

Any gateway implementation (local native binary, Cloudflare Worker, or test harness) must pass the conformance suite before landing:
1. **Byte-identical views:** Given fixture port rows, every `*.v1` view outputs the exact canonical JSON bytes in `vectors.generated.json`.
2. **Fail-closed decoding:** Unknown versions, missing required fields, wrong types, or `profileWithTo` return the exact typed `Refusal`.
3. **Idempotent command ingestion:** Submitting the same `(channel, external_id)` twice produces `queued` then `duplicate` and exactly one inbox row.
4. **Confirmation enforcement:** Consequential commands without `confirmation_token` return `confirmation_required` and mutate nothing.
5. **Chat stream fidelity:** A real recorded session journal streams the exact UI Message Stream sequence, and reconnecting with `after_seq` emits zero duplicates.
6. **Channel isolation:** Telegram adapter tests verify `Away` filtering and that button/reply inputs emit the exact same command JSON as web/terminal.

---

## 7. What Is Deleted When This Contract Lands

When the gateway contract and its shared UI components land (expand-and-contract, deleting only at zero references):

1. **Legacy Ask Ledger (`spec/LungSpec/Asks.lean`, `impl/Lung/AsksCheck.lean`, `Ledger.Backend`, `LUNG_LEDGER`):** Replaced by `decisions.v1` and `answer_decision` / `submit` over `TypedState` and the one inbox.
2. **Retired Role & Wake Specs (`spec/LungSpec/Chief*.lean`, `spec/LungSpec/Wake.lean`, legacy lifetime/role definitions in `spec/LungSpec/Mesh.lean`):** Completes decision 0049 and 0028 cleanup; replaced by `StewardPlan`, `Addressing`, and `Gateway`.
3. **Secondary Inboxes & Side Channels (`inbox_<instance>`, `steer` side tables, directory inboxes `Lung.Inbox`):** Replaced by `Addressing` (`to`, `about`, `thread`, `reply_to`) on the single `pool`/inbox queue.
4. **Per-App Custom Chat Gateways & Console DB Proxies:** Any product-specific Node/API server spawning `lung-agent` with custom environment/session logic or querying `lung.*` tables directly is deleted and replaced by the shared gateway.
5. **Prose-Parsing Glue (`scripts/scoreboard.sh` `sed`/`grep` over `ClosureGate`, text-parsing alert hooks on `lung-queue blocks`):** Replaced by typed JSON outputs and `fleet.v1` / `reports.v1`.
6. **`Lean.Data.Json` in the Pure View/Precondition Closure:** Removed from `FleetView`, `FleetProject`, `Charter`, `PoolRowsRead`, `BlockDigest`, `QueueCli`, `Requeue`, `ChatTrace`, `Addressing`, and `Gateway` in favor of `vbm-json` (`LeanJson.Value`) so the same Lean code compiles to freestanding `wasm32`.
