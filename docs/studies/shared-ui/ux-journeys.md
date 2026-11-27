# Shared Lung Ops UI (4 of 4): User Intent, Self-Healing Causality, and End-to-End UX Journeys

Status: UX journey audit & architecture study (documents only, 2026-11-26). No `spec/`, `impl/`, `pool/`, `scripts/`, `gateway/`, or `ui/` source files are modified by this document.

Companion to [Part 1: The Gateway Contract](gateway.md), [Part 2: Components & Extraction Map](components.md), [Part 3: First Slices & Rollout Plan](plan.md), [Self-Healing Design](../self-healing/design.md), [Oversight Duties](../self-governance/duties.md), and [Impact System](../impact/learning.md).

---

## 0. Premises and Audit Scope

This study audits the live oversight UI (`ui/`), gateway (`gateway/server.ts`), and Postgres projections (`pool/sql/lung.sql`, `pool/sql/plan.sql`) against the owner's 2026-11-26 critique. It is **not** a CSS, layout, or visual-polish review; it is an audit of **user intent, human-vs-system responsibility, causal lineage, and end-to-end actionable journeys**.

Governing invariants carried from `AGENTS.md` and the companion specs:
1. **Code decides; a model judges; there is no third way.** Filtering what needs a human vs. what the system handles, grouping failures into incidents, and hiding superseded/resolved blocks are deterministic functions over typed database fields (`status`, `incident_id`, `superseded_by_item_id`, `floored`, `reason_code`), never prose or regex heuristics over titles or logs.
2. **Every action is a typed inbox command.** Answering an ask, retrying/resubmitting with override, steering a running worker, updating provider routes/budgets, or proposing an inbox item from Steward Chat enters `POST /v1/commands` with an `idempotency_key` and two-phase `Confirmation` where consequential.
3. **All state lives in Postgres (`0080`), never in browser memory.** The UI never invents client-side "dismissed" lists or guesses causal links; lineage and resolution live in typed Postgres columns and tables.
4. **Generic and open source.** No host names, project names, forge owners, or people appear in schemas, views, or component copy.

---

## 1. Audit of Current UX Failures (`ui/`, `gateway/server.ts`, `pool/sql/`)

Every failure below was observed directly in the current implementation (`ui/src/App.svelte`, `ui/src/lib/*.svelte`, `gateway/server.ts`, and `pool/sql/lung.sql`).

### 1.1 Dead-End Navigation & Broken Click Targets

| Where | What happens today | Why it fails user intent |
|---|---|---|
| `TodayView.svelte` ("Needs attention" list, lines 20–22, 87–99) | Clicking a `block` or `alert` item calls `onNavigate("queue")`, dumping the user onto the unfiltered `Queue & Outcomes` table (`QueueView`). Clicking an `ask` calls `onNavigate("needs-you")`, dumping the user onto the full `NeedsYouView` list. | The user clicked **one specific problem or ask** expecting a focused detail view with its context and actions. Instead, selection is lost; they must re-find the row in a 20-row paginated table or flat list. |
| `TodayView.svelte` ("In flight right now" table, lines 118–150) | Shows only `host`, `item` ID, `age_seconds`, and a `Cancel` button. Clicking the task ID or row does nothing. | An operator cannot inspect what the running task is doing, which project/initiative it belongs to, its spend so far, or steer it (`steer` command) without leaving `Today` and searching in `Queue`. |
| `NeedsYouView.svelte` (lines 24–37) | Renders only `reason_code`, `priority_rank`, `ask_id`, `status`, and `question` text. **Zero interactive controls.** | The user sees a question waiting on them, with **no way to answer it, see `why_yours`, see `worst_consequence`, pick an option, add a note, or inspect linked diffs/evidence**. Answering requires dropping to SQL or CLI (`lung-queue`). |
| `QueueView.svelte` (lines 165–229) | Clicking a row opens a read-only metadata drawer (`status`, `project`, `class`, `holder`, `block_kind`, `deps`, `wall_seconds`, `spent_pico`, `landed_sha`) with only one action: `Cancel task`. | For a `blocked` item, there is **no failure evidence, no `RunFailedCause`, no log/flight pointer, no retry/resubmit action, no "Ask Steward about this", and no link to any remediation or retry item**. |
| `InitiativesView.svelte` (lines 103–124) | Clicking an initiative row expands a 4-field inline strip (`slug`, `goal_slug`, `priority`, `waits_on`). | Does **not** show linked items (`lung.items`), blockers, open `waiting_ask_id` (nor link to answer it), accumulated spend, or a 1-click entry to talk to the steward about that initiative. |
| `StewardChat.svelte` (lines 50–52, 297–311) | Only reachable by clicking `Chat` in the left sidebar. Starts with blank `steward = "steward"` and `project = ""`. `Confirmation.svelte` exists in `ui/src/lib/agent-elements/Confirmation.svelte` **but is never imported or wired anywhere**. | You cannot launch Steward Chat *from* a blocked item, an incident, an open ask, or an initiative with pre-seeded context; and even if a steward proposes an action in chat, there is no wired `Confirmation` card to approve it in 1 click. |
| `App.svelte` & `ProvidersView.svelte` (lines 183–233, 441–465) | Clicking `Edit` on a project opens a modal with a raw `<textarea>` containing synthesized JSON, hardcoded `limits: { fusePico: 1000000000000, wallSeconds: 3600 }`, and `grant: { unlimited: true }`. | Forces the operator to hand-edit raw JSON (and silently overwrites existing allowance/limit fields with hardcoded modal defaults if saved). |

### 1.2 Noise-as-Alarm in "Needs Attention"

In `pool/sql/lung.sql` (`lung.today_summary`, lines 210–227) and `gateway/server.ts` (`today.v1`, lines 518–529):
- `today_summary` queries the **last 10 rows** of `lung.outcome` where `body->>'outcome' IN ('blocked', 'done', 'needsClarification')`, **unfiltered by resolution, superseding retry, incident state, or human responsibility**.
- `gateway/server.ts` concatenates `[...openAsks, ...recentBlocks].slice(0, 10)` into `data.needs_attention`.
- **Resulting UX failure:**
  1. Transient `runFailed` (e.g., `leaseLapsed`, provider TLS blip) and self-correctable worker errors (`readOnlyPath`, `conflictUnresolved`, `checksFailed`) appear as red alarms in "Needs attention" even when the system already requeued them or opened an investigation.
  2. **Resolved failures never leave the list:** If `Item A` blocked with `runFailed` and `Item A-retry` (or fix `Item B`) landed 5 minutes later, `Item A` remains in `lung.outcome` and continues appearing in `needs_attention` until 10 newer blocks push it off!
  3. **No grouping of systemic patterns:** Six items hitting `fuse` or empty-reply produce six separate red rows instead of one systemic incident.
  4. **Open asks can be crowded out** if `openAsks.length + recentBlocks.length > 10` (though `openAsks` is first, mixing human decisions with raw worker blocks blurs whether the human must act).

### 1.3 Missing Causal Lineage

Across `lung.outcome`, `lung.items`, `TodayView`, and `QueueView`:
- There is **no typed link** between a blocked item and:
  - the retry/resubmit item that superseded it (`-retry` is only a naming convention in `Requeue`, not stored as a relational link in `QueueView` / `today_summary`);
  - the investigation or fix item/commit that remediated its root cause;
  - a grouped systemic incident (`incident_id`).
- `QueueRow` in `gateway.ts` exposes `deps: string[]` and `landed_sha: string | null`, but zero lineage fields (`supersedes_item_id`, `superseded_by_item_id`, `incident_id`, `resolved_by_commit`, `resolution_state`).
- Consequently, the UI renders disconnected red and green rows. An operator looking at a morning screen cannot tell whether a failure from 03:00 was already healed at 03:12 or is still broken.

---

## 2. The Human vs. System Boundary in the UI

Grounded in [Oversight Duties](../self-governance/duties.md), [Self-Healing Design](../self-healing/design.md), and [Impact System](../impact/learning.md), the UI must enforce a strict boundary between **what belongs in "Needs You"** and **what belongs in "System Activity / Self-Healing"**.

### 2.1 Decision Rule (Deterministic, Typed — Zero Prose Parsing)

Every event or block in the system routes to **exactly one** surface based on typed database state:

| Condition (Typed Fields) | Owner | UI Surface | Rationale |
|---|---|---|---|
| `lung.asks` row with `status = 'open'` (including `floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`, `needsClarification`, hard-cap salvage, or `at-or-above-cut`) | **Human** | **Needs You** (badge count + actionable list) | Requires accountable human judgment (`DecisionCard` / `vbm-card`). Silence never approves. |
| `incidents` row with `state = 'escalated'` (including `kind = 'meta'` where an investigation itself failed, `inconclusive`, or `mustAskOwner` fix proposal) without an already-linked open ask | **Human** | **Needs You** (escalated incident card) | System exhausted autonomous triage or hit a constitutive floor; human must steer or decide. |
| `unreadableRow` alert in `fleet.v1` / corrupt queue payload | **Human** (or ops admin) | **Needs You** (system integrity alert) | Corrupted typed state cannot be safely auto-parsed. |
| `blocked` item with `block_kind` in transient/autonomous-triage set (`runFailed`, `providerStall`, `conflictUnresolved`, `readOnlyPath`, `checksFailed`, `fuse` before escalation) **AND** (`superseded_by_item_id IS NOT NULL` OR `incident.state IN ('open', 'investigating', 'fixProposed', 'fixLanded', 'verifying', 'resolved')`) | **System** | **Self-Healing & System Activity** (calm feed; excluded from "Needs You") | System is retrying, investigating, fixing, or has already resolved it. |
| `blocked` item **already resolved** (`superseded_by_item_id` landed OR linked `incident.state = 'resolved'`) | **System (Historical)** | **Self-Healing & System Activity** (marked `Resolved`) & **Item Detail Lineage** | **Must NEVER appear as an open problem** in "Needs You" or "Needs Attention". |
| Routine `landed` / `requeued` / `fixProposed` / `fixLanded` / `verified` transitions | **System** | **Self-Healing & System Activity** (calm summary / expandable log) | Gives the operator confidence the system is alive without demanding attention. |

### 2.2 What This Changes on the Today Page

- **"Needs You" KPI & Panel:** Counts and lists **only** open human decisions (`lung.asks WHERE status = 'open'` + unacknowledged `escalated` incidents + `unreadableRow` integrity alerts). If `0`, Today calmly states: *"Nothing needs your judgment. The fleet is autonomous."*
- **"Self-Healing & Systemic Fixes" Panel (Calm Feed):** Replaces raw `recent_blocks` in `Needs attention`. Shows grouped, human-readable causal summaries:
  - *Resolved autonomously:* e.g., *"3 transient `runFailed` blocks auto-retried and landed"* or *"Incident: `conflictUnresolved` (11 items) -> fixed by `abc1234` -> verified & resolved"*.
  - *In progress autonomously:* e.g., *"Investigating: `fuse` (6 items) — investigator running"* or *"Verifying fix `def5678` for `providerStall` (2/5 clean exposure)"*.

---

## 3. Data Model Gaps for Causal Lineage & Systemic Incidents

Today's `pool/sql/lung.sql` and `pool/sql/plan.sql` lack the relational links required to connect failures -> remediations -> retries -> resolutions, and to group systemic patterns.

### 3.1 Required Postgres Schema Additions (`lung` schema, additive)

Following `docs/decisions/0080-state-lives-in-the-database.md` and `docs/studies/self-healing/design.md` §2 & §10:

1. **`lung.incidents` (Systemic Pattern & Self-Healing State):**
   - `incident_id uuid PRIMARY KEY`
   - `tenant_id uuid NOT NULL`, `project text NOT NULL`
   - `signature_hash text NOT NULL`, `signature jsonb NOT NULL` (total typed `IncidentSignature`: `incident_kind`, `block_kind`, `cause_key`, `model`, `provider`, `host_class`, `failing_stage`)
   - `kind text NOT NULL CHECK (kind IN ('failure','performance','process','meta'))`
   - `state text NOT NULL CHECK (state IN ('open','investigating','fixProposed','fixLanded','verifying','resolved','reopened','escalated'))`
   - `occurrence_count integer NOT NULL DEFAULT 1`
   - `first_seen_at timestamptz NOT NULL`, `last_seen_at timestamptz NOT NULL`
   - `first_commit text`, `last_commit text`, `suspect_commit text`
   - `investigation_item_id text` (references the investigator `pool` item)
   - `resolved_by_commit text` (the landed fix commit that cleared verification)
   - `resolved_at timestamptz`
   - `decision_ask_id uuid REFERENCES lung.asks(ask_id)` (set when `state = 'escalated'` or fix requires `mustAskOwner`)
   - `acknowledged_at timestamptz`, `acknowledged_by text` (only for `escalated` incidents dismissed/acknowledged by operator)
   - Partial unique index: `UNIQUE (project, signature_hash) WHERE state <> 'resolved'` (enforces active incident dedupe at the DB level).

2. **`lung.incident_occurrences` (Many-to-One Failure-to-Incident Link):**
   - `occurrence_id uuid PRIMARY KEY`
   - `incident_id uuid NOT NULL REFERENCES lung.incidents(incident_id)`
   - `queue text NOT NULL`, `msg_id bigint NOT NULL`, `item_id text NOT NULL`
   - `outcome_kind text NOT NULL`, `block_kind text`, `cause_key text`
   - `commit_sha text`, `image_digest text`, `run_id text`
   - `occurred_at timestamptz NOT NULL DEFAULT now()`
   - `UNIQUE (incident_id, queue, msg_id)`

3. **`lung.item_lineage` (Item-Level Causal Chain):**
   Connects `Item A (blocked)` -> `remediated by change/config Y` -> `restarted as Item B` -> `Item B (landed)`:
   - `lineage_id uuid PRIMARY KEY`
   - `item_id text NOT NULL` (the child/new item, or current item)
   - `supersedes_item_id text` (the prior blocked/cancelled item it retries, splits, or replaces)
   - `superseded_by_item_id text` (denormalized or indexed reverse lookup; or queried via `supersedes_item_id`)
   - `relation_kind text NOT NULL CHECK (relation_kind IN ('auto_retry','operator_resubmit','salvage_split','remediation_fix','remediation_for'))`
   - `incident_id uuid REFERENCES lung.incidents(incident_id)` (optional link if spawned by/for an incident)
   - `remediation_commit text` (commit SHA or config change that unblocked the retry)
   - `created_at timestamptz NOT NULL DEFAULT now()`
   - Index on `(supersedes_item_id)` and `(item_id)` so `today_summary` and `items_page` can compute `is_superseded` and `is_resolved` in one indexed join.

4. **Derived `resolution_state` in Gateway Views (`today.v1`, `queue.v1`, `item_detail.v1`):**
   A `blocked` outcome is **open/unresolved** if and only if:
   - No row in `lung.item_lineage` has `supersedes_item_id = item.id` whose target item is `claimed`, `ready`, or `landed`, **AND**
   - Any linked `lung.incidents` row (via `incident_occurrences`) is **not** in `('investigating','fixProposed','fixLanded','verifying','resolved')`.
   - When `Item B` (with `supersedes_item_id = Item A`) reaches `landed`, `Item A`'s derived `resolution_state` automatically becomes `'resolved_by_retry'` (linking to `Item B` and `Item B.landed_sha`). When an `incident` reaches `'resolved'`, all its linked `incident_occurrences` become `'resolved_by_incident'` (linking to `incident.resolved_by_commit`).

5. **Enriched `lung.asks` Context Links:**
   `lung.asks.evidence_refs` (already `jsonb` in `pool/sql/plan.sql`) and `initiatives.waiting_ask_id` already exist, but `lung.asks` needs typed optional columns (or validated `evidence_refs` keys) for fast UI deep-linking:
   - `source_item_id text` (e.g. the item that hit hard-cap fuse or `needsClarification`)
   - `source_incident_id uuid REFERENCES lung.incidents(incident_id)`
   - `source_initiative_id uuid REFERENCES lung.initiatives(initiative_id)`
   - `patch_ref text` / `diff_url text` (for hard-cap salvage or protected-path diffs)

6. **Per-Project Budget & Provider Fields (`providers.v1`):**
   Today `providers.v1` returns `providers[]` and `models{}` but omits `limits` (`fusePico`, `wallSeconds`) and `allowance` details, forcing `App.svelte` to hardcode `fusePico: 1000000000000` in the JSON modal. `providers.v1` must return the real `limits` (`soft_budget_pico`, `hard_fuse_pico`, `wall_seconds`) and `allowances` per project so visual controls edit real state without clobbering fields.

---

## 4. Detailed End-to-End UX Journeys (1–6)

Every journey below specifies: **Entry Point -> Screen / Drawer -> User Mental Model -> Exact Actions (Gateway Commands) -> Feedback Loop**.

### Journey 1: 5-Second Morning Check ("Is the fleet healthy? Do you need me?")

- **Entry Point:** Default landing route (`Today` tab).
- **Screen:** `TodayView` (refactored into 4 calm, scannable zones):
  1. **4 KPI Cards (top row):**
     - **Fleet:** `N active` (`M idle/paused`) — click focuses In-Flight section.
     - **Finished (24h):** `X landed` (`Y unresolved` — *only* unresolved blocks, not already-healed ones).
     - **Needs You:** `K` (`K open decisions / escalations`) — highlighted **only** if `K > 0`; click opens Journey 2.
     - **Spend (24h):** `$X.XX` (exact `spentPico` formatted, with budget/ceiling context if configured).
  2. **"Needs You" (Human Decisions Only):**
     - Lists *only* open `lung.asks` (7-part cards), `escalated` incidents, and `unreadableRow` integrity alerts.
     - Clicking any row opens **that exact Decision Drawer** (Journey 2) or **Escalated Incident Drawer** (Journey 3) — **never** a generic table dump.
     - Empty state: *"All clear — 0 decisions waiting on you."*
  3. **"Self-Healing & Systemic Fixes" (Calm System Activity):**
     - Summarizes what the system handled autonomously in the active window (grouped by `incident_id` or `auto_retry` lineage):
       - e.g., `[Resolved] conflictUnresolved (11 items) -> fixed in abc1234 (verified)`
       - e.g., `[Auto-retried -> Landed] 3 transient runFailed blocks`
       - e.g., `[Investigating] fuse (6 items) — investigator running on host X`
     - Clicking any row opens the **Incident / Lineage Detail Drawer** (Journey 3) to inspect the causal chain if curious.
  4. **"In Flight Right Now":**
     - Compact table of running workers (`host`, `project`, `item` title + ID, `phase`, `age`, `spent_pico`).
     - Clicking a row opens the **Item Detail Drawer** (showing live run progress, `Steer` input, and `Cancel` with `Confirmation`).
- **User Mental Model:** *"Green KPIs, Needs You = 0, Self-Healing caught 2 things on its own, 3 workers running. I can close this in 5 seconds—or click the 1 ask waiting on me."*
- **Feedback Loop:** Auto-refresh (5s or SSE delta) updates counts and moves resolved items from *Investigating* to *Resolved* without page flicker.

### Journey 2: Answering a Decision / Escalation

- **Entry Point:** Click an open ask in `Today -> Needs You`, in `NeedsYouView`, or on an `Initiative` (`waiting_ask_id`).
- **Screen / Drawer:** **Focused Decision Drawer** (`DecisionDrawer.svelte` backed by `decisions.v1` detail + `vbm-card` 7-part schema):
  1. **Question:** 1-sentence statement of what is being decided.
  2. **Why It Is Yours:** Plain-language rule (`reason_code` + `why_yours`, e.g., *"This is past the hard money cap (`floor-cap`), which is always yours."*).
  3. **What Could Go Wrong:** `worst_consequence` (reversibility, blast radius, cost in `Pico`, elapsed time).
  4. **Context & Evidence:** Linked `source_initiative_id` (clickable), `source_item_id` (clickable), `source_incident_id` (clickable), and **Patch / Diff Link** (for hard-cap salvage or protected-path proposals, showing changed files and kept patch handle).
  5. **Options (1-Click Typed Responses):**
     - Rendered from `ask.options` (with `recommended` badge on the recommended option), e.g. for a hard-cap salvage:
       - **Approve tranche** (extend allowance / continue)
       - **Salvage & split** (keep partial work + split into smaller items)
       - **Accept** / **Decline & park**
     - Optional `note` text field (stored verbatim in `lung.ask_answers.note`; never used to override options).
     - Silence policy notice: `silence_default` (*"If you do not answer: Nothing happens. The work waits."*).
- **Exact Actions:**
  - Clicking an option triggers `POST /v1/commands` with `{ kind: "answer_decision", decision_id, choice, note, idempotency_key }`.
  - If `ask.floored === true` or `Charter.needsOwner`, the gateway returns `confirmation_required`; the drawer renders the inline `Confirmation` step (*"Confirm irreversible/floored decision"*).
- **Feedback Loop:**
  - Immediate confirmation toast + drawer updates to `stage: authorized`, `status: answered`.
  - Ask immediately disappears from `Today -> Needs You` (and the sidebar badge decrements).
  - Drawer shows the linked outcome / spawned inbox item (`waiting_ask_id` unblocks the initiative, or salvage item appears in `Queue`).

### Journey 3: Investigating a Failure or Systemic Pattern

- **Entry Point:** Click any item in `Today -> Self-Healing & Systemic Fixes`, click a `blocked` or `landed` row in `Queue & Outcomes`, or click `source_incident_id` from a Decision Drawer.
- **Screen / Drawer:** **Focused Incident & Causal Lineage Drawer** (`IncidentDrawer.svelte` / `ItemDetailDrawer.svelte` backed by `incident.v1` / `item.v1` + `flight.v1` pointers):
  - **Header:** Pattern/Item title, state badge (`investigating`, `fixProposed`, `verifying`, `resolved`, `escalated`), `occurrence_count`, project.
  - **Root Cause & Signature:** Typed `IncidentSignature` (`block_kind`, `cause_key`, `model`, `provider`, `failing_stage`) and investigator diagnosis (when diagnosed).
  - **Visual Causal Timeline (Connected Story, Never Disconnected Red Rows):**
    - *Item-level lineage:*
      `[Blocked] Item A (runFailed: leaseLapsed)` -> `[Auto-retry] Item A-retry` -> `[Landed] commit 9a8b7c (Resolved)`
      (Each node is clickable to inspect its `FlightRecord` / `RunFailedCause` / commit SHA.)
    - *Systemic-level lineage:*
      `[6 Occurrences] Pattern: fuse in rounds (Items #1..#6)` -> `[Investigation] inv-42 (diagnosed: item scope too large)` -> `[Fix Proposed] fix-43 (split backlog)` -> `[Landed] commit d4e5f6` -> `[Verified & Resolved] 0/8 post-fix recurrences`
  - **Evidence Pointers:** Links to `FlightRecord` timeline, `RunFailedCause`, and journal/log recall handles (never raw truncated log dumps inline).
- **Exact Actions (Context-Sensitive):**
  - **Ask Steward about this:** Opens Steward Chat pre-seeded with `{ incident_id, item_id, project }` (Journey 5).
  - **Retry with override:** For unresolved/escalated items, opens a focused resubmit form (`resubmit` command with `supersedes = item_id`, editable `intent` / `done_when` / `files` / `profile`, gated by `Confirmation`).
  - **Dismiss / Acknowledge:** Available *only* on `escalated` or `unreadableRow` items (`acknowledge_incident` command) so an operator can clear a resolved/handled escalation with an audit trail; never available as a silent hide on open `lung.asks`.
- **Feedback Loop:** Retrying creates a `supersedes_item_id` lineage edge immediately, turning the original item's status to *Superseded / Retrying* and removing it from any open problem count.

### Journey 4: Steering an Initiative / Priority

- **Entry Point:** Click any initiative row in `InitiativesView` (or click `source_initiative_id` from a Decision/Item Drawer).
- **Screen / Drawer:** **Focused Initiative Drawer** (`InitiativeDrawer.svelte` backed by `initiative.v1` / enriched `register.v1`):
  - **Header:** Goal breadcrumb (`goal_slug — title`), initiative title, `status` badge, `priority`, `next_step`, `waiting_on_kind`.
  - **Open Asks Banner (if `waiting_ask_id` is set):** Shows the exact blocking question with a 1-click **Answer Decision** button (opens Journey 2 directly).
  - **Linked Items (`lung.items`):** List of child items (`draft`, `ready`, `queued`, `claimed`, `landed`, `blocked`) with dependency status and spend (`spent_pico` rolled up across child items). Clicking any child item opens Journey 3's Item Detail Drawer.
  - **Progress Evidence:** Landed commits (`landed_sha`) and verified outcomes attached to `progress_evidence`.
- **Exact Actions:**
  - **Talk to Steward about this initiative:** 1-click button opening Journey 5 with `{ project, initiative_slug, steward }` pre-seeded.
  - **Change priority / Pause / Resume:** Typed `steer_initiative` command (gated by `Confirmation` if changing active charter priority).
- **Feedback Loop:** Answering the blocking ask or submitting work via Steward Chat immediately updates `waiting_on_kind` and shows newly queued items under the initiative.

### Journey 5: Talking to a Steward (Contextual Entry + 1-Click Action Proposals)

- **Entry Point:**
  - *Contextual:* Click **Ask Steward about this** from an Initiative Drawer, Incident Drawer, Item Detail Drawer, or Decision Drawer.
  - *Direct:* Click `Chat` in the sidebar.
- **Screen / Drawer:** `StewardChat` (either slide-over drawer preserving current page context, or full `Chat` tab):
  - **Pre-Seeded Context Chip:** Displays what the steward is looking at (e.g., `Context: initiative/shared-ui-journeys · project: lung`, or `Context: incident/inc-19 · item: task-88`), passed in the `send_chat` / session metadata so the steward starts informed without the user copy-pasting IDs.
  - **Streamed Turn (`chat.v1/stream`):** User message, `notice` reminders, `Reasoning`, `ToolCall` (read-only sandbox), `ContextMeter` (`spentPico`, cache share), and assistant prose.
  - **Typed Action Proposals (`Confirmation` Card Wired):**
    - Because the chat steward runs read-only (`LUNG_JAIL_WORK_RO=1`), when it proposes a fix, resubmit, split, or hold, it emits a typed `proposed_command` event in the stream.
    - The UI renders the existing `Confirmation.svelte` card inline in the assistant message (`title`, `summary`, `project`, `intent`, `doneWhen`, `Approve` / `Dismiss`).
- **Exact Actions:**
  - Clicking **Approve** on the `Confirmation` card dispatches `POST /v1/commands` (`submit`, `resubmit`, `hold`, or `cancel`) with `confirmation_token` and `idempotency_key`.
- **Feedback Loop:** `Confirmation` badge transitions `pending -> approved`, displays the returned `item_id` / `message_id` as a clickable link (opening Journey 3), and refreshes `Queue` / `Today`.

### Journey 6: Managing Providers, Models & Budgets

- **Entry Point:** `Providers & Models` tab in the sidebar.
- **Screen:** `ProvidersView` (replacing the raw JSON `<textarea>` modal in `App.svelte` with structured visual controls):
  - **Per-Project Card:**
    1. **Provider Connections:** Visual list of configured providers (`ref`, `kind`, `priority`, `credential.ref` + `source`, `allowance_id`), with add/reorder/disable controls (never exposing raw secret values—credentials remain Doppler/secret refs).
    2. **Model Routing Matrix (Primary + Fallback Chain):** For each `class` (`worker`, `steward`, `investigator`, `judge`, `chat`), visual dropdowns/chips for:
       - **Primary hop:** `providerRef` + `model` + `cache` policy.
       - **Fallback chain:** Ordered list of fallback hops (`+ Add fallback`, reorder arrows, remove).
    3. **Budgets & Runaway Ceilings:** Structured numeric/USD inputs (converted cleanly to/from `spentPico` strings, never floats) for:
       - **Soft allowance / warning budget** (`soft_budget_pico`)
       - **Hard money fuse** (`hard_fuse_pico` — `LUNG_FUSE_USD` equivalent)
       - **Wall-time ceiling** (`wall_seconds`)
    4. **Advanced (Read-Only / Escape Hatch):** Collapsible preview of the generated `providers.v1` JSON that `lung-queue providers import` will validate—never the primary editing surface.
- **Exact Actions:**
  - Clicking **Save Changes** validates locally (non-empty primary route, valid positive integers) and sends `POST /v1/commands/providers-import` (or typed `update_providers` command, gated by `Confirmation` if raising `hard_fuse_pico` per `floor-cap`).
- **Feedback Loop:** Server runs `lung-queue providers import` validation; on success, returns updated `providers.v1` and shows a confirmation toast; on validation error, highlights the exact field/route that failed.

---

## 4A. Human-Level Framing: Programs/Fronts, Steward Narrative, Causality Graph, and the Graveyard

To support human oversight across multiple projects without drowning operators in raw task logs or flat tables, the shared UI and gateway contract (`gateway.md`) extend the core journeys above with five structural patterns. All data backing these views lives in typed Postgres tables (`0080`), never browser state or prose heuristics.

### 4A.1 Programs / Fronts Framing & Top-Level Project Switcher

- **Top-Level Project Switcher:** A persistent switcher in the application shell header lets the operator scope all views (`Today`, `Map / Rel`, `Initiatives`, `Queue`, `Graveyard`) to **All Projects** or a specific registered project (spanning framework, libraries, and products). Project entries come from the Postgres `projects` registry—never hardcoded names.
- **Programs / Fronts:** Within a project (or across the portfolio), initiatives and items are grouped under named strategic **Programs / Fronts** (derived from typed `goals` / `program_slug` fields). Every front shows its current posture, active fronts count, and roll-up spend so the operator reasons about strategic progress rather than isolated queue rows.

### 4A.2 Unit-of-Work Clarity & Causality Graph (`Rests on` / `Unlocks` + `Map / Rel`)

Every step of work (item or initiative) surfaces four fields consistently in its list row, detail drawer, and graph node:

1. **Open Units of Work & Active Leases:** Lists open child/peer units alongside active leases (`holder`, `lease_age`, `lease_expires_at`), ordered **newest lease first** so current ownership and staleness are immediately visible.
2. **Steward Prose Progress:** A concise, regularly updated prose progress description authored by the project steward (`progress_summary` on `lung.initiatives` / `lung.items`), replacing raw log tails or terse slugs as the primary status readout.
3. **"Rests on" & "Unlocks" Causality Graph:**
   - **Rests on (upstream):** Prerequisites and blocking dependencies that must land or resolve before this work can proceed.
   - **Unlocks (downstream):** Downstream items, initiatives, or fronts that become unblocked the moment this unit lands.
   - Rendered as first-class clickable chips/edges inside every `ItemDetailDrawer` and `InitiativeDrawer`.
4. **Dedicated `Map / Rel` View:** A top-level view (`MapRelView`) visualizing the `rests_on` / `unlocks` DAG across Programs/Fronts, highlighting critical paths, active leases, and where a single blocked node holds downstream work.

### 4A.3 Latest Update from the Steward on `Today`

`TodayView` includes a dedicated **Latest Update from the Steward** narrative card (scoped to the active project switcher selection):
- Displays the steward's short prose synthesis of what moved, what stalled, and what is next (backed by a typed `lung.steward_updates` row with `published_at` and `steward_identity`).
- Renders clickable chips under **"Mentioned in this update"** from a typed `mentioned_refs` array (`{ kind: 'initiative' | 'decision' | 'incident' | 'item', id, label }`), linking directly to the exact drawer. The UI never parses prose with regexes to guess entity links.

### 4A.4 The Graveyard ("Every approach that died, and why")

A dedicated, calm top-level view (`GraveyardView`) captures abandoned, refuted, or superseded approaches instead of leaving them to clutter active attention lists or `Initiatives`:
- **Typed Record (`lung.graveyard_entries`):** `entry_id`, `project`, `program_slug`, `title`, `approach_summary`, `death_reason` (why it failed, was refuted, or was superseded), `evidence_refs` (linked incident, blocked item, or decision), `superseded_by_ref`, and `contraindicated_principle_id` (feeding Layer 2 contraindicated principles in the learning/impact memory so future stewards and workers do not repeat dead ends).
- **Calm UX:** Read-only by default with filtering by Program/Front and death reason; clicking an entry opens its causal evidence (commit, incident, or decision drawer).

### 4A.5 Strict Honesty Labels Everywhere

Every item, initiative, front card, and `Map / Rel` node must display an explicit, typed honesty label derived from database state—never implied by prose:
- **Checked / Landed:** Verified at Tier 1 / RC gate with a recorded `landed_sha` (or `incident.state = 'resolved'` with `resolved_by_commit`).
- **In Flight / Leased:** Currently claimed by a worker with an active, unexpired lease.
- **On-Paper / Planned:** Drafted spec, queued/waiting item, or unverified proposal not yet landed or checked.

---

## 5. Ordered ~150-Line Implementation Slices

Each slice is scoped to ~150 lines of production code, lands green on `main`, and leaves the app usable at every step.

| Order | Slice | Layer / Files | What It Delivers | What It Deletes / Replaces |
|---|---|---|---|---|
| **1** | **Postgres Lineage & Incident Schema** | `pool/sql/incidents.sql` (additive DDL: `lung.incidents`, `lung.incident_occurrences`, `lung.item_lineage`, `lung.asks` source link columns) | Typed relational links for item retries, remediation commits, and grouped systemic incidents. | Eliminates reliance on `-retry` string suffix alone for lineage. |
| **2** | **Lineage-Aware `today_summary` & `items_page`** | `pool/sql/lung.sql` (`today_summary`, `items_page`) | Filters `today_summary` to **unresolved** escalations/asks; computes `resolution_state`, `superseded_by_item_id`, and `incident_id` on `QueueRow`; adds `self_healing` summary feed. | Deletes raw, unfiltered `recent_blocks` from `needs_attention`. |
| **3** | **Gateway Detail & Command Endpoints** | `gateway/server.ts`, `ui/src/lib/gateway.ts` | Adds `item.v1`, `incident.v1`, `initiative.v1` detail views + `answer_decision`, `resubmit`, `acknowledge_incident`, and `steer` command routes with `idempotency_key` & `Confirmation` challenge. | Replaces read-only dead-ends in `gateway.ts`. |
| **4** | **Today Refactor: Human vs. System Boundary** | `ui/src/lib/TodayView.svelte`, `ui/src/App.svelte` | Splits Today into **Needs You** (asks/escalations only) and **Self-Healing & Systemic Fixes** (calm causal feed); wires every click to open the exact target drawer instead of dumping to `Queue`. | Deletes `targetForAttention -> "queue"` dead-end routing. |
| **5** | **Focused Decision Drawer (`NeedsYou` + `Confirmation`)** | `ui/src/lib/DecisionDrawer.svelte`, `ui/src/lib/NeedsYouView.svelte` | 7-part `DecisionCard` view with `why_yours`, `worst_consequence`, patch/diff link, 1-click typed option buttons, optional note, and two-phase `Confirmation`. | Replaces read-only `NeedsYouView` cards. |
| **6** | **Causal Lineage & Incident Detail Drawer** | `ui/src/lib/IncidentDrawer.svelte`, `ui/src/lib/QueueView.svelte` | Visual causal timeline (`Blocked -> Remediation -> Retry -> Landed` and `N Occurrences -> Investigation -> Fix -> Verified`), `FlightRecord` / log pointers, `Retry with override`, and `Ask Steward`. | Replaces minimal read-only `QueueView` drawer. |
| **7** | **Initiative Detail Drawer & Contextual Steward Chat** | `ui/src/lib/InitiativeDrawer.svelte`, `ui/src/lib/InitiativesView.svelte`, `ui/src/lib/StewardChat.svelte` | Initiative drawer (linked items, blocking ask, spend); contextual **Ask Steward** launch from any drawer; wires `Confirmation.svelte` into `StewardChat` for 1-click approval of steward-proposed inbox items. | Replaces static 4-field inline expand in `InitiativesView` and unwired `Confirmation.svelte`. |
| **8** | **Visual Providers, Models & Budgets Controls** | `ui/src/lib/ProvidersView.svelte`, `gateway/server.ts` | Exposes real `limits` and `allowances` in `providers.v1`; replaces raw JSON `<textarea>` modal in `App.svelte` with structured provider, primary/fallback route, and USD/pico budget controls. | Deletes `providerJsonText` raw JSON modal and hardcoded `fusePico` defaults in `App.svelte`. |
| **9** | **Causality Graph (`rests_on` / `unlocks`), Leases & Honesty Labels** | `gateway/server.ts`, `ui/src/lib/gateway.ts`, `ui/src/lib/IncidentDrawer.svelte`, `ui/src/lib/InitiativeDrawer.svelte`, `ui/src/lib/MapRelView.svelte` | Adds `rests_on`, `unlocks`, `active_leases` (newest first), `progress_summary`, and `honesty_state` (`checked_landed` / `in_flight` / `on_paper`) to `item.v1` and `initiative.v1`; renders them in item/initiative drawers and the `Map / Rel` DAG view with top-level project switcher scoping. | Replaces flat `deps: string[]` text list in drawers. |
| **10** | **Steward Update Narrative Card on `Today`** | `pool/sql/lung.sql`, `gateway/server.ts`, `ui/src/lib/TodayView.svelte` | Adds `lung.steward_updates` (`summary`, `mentioned_refs[]`) to `today.v1`; renders the Latest Update from the Steward card on `Today` with clickable *"Mentioned in this update"* chips opening the target initiative, decision, or incident drawer. | Replaces manual status hunting across tabs. |
| **11** | **The Graveyard View & Contraindicated Linkages** | `pool/sql/lung.sql`, `gateway/server.ts`, `ui/src/lib/GraveyardView.svelte` | Adds `lung.graveyard_entries` (`graveyard.v1`) and the calm `Graveyard` tab showing abandoned/refuted approaches, why they died, evidence links, and Layer 2 contraindicated principle references, filtered by project and program/front. | Removes dead/superseded approaches from active attention and initiative lists. |

---

## 6. Verification & Candour (What Was Not Verified)

- **Documents-only scope:** No Lean build (`lake build`), SQL migration, TypeScript check (`tsc`), Vitest suite, or live `lung-gateway` / Postgres query was executed.
- **Read from workspace:** `AGENTS.md`, `docs/studies/shared-ui/{gateway,components,plan}.md`, `docs/studies/self-healing/design.md`, `docs/studies/self-governance/duties.md`, `docs/studies/impact/{model,learning,libraries}.md`, `ui/src/App.svelte`, `ui/src/lib/{TodayView,QueueView,NeedsYouView,InitiativesView,DecisionsView,ProvidersView,UnderHoodView,StewardChat,gateway.ts}`, `ui/src/lib/agent-elements/Confirmation.svelte`, `gateway/server.ts`, `pool/sql/{lung,plan}.sql`.
- **Assumptions / unverified items:**
  1. `spec/LungSpec/Incident*.lean` and `Triage.lean` are designed in `docs/studies/self-healing/design.md` but do not yet exist in `spec/LungSpec/` in this checkout; Slices 1–2 assume the self-healing tables (`lung.incidents`, `lung.incident_occurrences`) are introduced alongside or ahead of the full Lean `Verify` loop.
  2. `lung-queue providers` CLI output schema for `limits` and `allowances` was inferred from `App.svelte` lines 186–209 and `gateway/server.ts` lines 618–624 (`impl/Lung/PoolQueue.lean` was not read).
  3. `StewardChat` typed `proposed_command` emission depends on `lung-agent` / `ChatTrace` emitting structured tool/proposal envelopes; the exact `ChatTrace.Body` variant name for proposed inbox commands was not checked in `spec/LungSpec/ChatTrace.lean`.
