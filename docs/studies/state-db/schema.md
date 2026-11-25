# State in the Database, Part 1 of 3: The Plan Layer, Decisions, Asks, Hierarchy, and Core Schema

Status: design specification (documents only, 2026-11-22). No `spec/`, `impl/`, `pool/`, `scripts/`, profile, or charter files are modified by this document.

This document specifies the core relational state model for lung under decision `0080-state-lives-in-the-database.md`: where every piece of operational state lives, how the missing **plan layer** bridges charters and backlog items, how decisions and human asks (unified with impact decision cards) work as database records and inbox events, how tenancy and row-level security (RLS) work portably across local Postgres and managed Postgres, and what belongs in Postgres versus ClickHouse.

---

## 0. Hard Rules and Architectural Premises

1. **One shared Postgres database for all operational state.** Whether running on a local LAN Postgres instance or a managed cloud Postgres instance, the schema, migrations, RLS policies, and Lean/driver code are identical; only the connection pointer differs.
2. **Nothing operational is state in a file.** Backlogs, charters, decisions, hierarchy, plans, initiatives, host profiles, identity registries, limits, allowances, scoreboard floors and targets, cursors, leases, asks, answers, outcomes, and run records are database rows—never JSON or markdown files in a repository or on a host.
   - **What stays in a project repository:** code, Lean specs, proofs, build/verification/landing configuration (`.land/`, vendored libraries, gate scripts), and authored design prose (theory, studies, architecture explanations).
   - **Generated views:** Any register, roadmap, report, or decision page a person reads is a **generated view** queried from database rows, never a hand-edited source of truth.
3. **Host bootstrap is one pointer; fail closed when unreachable.** A host holds only the database endpoint and credential from the secret manager. If Postgres is unreachable, the system **waits and fails closed**—there is no local file cache, spool, or fallback. A fresh host or ephemeral agent with the pointer needs nothing else.
4. **ClickHouse is for output only.** Telemetry, OpenTelemetry-shaped events, journals, logs, metrics, and rollups are append-only analytical output in ClickHouse. The control plane never reads ClickHouse to decide or act.
5. **Memory is separate from state.** Fuzzy experiential memory (notes, embeddings, semantic recall) lives in its own `memory` schema (`pgvector`) on the same Postgres server and is never mixed with exact operational state.
6. **Triggers are inbox messages.** A wake or reminder is an inbox item (`pgmq` message, optionally with a visibility delay). No host timer, cron unit, or daemon loop starts a steward or engineer directly; `pg_notify` is a wake hint only.
7. **One core, profiles as data, Lean-first.** Record types, state transitions, invariants, and migration descriptors are specified and proved in Lean (`spec/`) before SQL/driver wiring.
8. **Portability.** Use only standard Postgres features and `pgmq` (available on both local Postgres and managed Postgres). Express tenancy and project access via Row-Level Security (RLS), never relying on superuser privileges or local filesystem state.

---

## 1. The Plan Layer (`goal` → `initiative` → `item` → `queue_entry` → `outcome`)

### 1.1 The Missing Layer

Previously, lung had project **goals** (in charters) and flat **backlog items** (`LungSpec.Backlog`), with nothing between them. Multi-step threads of work—their status, immediate next step, what they wait on, which human decision blocks them, and their accumulated evidence—lived only in hand-kept work registers or agent context.

The plan layer introduces **initiatives** between goals and items, and links items to live queue deliveries and terminal outcomes:

```
charters ──▶ goals ──▶ initiatives (threads) ──▶ items ──▶ queue_entries (pgmq) ──▶ outcomes
                          │                        │
                          ├──▶ cross_project_deps  └──▶ item_deps (within-project DAG)
                          └──▶ asks (waiting human decisions)
```

### 1.2 Records and Keys

| Entity | Primary Key | Natural / Stable Key | Purpose |
|---|---|---|---|
| `goals` | `goal_id` (UUIDv7) | `(project_id, slug)` | Owner-set objective with priority/weight, target metric/value, and horizon. |
| `initiatives` | `initiative_id` (UUIDv7) | `(project_id, slug)` | A coherent thread of work pursuing one or more goals; replaces hand-kept register threads. |
| `items` | `item_id` (UUIDv7) | `(project_id, slug)` | A small, single-outcome, file-disjoint unit of work factored from an initiative (replaces `docs/backlog/*.json`). |
| `item_deps` | `(item_id, depends_on_item_id)` | — | Directed acyclic dependency edge between items in the same project. |
| `cross_project_deps` | `dep_id` (UUIDv7) | `(dependent_initiative_id, upstream_project_id, upstream_ref)` | Explicit dependency of an initiative (or item) on another project's initiative, item, or signed release. |
| `queue_entries` | `(q, msg_id)` | `(q, idempotency_key)` | Live `pgmq` message + `lung.sent` / `lung.hold` tracking a dispatched item or inbox wake. |
| `outcomes` | `(q, msg_id)` | `outcome_id` (UUIDv7) | Immutable terminal result of a queue delivery (`landed`, `blocked`, `cancelled`, `answered`), with typed cause, spend, and commit SHA. |

### 1.3 What an Initiative Carries

An `initiative` row holds exact, typed operational state:

- **`initiative_id`** (UUIDv7, immutable) and **`project_id`** (FK → `projects`).
- **`goal_id`** (FK → `goals`, primary goal) + optional secondary links in `initiative_goals`.
- **`title`** and **`summary`** (short authored description).
- **`status`**: closed enum `proposed | active | waiting_decision | blocked | paused | completed | abandoned`.
- **`next_step`**: typed next action (`plan_items | dispatch_ready | wait_for_ask | wait_for_upstream | verify_outcome | close | none`) plus a concise `next_step_note` for human-readable register views.
- **`waiting_on_kind`** and **`waiting_on_ref`**: typed blocker (`none | ask | upstream_project | item_block | capacity | hold`) and its typed foreign reference.
- **`waiting_ask_id`**: nullable FK → `asks(ask_id)` pointing directly to the person's decision it waits for.
- **`progress_evidence`**: typed JSONB array of verified evidence pointers (`{ kind: "commit" | "outcome" | "metric" | "release", ref, at, summary }`), appended only from independent records (never self-asserted prose).
- **`priority`** (integer, lower runs first) and **`version`** (monotonic `bigint` for optimistic CAS).

### 1.4 State Machines and Lean-First Theorems

Every entity in the plan layer has a pure state machine in `spec/` (`LungSpec.PlanState` / `vbm-work`) with a total `step` function and proved invariants before any SQL/handler wiring:

#### Initiative Lifecycle
- **States:** `proposed → active ↔ waiting_decision | blocked | paused → completed | abandoned` (`completed` and `abandoned` are terminal).
- **Legal transitions:**
  - `activate`: `proposed → active` (requires valid `goal_id` in same project and non-empty `next_step`).
  - `waitForAsk(ask_id)`: `active → waiting_decision` (requires `ask_id` open in `asks`).
  - `resumeFromAsk(answer)`: `waiting_decision → active` (only when `waiting_ask_id` has a recorded `answered` / `withdrawn` resolution; never on timeout/silence).
  - `block(reason)` / `unblock`: `active ↔ blocked`.
  - `pause` / `unpause`: `active | blocked ↔ paused` (owner/steward hold).
  - `complete(evidence)`: `active → completed` (requires: zero non-terminal child `items`, zero open `waiting_ask_id`, all `cross_project_deps` satisfied, and non-empty `progress_evidence`).
  - `abandon(reason)`: non-terminal → `abandoned`.

#### Item Lifecycle
- **States:** `draft → ready → queued → claimed → landed | blocked | cancelled` (`landed` and `cancelled` are terminal; `blocked` can transition back to `ready` via `retry`/`requeue` or `cancelled`).
- **Attaching items and goals:** Every `item` belongs to `project_id` and optionally `initiative_id` (nullable only for unscheduled/emergency ops items; planned work always names `initiative_id`). Every `initiative` belongs to `goal_id` (and `project_id`).

#### Theorems Required in `spec/`
1. **`initiative_complete_requires_all_closed`**: `step s (.complete ev) = .ok s'` implies all child items are `landed` or `cancelled`, `waiting_ask_id = none` (or its ask is resolved), all `cross_project_deps` are `satisfied`, and `ev ≠ []`.
2. **`waiting_decision_never_auto_resumes`**: no `tick` or `timeout` event transitions `waiting_decision → active`; only an explicit `askAnswered` or `askWithdrawn` event does.
3. **`item_ready_sound_and_complete`**: extending `LungSpec.Backlog.ready_sound` / `ready_complete`: an item is `ready` iff it is not `landed`/`queued`/`blocked`/`cancelled`, all same-project `item_deps` are `landed`, and its parent initiative is `active` (not `paused`, `waiting_decision`, `blocked`, or `abandoned`).
4. **`select_disjoint_and_bounded`**: preserved verbatim from `Backlog.select_disjoint` / `select_bounded` across all `ready` items in a project.
5. **`cross_project_dep_blocks_initiative`**: if any `cross_project_deps` row for an initiative has `satisfied_at IS NULL`, the initiative's items are excluded from `ready` (or the initiative cannot enter `completed`).
6. **`terminal_states_absorbing`**: `completed`, `abandoned` (initiatives) and `landed`, `cancelled` (items) have no outgoing transitions except explicit administrative `reopen` (which creates a new version/event).
7. **`plan_fold_deterministic`**: replaying `plan_events` in `seq` order produces the exact `initiatives` and `items` projection.

### 1.5 Cross-Project Dependencies

A cross-project dependency is held in `cross_project_deps` rather than overloading `item_deps`:
- **`dependent_initiative_id`** (FK → `initiatives`, in project A).
- **`upstream_project_id`** (FK → `projects`, project B).
- **`upstream_kind`**: `'initiative' | 'item' | 'release_tag'`.
- **`upstream_id`**: UUID or release tag string in project B.
- **`contract_note`**: short typed description of what project A needs from B (e.g., `"vbm-card v0.2.0 signed release"`).
- **`satisfied_at`** / **`satisfied_evidence`**: set transactionally when project B's upstream initiative completes, item lands, or signed release is recorded.

Because both projects live in the same Postgres database, project A's steward checks `cross_project_deps` via a single read query (permitted by cross-project read-only status visibility in RLS or a security-definer status view) without cloning project B's repository.

### 1.6 The Order the Steward Reads State

On every wake (triggered by an inbox message—either an `outcomeWake` or a delayed `timerWake`), a project steward executes a single deterministic read sequence (matching `docs/theory/stewardship.md` §6 and `StewardPlan.Inputs`):

1. **Scope & Charter:** `projects`, `charters` (current version, budget envelope, provider profile, stall window), `authority_delegations`.
2. **Holds & Health:** active `holds` (fleet or project), `scoreboard_floors` and latest readings, recent `outcomes` since `steward_cursors.last_seen_outcome` (`(at, msg_id)`) for `Pace.circuit`.
3. **Open Asks & Newly Answered Asks:** `asks` where `status = 'open'` (do not re-ask; park waiting threads) and `asks` answered since `steward_cursors.last_seen_ask_at` (resume `waiting_decision` initiatives).
4. **Goals & Initiatives:** active `goals`, `initiatives` (ordered by `priority`, checking `cross_project_deps` satisfaction).
5. **Backlog & Live Queue:** `items` for `active` initiatives, `item_deps`, live `lung.snapshot(pool)` (queued IDs and held file `keys`), fleet-wide `freeSlots`, and `allowance_ledger` remaining balances.
6. **Plan & Commit:** run `StewardPlan.plan` in `spec/`; in one database transaction, enqueue selected `submit` items into `pgmq`, open any `askOwner` / `proposeGoalChange` records in `asks`, update `initiatives.next_step`, and advance `steward_cursors`.

### 1.7 Generated Views: Work Register and Duty-10 Report

Both the owner's hand-kept **work register** and the **steward's report (decision 0053 duty 10)** become pure SQL/Lean queries over these tables:

- **Work Register View (`v_work_register`):**
  - *Threads (Initiatives):* `SELECT i.*, g.slug AS goal_slug, a.question AS waiting_question FROM initiatives i JOIN goals g ON ... LEFT JOIN asks a ON i.waiting_ask_id = a.ask_id WHERE i.status NOT IN ('completed', 'abandoned') ORDER BY i.priority, i.created_at`.
  - *Decisions Waiting:* `SELECT * FROM asks WHERE status = 'open' ORDER BY priority_rank, created_at`.
  - *Operating Facts & Process Rules:* queried from `charters` (budgets, provider profiles), `decisions` (`status = 'accepted'`, ordered by `decision_number`), and `host_profiles` (capacity).
  - *What is Running:* `SELECT * FROM lung.snapshot('pool')` joined to `items` and `initiatives`.
- **Steward Report View (`0053` Duty 10, `StewardReport`):**
  1. **Scoreboard first:** latest readings vs `scoreboard_floors` and `goals.target` from `health_readings` / `scoreboard_floors`.
  2. **What changed since `steward_cursors.last_reported_at`:** `outcomes` (`landed`, `blocked` by typed kind), `initiatives` that transitioned state, and `asks` answered/opened in `(last_reported_at, now]`.
  3. **What is open:** count of `ready` items, `blocked` items awaiting rescue/triage, and open `asks`.
  - Emitted to the owner's inbox only when `changed` is non-empty or health status changed (`StewardReport.due`).

---

## 2. Decisions (`decisions`, `decision_links`, `decision_events`)

### 2.1 The Decision Record

Decisions are audit-trail records stored in Postgres for every project (not all projects have a git repository). Existing `docs/decisions/00*.md` files are imported once into `decisions` and remain in git only as authored design prose referenced by `design_doc_refs`:

- **`decision_id`** (UUIDv7, PK).
- **`decision_number`** (`integer`, unique within scope or global monotonic sequence `nextval('decision_number_seq')`, eliminating filename numbering collisions across concurrent workers).
- **`scope_type`**: `'tenant' | 'organisation' | 'portfolio' | 'project'`.
- **`scope_id`**: UUID referencing the bound `tenant`, `organisation`, `portfolio`, or `project`.
- **`area`**: text tag/array (`areas text[]`, e.g. `{'state-db', 'security', 'queue'}`) for typed filtering.
- **`title`**: text.
- **`status`**: `'proposed' | 'accepted' | 'superseded' | 'rejected'`.
- **`decided_at`**: `timestamptz` (nullable while `proposed`).
- **`decided_by`**: FK → `principals(principal_id)` (nullable while `proposed`).
- **`sections`**: structured JSONB matching a proved Lean decoder (`context`, `decision`, `consequences`, `open_questions`, `alternatives_considered`).
- **`design_doc_refs`**: `text[]` of repo paths / commit SHAs (e.g., `docs/studies/state-db/schema.md`)—decisions point to design docs without duplicating them.
- **`decision_links`**: `(from_decision_id, to_decision_id, link_kind)` where `link_kind ∈ {'supersedes', 'amends', 'builds_on'}`.

### 2.2 Rendered Views and Typed Queries

- **Prose decision pages as a rendered view:** Any markdown page or web view of decisions is rendered deterministically from `decisions` + `decision_links` (sorted by `decision_number`).
- **How an agent reads binding decisions:** Instead of grepping `docs/decisions/*.md`, an agent or steward runs a typed query through `StatePort`:
  ```sql
  -- All accepted decisions binding project P (including its portfolio, org, and tenant)
  SELECT d.*
  FROM decisions d
  WHERE d.status = 'accepted'
    AND (
      (d.scope_type = 'project'      AND d.scope_id = $project_id) OR
      (d.scope_type = 'portfolio'    AND d.scope_id = $portfolio_id) OR
      (d.scope_type = 'organisation' AND d.scope_id = $org_id) OR
      (d.scope_type = 'tenant'       AND d.scope_id = $tenant_id)
    )
    AND ($area IS NULL OR $area = ANY(d.areas))
  ORDER BY d.decision_number ASC;
  ```
  Superseded and rejected decisions are excluded by `status = 'accepted'` while remaining auditable in the table.

---

## 3. Asks and Answers (`asks`, `ask_answers`, `ask_events`)

Asks and answers unify `StewardPlan.Ask`, `StewardPlan.proposeGoalChange`, `LungSpec.Hold` escalations, and `docs/studies/impact/`'s `vbm-card` (`DecisionCard`, `impact_decision`, `impact_answer`) into **one** human-in-the-loop record. `LungSpec.Asks` (legacy file/issue-tracker ledger) is retired and deleted when this lands.

### 3.1 Lifecycle

- **Status (`ask_status`):** `'open' | 'answered' | 'changed' | 'withdrawn'`.
  - `open`: awaiting an eligible human's response.
  - `answered`: first valid answer recorded (`ask_answers`).
  - `changed`: a later valid answer superseded the prior answer (`supersedes_answer_id`).
  - `withdrawn`: the requester/steward/owner withdrew the ask before or after execution.
- **Execution Stage (for action-gating cards):** `'proposed' | 'authorized' | 'executed' | 'verified'` (kept separate from `ask_status` so a human always sees what has already happened).

### 3.2 Structure of an Ask (7-Part Decision Card)

Every `asks` row carries the typed fields required by `vbm-card` (total constructor in Lean refuses any incomplete card):

1. **`question`**: one-sentence summary of what is being decided.
2. **`reason_code`** & **`why_yours`**: typed reason (`floor-protected-path`, `floor-credential`, `floor-unrecoverable`, `floor-outside-project`, `floor-cap`, `floor-rule-meaning`, `floor-commitment`, `unassessed`, `at-or-above-cut`, `budget_missing`, `circuit_open`, `regressed`, `goal_change`, `clarification`) + one-sentence explanation.
3. **`worst_consequence`**: typed consequence summary (likelihood, severity, reversibility + verified way back, priced cost in `cost_pico`, reach).
4. **`options`**: typed JSONB array of options, containing **exactly one** `recommended`, the smallest in-scope option, and a `decline_and_park` option.
5. **`silence_default`**: `'wait' | 'decline_and_park'` (**never `'accept'`**; silence is never approval).
6. **`controls`**: available decision actions + optional line-adjustment actions (`explicitCut`, `setCap(0)`) when not floored.
7. **`evidence_refs`**: linked `initiative_id`, `item_id`, `run_id`, `outcome_id`, `assessment_id`, `commit_sha`.

Plus routing and correlation fields: `project_id`, `accountable_principal_id`, `requester_identity_id`, `thread_key`, `floored` (`boolean`), `priority_rank`, `presented_at`.

### 3.3 Answer as an Inbox Event and Audit Trail

1. **Answering emits an inbox event:** When an eligible responder submits an answer via any channel (web UI, chat-gateway inline button, CLI), the gateway/port in **one transaction**:
   - Inserts an append-only row into `ask_answers` (`answer_id`, `ask_id`, `responder_principal_id`, `responder_kind` `'human' | 'delegate'`, `accountable_principal_id`, `choice`, `note`, `supersedes_answer_id`, `presented_at`, `answered_at`, `rubber_stamped`).
   - Updates `asks.status` (`'open' → 'answered'`, or `'answered' → 'changed'`) and `asks.current_answer_id`.
   - Enqueues an inbox wake message (`pgmq.send`) addressed to `asks.requester_identity_id` with `about = asks.initiative_id` / `run_id` and `thread = asks.thread_key`.
2. **Silence is never approval:**
   - When an ask opens, a reminder message is enqueued in `pgmq` with a **visibility delay** (`p_delay` from owner policy). When it becomes visible, the handler checks `asks.status`: if still `'open'`, it sends a reminder (never auto-approving) and optionally re-enqueues the next reminder.
3. **Changing an answer (`supersedes_answer_id`):**
   - Prior answers remain immutable in `ask_answers`.
   - If the action is `authorized` (not yet `executed`), execution is cancelled; if `executed` with a verified way back (`undoable`/`costly`), the reversal item is enqueued; if `unrecoverable`, the audit trail records that reversal is impossible.
4. **Delegate exclusion:** If `responder_kind = 'delegate'`, `floored` must be `false` (enforced by check/trigger and Lean theorem `floor_never_delegate`), and `rubber_stamped` / `delegate` answers never count as frontier evidence in `impact_preference_event`.

---

## 4. Charters, the Hierarchy, Assignments, and Authority

### 4.1 The Hierarchy

All organisational structure is relational data with stable UUIDv7 keys:

- **`tenants`**: `(tenant_id, slug, name, status, created_at)` — top-level isolation boundary.
- **`organisations`**: `(org_id, tenant_id, slug, name, created_at)`.
- **`portfolios`**: `(portfolio_id, tenant_id, org_id, slug, name, created_at)`.
- **`projects`**: `(project_id, tenant_id, portfolio_id, org_id, slug, name, repo_url, default_branch, status, created_at)`.

### 4.2 Charters (`charters`, `charter_versions`)

Charters exist at any scope (`'organisation' | 'portfolio' | 'project'`), so portfolio and organisation budgets/ceilings are checked transactionally alongside project charters:

- **`charter_id`** (UUIDv7), **`scope_type`**, **`scope_id`**, **`version`** (`integer`, strictly monotonic).
- **`budget_amount_pico`** (`numeric(39,0)` or `bigint` — exact picodollars) and **`budget_window_s`** (`bigint`).
- **`stall_window_s`** (`bigint`), **`owner_principal_id`** (FK → `principals`).
- **`provider_profile`** (JSONB matching `0072` Addendum: ordered `providers` list with `CredentialSource` references—never secret values—`Allowance` definitions, and ordered `Route` per class with fallbacks).
- **`policy_ceilings`** (JSONB: `org_ceiling`, `portfolio_ceiling`, `project_ceiling`, `silence_default`, `card_budget`).
- **`charter_versions`**: append-only history of every charter version with `changed_by`, `change_reason`, `ask_id` (proving owner authorization), and `created_at`.

### 4.3 Assignments (`identities`, `project_assignments`, `host_profiles`)

- **`identities`** (replaces `~/.lung/mesh.json`): `(identity_id, tenant_id, name, profile, orientation_ref, memory_banks, channel_bindings, active)`. Any host can run an instance of any identity.
- **`project_assignments`**: `(assignment_id, tenant_id, scope_type, scope_id, identity_id, role_label, active, assigned_at)` — maps which steward watches which project, portfolio, or organisation.
- **`host_profiles`** (replaces `~/.lung/host.json`): `(host_id, tenant_id, name, repos, labels, capacity_facts, credential_refs, active, updated_at)` — holds host capacity (`claim_reserve_gb`, `lanes`, pressure ceilings) and credential reference **names** (never secret values).

### 4.4 Who May Answer for Whom (`principals`, `authority_delegations`)

- **`principals`**: `(principal_id, tenant_id, kind 'human' | 'service', display_name, channel_identities jsonb, active)`.
- **`authority_delegations`**: `(delegation_id, tenant_id, scope_type, scope_id, accountable_principal_id, delegate_principal_id, allowed_classes text[], allow_floored boolean NOT NULL DEFAULT false CHECK (allow_floored = false), expires_at, created_at, revoked_at)`.
  - **`allow_floored = false` is enforced at the database constraint level** as well as in Lean (`floor_never_delegate`): no delegation row can ever authorise a delegate to answer a floored ask.
  - Default accountable human for any project is `charters.owner_principal_id`; if none is set, asks wait for an explicit owner assignment (fail closed).

---

## 5. The Schema, Migrations, and the Typed State Port

### 5.1 Core Tables Summary (Append-Only vs. Mutable)

#### A. Append-Only Event & Ledger Tables (Immutable)
1. **`pgroll.migrations`**: managed by `pgroll` as the schema migration ledger (replaces custom `schema_migrations`, decision `0082`).
2. **`charter_versions`**: `(charter_id, version, snapshot jsonb, changed_by, ask_id, created_at)` — PK `(charter_id, version)`.
3. **`decision_events`**: `(event_id uuid PK, decision_id uuid, seq bigint, event_kind text, payload jsonb, actor_id uuid, created_at)`.
4. **`plan_events`**: `(event_id uuid PK, project_id uuid, entity_kind 'goal'|'initiative'|'item', entity_id uuid, seq bigint, event_kind text, payload jsonb, actor_id text, created_at)` — source log from which `goals`, `initiatives`, and `items` transitions are audited/folded.
5. **`ask_answers`**: `(answer_id uuid PK, ask_id uuid FK, responder_principal_id uuid, responder_kind text, accountable_principal_id uuid, choice text, note text, supersedes_answer_id uuid FK, presented_at timestamptz, answered_at timestamptz, rubber_stamped bool, created_at)`.
6. **`ask_events`**: `(event_id uuid PK, ask_id uuid FK, event_kind text, payload jsonb, actor_id text, created_at)`.
7. **`allowance_ledger`**: `(entry_id bigint GENERATED ALWAYS AS IDENTITY PK, tenant_id uuid, allowance_id text, version bigint, entry_kind 'reserve'|'settle'|'release'|'topup'|'snapshot'|'drift', unit text, amount numeric(39,0), item_id text, host text, period_id text, at timestamptz)` — `UNIQUE (allowance_id, version)` for compare-and-append fencing (0071).
8. **`impact_assessment`**, **`impact_outcome`** (`CHECK (recorder_id <> acting_agent)`), **`impact_preference_event`** (append-only fold for `(accountable_human, project, class, profile_level)`).
9. **`lung.sent`**, **`lung.hold`**, **`lung.outcome`** (existing queue/lease/outcome tables in `pool/sql/lung.sql`, extended with `tenant_id` / `project_id` and `draws` JSONB).

#### B. Mutable State / Projection Tables (CAS-Versioned)
1. **`tenants`**, **`organisations`**, **`portfolios`**, **`projects`** (hierarchy; soft-archived via `status`, never hard-deleted or ID-reused).
2. **`charters`** (current version per `(scope_type, scope_id)`, updated only alongside `charter_versions` insert).
3. **`goals`**, **`initiatives`**, **`items`**, **`item_deps`**, **`cross_project_deps`** (with `version bigint` for CAS).
4. **`decisions`**, **`decision_links`** (indexed by `(scope_type, scope_id, status)` and GIN on `areas`).
5. **`asks`** (`status`, `stage`, `current_answer_id`, `version`).
6. **`scoreboard_floors`** (`(project_id, binary_or_metric PK, metric_kind, direction, floor_value, target_value, updated_at)`) and **`scoreboard_resets`** (append-only log of explicit floor resets with reason & author).
7. **`steward_cursors`**: `(project_id uuid, steward_identity_id uuid, last_seen_outcome_at timestamptz, last_seen_outcome_msg_id bigint, last_seen_ask_at timestamptz, last_reported_at timestamptz, last_reported_status text, updated_at timestamptz)` — PK `(project_id, steward_identity_id)`.
8. **`holds`**: `(hold_id uuid PK, tenant_id uuid, scope_type 'fleet'|'project'|'item'|'away', target_id text, active bool, reason text, expires_at timestamptz, created_by uuid, created_at)`.
9. **`identities`**, **`project_assignments`**, **`host_profiles`**, **`principals`**, **`authority_delegations`**.

#### Key Constraints and Indexes
- **Stable, never-reused IDs:** All primary entities use `UUIDv7` (time-ordered, globally unique, never recycled). Natural slugs (`(project_id, slug)`) carry `UNIQUE` constraints and are retired rather than reassigned.
- **Hot-path indexes:**
  - `items (project_id, status, priority, item_id)` for `Backlog.ready` / `select`.
  - `initiatives (project_id, status, priority)` and `initiatives (waiting_ask_id) WHERE waiting_ask_id IS NOT NULL`.
  - `asks (tenant_id, project_id, status, priority_rank, created_at)` for `decisions.v1` and steward orient.
  - `decisions (scope_type, scope_id, status, decision_number)` + `GIN (areas)`.
  - `allowance_ledger (allowance_id, at DESC)` and `UNIQUE (allowance_id, version)`.
  - `lung.outcome (q, at, msg_id)` for cursor scans.

### 5.2 Tenancy as Portable Row-Level Security (RLS)

Every tenant- and project-scoped table carries `tenant_id uuid NOT NULL` (and `project_id uuid` where project-scoped). RLS is enabled on all state tables (`ALTER TABLE ... ENABLE ROW LEVEL SECURITY; ALTER TABLE ... FORCE ROW LEVEL SECURITY;` for non-owner roles):

- **Session context (portable across local Postgres and managed Postgres):**
  Before executing queries in a transaction, the connection/port sets transaction-local context:
  ```sql
  SELECT set_config('app.tenant_id', $tenant_id::text, true);
  SELECT set_config('app.project_ids', $csv_or_json_project_ids, true);
  SELECT set_config('app.actor_role', $role, true);
  ```
  (On managed Postgres with JWT claims, a helper `app.current_tenant_id()` reads `coalesce(nullif(current_setting('app.tenant_id', true), ''), auth.jwt()->>'tenant_id')::uuid`, keeping **one** policy definition.)
- **Project-keyed policies:**
  - Tenant isolation: `tenant_id = app.current_tenant_id()`.
  - Project scope (for project-scoped workers/stewards): `project_id = ANY(app.allowed_project_ids())`.
  - Cross-project dependency reads: exposed via a narrow `SECURITY DEFINER` function `lung.upstream_status(p_project_id uuid, p_kind text, p_ref text)` that returns only `(satisfied boolean, satisfied_at timestamptz)` without leaking upstream briefs, secrets, or items.
- **No superuser required:** Application roles (`lung_host`, `lung_door`, `lung_steward`, `lung_gateway`, `lung_view`) are plain non-superuser roles. Queue operations (`lung.send`, `lung.claim`, `lung.finish`) remain `SECURITY DEFINER` with `SET search_path = lung, pgmq, pg_temp` and enforce `tenant_id` / `project_id` checks on every call.

### 5.3 `pgroll` Migrations and Transaction-Local `search_path` (Decision `0082`)

Schema migrations for operational state tables use **`pgroll`** as the migration engine and ledger (`pgroll.migrations`), replacing the custom `LungSpec.Migrations` / `schema_migrations` checksum runner:

- **Migration definitions in git:** Numbered `pgroll` migration files (`pool/migrations/NNNN_<name>.json`) live alongside the code and run on one designated migration runner over a direct TLS/session connection (`pgroll start` → rolling deploy → `pgroll complete`, or `pgroll rollback`). Worker hosts never run `pgroll`.
- **Compiled-in `StatePort.schemaVersion`:** Every binary carries its compiled-in `schemaVersion : String` contract (`LungSpec.StateVersion`, data rather than a feature flag).
- **Transaction-local `search_path`:** Inside each transaction (alongside `app.tenant_id` in §5.2, compatible with transaction poolers), `StatePort` executes:
  ```sql
  SELECT set_config('search_path', '<versioned_schema>, public', true);
  ```
  and issues **unqualified** table names for state tables so old and new binaries resolve their respective `pgroll` versioned view schemas concurrently. Invalid or empty schema names fail closed (`LungSpec.StateVersion.searchPathSql`).
- **Queue layer isolation:** `pgmq.*` and `lung.*` queue functions (`pool/sql/lung.sql`) pin `SET search_path = lung, pgmq, pg_temp` and use schema-qualified references, remaining unmanaged by `pgroll` and unaffected by client `search_path` changes.

### 5.4 The Typed State Port (`StatePort`)

Every binary (`lung-serve`, `lung-work`, `lung-queue`, `lung-gateway`, stewards) talks to Postgres solely through `StatePort`:

- **Reads (typed, deterministic):**
  - `loadStewardInputs(project_id, steward_id) → Except PortErr StewardPlan.Inputs`
  - `loadWorkRegister(tenant_id, project_id?) → Except PortErr WorkRegister`
  - `loadDecisionsFor(tenant_id, project_id, portfolio_id, org_id, area?) → Except PortErr (List Decision)`
  - `loadOpenAsks(tenant_id, project_id?) → Except PortErr (List Ask)`
  - `loadCharter(scope_type, scope_id) → Except PortErr Charter`
  - `loadAllowanceLedger(allowance_id) → Except PortErr (Nat × List LedgerEntry)` (returns `(version, entries)`).
- **Writes (transactional, CAS-fenced, idempotent):**
  - `commitStewardPlan(project_id, steward_id, expected_cursor, actions) → Except PortErr CommitResult` — atomically updates `initiatives`/`items`, opens `asks`, advances `steward_cursors`, and calls `pgmq.send` for every `submit` and reminder delay.
  - `answerAsk(ask_id, answer, wake_item) → Except PortErr AnswerResult` — atomically inserts `ask_answers`, updates `asks.status`, and enqueues the wake item to the waiting steward/thread via `pgmq.send`.
  - `appendAllowance(allowance_id, expected_version, entry) → Except PortErr (AppendResult)` (`ok newVersion | stale`).
  - `appendDecision(decision, links) → Except PortErr DecisionId`.
- **Inbox subscriptions / notifications:**
  - `listenWakeHints(channel := "lung_ready")` opens a session connection for `LISTEN lung_ready` and feeds `WakeHint.onHint`. It is a hint only; the periodic poll remains the safety net, and a dropped listener reconnects or falls back to polling without losing any item.
- **Conformance Suite (`StatePortCheck`):**
  Every `StatePort` adapter (in-memory Lean model, local Postgres, managed Postgres) must pass:
  1. **Atomicity:** a simulated failure after `asks` update rolls back both `ask_answers` and `pgmq.send` (no orphan answer without wake, no wake without answer).
  2. **CAS / race safety:** two concurrent `appendAllowance` calls at `expected_version = V` yield one `ok (V+1)` and one `stale` (`append_stale_none`).
  3. **Idempotence:** repeating `commitStewardPlan` or `lung.send` with the same `idempotency_key` creates at most one queue item and one state transition.
  4. **RLS isolation:** a connection scoped to `tenant A / project 1` cannot `SELECT`, `INSERT`, or `UPDATE` rows belonging to `tenant B` or `project 2`.
  5. **Fail-closed:** when Postgres is unreachable or `StatePort.schemaVersion` is invalid/missing on the database, every read/write returns `Err .unreachable` / `Err .schemaMismatch` and never falls back to a local file.

---

## 6. What Goes to ClickHouse and What Does Not

**The rule:** State that the system reads in order to decide or act lives in **Postgres**. Append-only, high-volume operational output queried for analysis, debugging, or reporting lives in **ClickHouse**. Fuzzy experiential memory lives in **Postgres (`memory` schema)**.

| Record Kind | Store | Why |
|---|---|---|
| **Hierarchy, charters, budgets, provider profiles** | **Postgres (state)** | Read at every claim, dispatch, and steward wake to decide what runs and what pays. |
| **Goals, initiatives, items, dependencies, cross-project deps** | **Postgres (state)** | Transactional DAG and thread state read by `StewardPlan` to select and submit work. |
| **Queue (`pgmq`), holds, leases, `lung.sent`, `lung.outcome`** | **Postgres (state)** | Requires row locks (`FOR UPDATE SKIP LOCKED`), fencing tokens, and transactional archive. |
| **Decisions & decision links** | **Postgres (state)** | Authoritative audit trail queried by project/area to bind agent and steward behaviour. |
| **Asks, decision cards, answers, authority delegations** | **Postgres (state)** | Transactional human-in-the-loop gating; silence must never approve; answers atomically wake threads. |
| **Allowance ledger (`reserve`, `settle`, `release`, `drift`)** | **Postgres (state)** | Compare-and-append fencing across concurrent hosts prevents over-committing shared quotas. |
| **Scoreboard floors, targets, resets, steward cursors** | **Postgres (state)** | Ratchet floors and atomic cursors prevent double-reporting or stale-floor regressions. |
| **Identities, host profiles, impact learned lines (`cut`, `cap`)** | **Postgres (state)** | Exact policy and routing state; must be consistent across ephemeral hosts. |
| **Experiential lessons, consolidated notes, embeddings** | **Postgres (`memory` schema)** | Fuzzy semantic recall (`pgvector`), append-only with idempotent keys; separate from exact state. |
| **Telemetry events (`tick`, `run`, `modelCall`, provider traces)** | **ClickHouse (output)** | High-volume, append-only time-series events queried for cost, latency, and health analytics. |
| **Agent journals (rounds, tool calls, reasoning) & stdout/stderr** | **ClickHouse (output)** *(or R2/object store indexed in ClickHouse)* | High-volume execution evidence for `flight.v1` and `chat.v1` reconstruction; never read to decide dispatch. |
| **Scoreboard history series & aggregated health rollups** | **ClickHouse (output)** | Historical trend lines (`costs.v1`, `health.v1` time windows); current enforced floor stays in Postgres. |

### Join Keys Across Stores

Every analytical record written to ClickHouse carries stable correlation keys linking back to Postgres state:

- **`tenant_id`** and **`project_id`**: primary sort/partition prefix (`(tenant_id, ts)`).
- **`run_id`**: unique execution ID linking ClickHouse `run`/`modelCall`/`log` events to a specific delivery.
- **`item_id`** + **`msg_id`** + **`gen`**: links ClickHouse execution telemetry to `items`, `queue_entries`, and `outcomes` in Postgres.
- **`initiative_id`**: optional correlation tag for rolling up cost and wall time per initiative/thread.
- **`commit_sha`** + **`image_digest`**: links landed code and worker container versions to post-landing regressions (`impact_outcome`).
