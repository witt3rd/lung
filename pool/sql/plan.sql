-- pool/sql/plan.sql: the plan layer's tables (decision 0080, docs/studies/state-db/schema.md §1 & §3).
-- Additive, idempotent DDL (schema `lung`, no superuser, no local file): identical on local Postgres and managed Postgres.
-- Creates: `lung.goals`, `lung.initiatives`, `lung.items`, `lung.item_deps`, `lung.asks`, `lung.ask_answers`, `lung.steward_cursors`
-- plus `lung.plan_migrations` (applied-step ledger) and append-only trigger on `lung.ask_answers`.
--
-- PlanState invariants (spec/LungSpec/PlanState.lean) enforced here as DB constraints:
--   * Initiative closed status (`InitiativeStatus`): CHECK (status IN ('proposed','active','waiting_decision','blocked','paused','completed','abandoned'))
--   * Initiative closed next_step (`NextStep`): CHECK (next_step IN ('plan_items','dispatch_ready','wait_for_ask','wait_for_upstream','verify_outcome','close','none'))
--   * Initiative closed waiting_on_kind (`WaitingOnKind`): CHECK (waiting_on_kind IN ('none','ask','upstream_project','item_block','capacity','hold'))
--   * Initiative waiting_ask_id references `lung.asks(ask_id)` in same project: composite FK `(project_id, waiting_ask_id) -> lung.asks(project_id, ask_id)` (`waitForAsk` projectMismatch check)
--   * Initiative `goal_id` belongs to same project: composite FK `(project_id, goal_id) -> lung.goals(project_id, goal_id)` (`activateInitiative` goalNotFound check)
--   * Item closed status (`ItemStatus`): CHECK (status IN ('draft','ready','queued','claimed','landed','blocked','cancelled'))
--   * Item optional `initiative_id` belongs to same project: composite FK `(project_id, initiative_id) -> lung.initiatives(project_id, initiative_id)`
--   * ItemDep no self-dependency (`selfDependency`): CHECK (item_id <> depends_on_item_id)
--   * ItemDep no duplicate edge (`duplicateDep`): PRIMARY KEY (item_id, depends_on_item_id)
--   * ItemDep same-project (`projectMismatch`): composite FKs `(project_id, item_id)` and `(project_id, depends_on_item_id)` -> `lung.items(project_id, item_id)`
--   * Ask closed status (`AskStatus`): CHECK (status IN ('open','answered','changed','withdrawn'))
--   * Ask closed stage (`AskStage`): CHECK (stage IN ('proposed','authorized','executed','verified'))
--   * Ask silence_default (`SilenceDefault`): CHECK (silence_default IN ('wait','decline_and_park')) — never 'accept' (`silence_never_approves`)
--   * AskAnswer append-only (`ask_answered_no_silent_change`): trigger `lung.prevent_mutation()` refuses UPDATE/DELETE on `lung.ask_answers`
--   * AskAnswer supersedes chain (`invalidAnswerChain`): FK `(ask_id, supersedes_answer_id) -> lung.ask_answers(ask_id, answer_id)` + `CHECK (supersedes_answer_id <> answer_id)`
--   * Natural keys `(project_id, slug)` UNIQUE on `goals`, `initiatives`, `items` (never recycled)
--
-- PlanState invariants NOT enforceable as plain table constraints (enforced by `LungSpec.PlanState.step`):
--   * `acyclic_preserved` / `fold_acyclic`: `LungSpec.PlanState.canReach` + `step` (`.addDep`) prevents directed cycles in `item_deps`.
--   * `initiative_close_requires_closed_items_and_ask`: `LungSpec.PlanState.step` (`.completeInitiative`) checks all child items are terminal, `waitingAskId` is non-open, and `evidence` is non-empty.
--   * `ask_answered_no_silent_change` (status/current_answer transition rule): `LungSpec.PlanState.step` (`.answerAsk`, `.changeAnswer`) enforces `open -> answered -> changed` and `supersedesAnswerId = prev.answerId`.
--   * `silence_never_approves`: `LungSpec.PlanState.step` (`.silenceTick`) refuses all timeout approvals.
--   * `illegal_transition_changes_nothing`: `LungSpec.PlanState.step` / `apply` enforces valid state transition graph and optimistic CAS `version` increments.

create schema if not exists lung;

create table if not exists lung.plan_migrations (
  version    int primary key,
  name       text not null,
  additive   boolean not null default true,
  applied_at timestamptz not null default now()
);

-- 1. goals
create table if not exists lung.goals (
  goal_id    uuid primary key,
  project_id uuid not null,
  slug       text not null check (slug <> ''),
  title      text not null check (title <> ''),
  metric     text not null default '',
  target     bigint check (target is null or target >= 0),
  priority   integer not null check (priority >= 0),
  horizon    text not null default '',
  created_at timestamptz not null default now(),
  updated_at timestamptz not null default now(),
  unique (project_id, slug),
  unique (project_id, goal_id)
);

-- 2. asks (created before initiatives so initiatives.waiting_ask_id can FK to asks; current_answer_id FK added after ask_answers)
create table if not exists lung.asks (
  ask_id            uuid primary key,
  tenant_id         uuid not null,
  project_id        uuid not null,
  question          text not null check (question <> ''),
  reason_code       text not null check (reason_code <> ''),
  why_yours         text not null default '',
  worst_consequence jsonb not null default '{}'::jsonb,
  options           jsonb not null default '[]'::jsonb,
  silence_default   text not null default 'wait' check (silence_default in ('wait', 'decline_and_park')),
  controls          jsonb not null default '{}'::jsonb,
  evidence_refs     jsonb not null default '{}'::jsonb,
  status            text not null default 'open' check (status in ('open', 'answered', 'changed', 'withdrawn')),
  stage             text not null default 'proposed' check (stage in ('proposed', 'authorized', 'executed', 'verified')),
  floored           boolean not null default false,
  priority_rank     integer not null default 0,
  thread_key        text not null default '',
  current_answer_id uuid,
  version           bigint not null default 1 check (version >= 1),
  presented_at      timestamptz,
  created_at        timestamptz not null default now(),
  updated_at        timestamptz not null default now(),
  unique (project_id, ask_id)
);
create index if not exists idx_asks_orient on lung.asks (tenant_id, project_id, status, priority_rank, created_at);

-- 3. ask_answers (append-only history of human/delegate responses; schema.md §3.3 & §5.1)
create table if not exists lung.ask_answers (
  answer_id                uuid primary key,
  ask_id                   uuid not null references lung.asks (ask_id),
  responder_principal_id   uuid,
  responder_kind           text not null default 'human' check (responder_kind in ('human', 'delegate')),
  accountable_principal_id uuid,
  choice                   text not null check (choice <> ''),
  note                     text not null default '',
  supersedes_answer_id     uuid check (supersedes_answer_id is null or supersedes_answer_id <> answer_id),
  rubber_stamped           boolean not null default false,
  presented_at             timestamptz,
  answered_at              timestamptz not null default now(),
  created_at               timestamptz not null default now(),
  unique (ask_id, answer_id),
  foreign key (ask_id, supersedes_answer_id) references lung.ask_answers (ask_id, answer_id)
);

do $$
begin
  if not exists (
    select 1 from pg_constraint
    where conname = 'asks_current_answer_fk'
      and conrelid = 'lung.asks'::regclass
  ) then
    alter table lung.asks
      add constraint asks_current_answer_fk
      foreign key (ask_id, current_answer_id) references lung.ask_answers (ask_id, answer_id);
  end if;
end $$;

create or replace function lung.prevent_mutation() returns trigger
language plpgsql as $$
begin
  raise exception 'lung: %.% is append-only (UPDATE and DELETE are forbidden)', tg_table_schema, tg_table_name
    using errcode = '42501';
end $$;

drop trigger if exists ask_answers_append_only on lung.ask_answers;
create trigger ask_answers_append_only
  before update or delete on lung.ask_answers
  for each row execute function lung.prevent_mutation();

-- 4. initiatives
create table if not exists lung.initiatives (
  initiative_id     uuid primary key,
  project_id        uuid not null,
  goal_id           uuid not null,
  slug              text not null check (slug <> ''),
  title             text not null check (title <> ''),
  summary           text not null default '',
  status            text not null default 'proposed' check (status in ('proposed', 'active', 'waiting_decision', 'blocked', 'paused', 'completed', 'abandoned')),
  next_step         text not null default 'plan_items' check (next_step in ('plan_items', 'dispatch_ready', 'wait_for_ask', 'wait_for_upstream', 'verify_outcome', 'close', 'none')),
  next_step_note    text not null default '',
  waiting_on_kind   text not null default 'none' check (waiting_on_kind in ('none', 'ask', 'upstream_project', 'item_block', 'capacity', 'hold')),
  waiting_on_ref    text not null default '',
  waiting_ask_id    uuid,
  progress_evidence jsonb not null default '[]'::jsonb check (jsonb_typeof(progress_evidence) = 'array'),
  priority          integer not null default 0 check (priority >= 0),
  version           bigint not null default 1 check (version >= 1),
  created_at        timestamptz not null default now(),
  updated_at        timestamptz not null default now(),
  unique (project_id, slug),
  unique (project_id, initiative_id),
  foreign key (project_id, goal_id) references lung.goals (project_id, goal_id),
  foreign key (project_id, waiting_ask_id) references lung.asks (project_id, ask_id),
  check (status <> 'waiting_decision' or waiting_ask_id is not null)
);
create index if not exists idx_initiatives_project_status_prio on lung.initiatives (project_id, status, priority);
create index if not exists idx_initiatives_waiting_ask on lung.initiatives (waiting_ask_id) where waiting_ask_id is not null;

-- 5. items
create table if not exists lung.items (
  item_id       uuid primary key,
  project_id    uuid not null,
  initiative_id uuid,
  slug          text not null check (slug <> ''),
  title         text not null check (title <> ''),
  status        text not null default 'draft' check (status in ('draft', 'ready', 'queued', 'claimed', 'landed', 'blocked', 'cancelled')),
  files         text[] not null default '{}',
  priority      integer not null default 0 check (priority >= 0),
  version       bigint not null default 1 check (version >= 1),
  created_at    timestamptz not null default now(),
  updated_at    timestamptz not null default now(),
  unique (project_id, slug),
  unique (project_id, item_id),
  foreign key (project_id, initiative_id) references lung.initiatives (project_id, initiative_id)
);
create index if not exists idx_items_ready_select on lung.items (project_id, status, priority, item_id);

-- 6. item_deps (within-project DAG)
create table if not exists lung.item_deps (
  project_id         uuid not null,
  item_id            uuid not null,
  depends_on_item_id uuid not null,
  created_at         timestamptz not null default now(),
  primary key (item_id, depends_on_item_id),
  check (item_id <> depends_on_item_id),
  foreign key (project_id, item_id) references lung.items (project_id, item_id),
  foreign key (project_id, depends_on_item_id) references lung.items (project_id, item_id)
);

-- 7. steward_cursors
create table if not exists lung.steward_cursors (
  project_id                 uuid not null,
  steward_identity_id        uuid not null,
  last_seen_outcome_at       timestamptz not null default to_timestamp(0),
  last_seen_outcome_msg_id   bigint not null default 0 check (last_seen_outcome_msg_id >= 0),
  last_seen_ask_at           timestamptz not null default to_timestamp(0),
  last_reported_at           timestamptz not null default to_timestamp(0),
  last_reported_status       text not null default '',
  updated_at                 timestamptz not null default now(),
  primary key (project_id, steward_identity_id)
);

-- Record migration steps idempotently.
insert into lung.plan_migrations (version, name, additive) values
  (1, 'plan_goals', true),
  (2, 'plan_asks_and_answers', true),
  (3, 'plan_initiatives', true),
  (4, 'plan_items_and_deps', true),
  (5, 'plan_steward_cursors', true)
on conflict (version) do nothing;
