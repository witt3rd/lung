-- pool/sql/steward_shadow.sql: shadow steward proposals and owner reports (self-governance slice 0, part 5).
-- Additive, idempotent DDL (schema `lung`, no superuser, no local file): identical on local Postgres and managed Postgres.
-- Creates: `lung.steward_shadow_proposals`, `lung.steward_reports`,
-- append-only triggers (`lung.prevent_mutation()`) on both, and records migrations 9..10 in `lung.plan_migrations`.
--
-- StewardWakes / StewardPlan invariants enforced here as DB constraints:
--   * `WakeMessage` closed `wake_kind`: CHECK (wake_kind IN ('outcome_wake','timer_wake','ask_answered','wake_hint'))
--   * `StewardPlan.Action` closed `action_kind`: CHECK (action_kind IN ('submit','propose_goal_change','ask_owner','plan','alert','quiet'))
--   * Typed JSONB payloads (`proposed_action`, `plan_facts`, `queue_facts`, `report_body`): `jsonb_typeof(...) = 'object'`
--   * `actual_outcome` and `actual_at` must either both be null or both be present
--   * Append-only (`steward_shadow_proposals`, `steward_reports`): trigger `lung.prevent_mutation()` refuses UPDATE and DELETE

create schema if not exists lung;

create table if not exists lung.plan_migrations (
  version    int primary key,
  name       text not null,
  additive   boolean not null default true,
  applied_at timestamptz not null default now()
);

create or replace function lung.prevent_mutation() returns trigger
language plpgsql as $$
begin
  raise exception 'lung: %.% is append-only (UPDATE and DELETE are forbidden)', tg_table_schema, tg_table_name
    using errcode = '42501';
end $$;

-- 1. steward_shadow_proposals: what the steward would do in shadow mode, the facts it read, and later what happened
create table if not exists lung.steward_shadow_proposals (
  proposal_id         uuid primary key,
  project_id          uuid not null,
  steward_identity_id uuid not null,
  wake_id             text not null check (wake_id <> ''),
  wake_kind           text not null check (wake_kind in ('outcome_wake', 'timer_wake', 'ask_answered', 'wake_hint')),
  action_kind         text not null check (action_kind in ('submit', 'propose_goal_change', 'ask_owner', 'plan', 'alert', 'quiet')),
  proposed_action     jsonb not null check (jsonb_typeof(proposed_action) = 'object'),
  plan_facts          jsonb not null check (jsonb_typeof(plan_facts) = 'object'),
  queue_facts         jsonb not null check (jsonb_typeof(queue_facts) = 'object'),
  proposed_at         timestamptz not null default now(),
  actual_outcome      jsonb check (actual_outcome is null or jsonb_typeof(actual_outcome) = 'object'),
  actual_at           timestamptz,
  created_at          timestamptz not null default now(),
  check ((actual_outcome is null) = (actual_at is null))
);
create index if not exists idx_steward_shadow_proposals_proj_time
  on lung.steward_shadow_proposals (project_id, steward_identity_id, proposed_at desc);

drop trigger if exists steward_shadow_proposals_append_only on lung.steward_shadow_proposals;
create trigger steward_shadow_proposals_append_only
  before update or delete on lung.steward_shadow_proposals
  for each row execute function lung.prevent_mutation();

-- 2. steward_reports: append-only log of what was reported to the owner and when
create table if not exists lung.steward_reports (
  report_id             uuid primary key,
  project_id            uuid not null,
  steward_identity_id   uuid not null,
  recipient             text not null check (recipient <> ''),
  report_body           jsonb not null check (jsonb_typeof(report_body) = 'object'),
  summary_text          text not null check (summary_text <> ''),
  cursor_outcome_at_us  bigint not null default 0 check (cursor_outcome_at_us >= 0),
  cursor_outcome_msg_id bigint not null default 0 check (cursor_outcome_msg_id >= 0),
  reported_at           timestamptz not null default now(),
  created_at            timestamptz not null default now()
);
create index if not exists idx_steward_reports_proj_time
  on lung.steward_reports (project_id, steward_identity_id, reported_at desc);

drop trigger if exists steward_reports_append_only on lung.steward_reports;
create trigger steward_reports_append_only
  before update or delete on lung.steward_reports
  for each row execute function lung.prevent_mutation();

-- Record migration steps idempotently (following pool/sql/plan.sql 1..5 and provider_config.sql 6..8).
insert into lung.plan_migrations (version, name, additive) values
  (9, 'steward_shadow_proposals', true),
  (10, 'steward_reports', true)
on conflict (version) do nothing;
