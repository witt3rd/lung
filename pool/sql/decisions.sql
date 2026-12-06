-- pool/sql/decisions.sql: decisions audit trail and directed links (decision 0080, docs/studies/state-db/schema.md §2.1 & §2.2).
-- Additive, idempotent DDL (schema `lung`, no superuser, no local file): identical on local Postgres and managed Postgres.
-- Creates: `lung.decision_number_seq`, `lung.decisions`, `lung.decision_links`.
--
-- LungSpec.Decisions invariants (spec/LungSpec/Decisions.lean) enforced here as DB constraints:
--   * `ScopeType` closed enum: CHECK (scope_type IN ('tenant','organisation','portfolio','project'))
--   * `DecisionStatus` closed enum: CHECK (status IN ('proposed','accepted','superseded','rejected'))
--   * `DecisionLinkKind` closed enum: CHECK (link_kind IN ('supersedes','amends','builds_on'))
--   * `accepted_requires_decided`: CHECK (status <> 'accepted' OR (decided_at IS NOT NULL AND decided_by IS NOT NULL))
--   * `DecisionSections` structured JSONB object: CHECK (jsonb_typeof(sections) = 'object')
--   * Global monotonic `decision_number_seq` (`decision_number integer not null unique default nextval('lung.decision_number_seq')`),
--     preserving imported decision numbers 1..N while giving concurrent creators collision-free numbers
--   * `self_link_refused`: CHECK (from_decision_id <> to_decision_id) on `lung.decision_links`
--   * Referential integrity on `lung.decision_links`: FKs `from_decision_id` and `to_decision_id` -> `lung.decisions(decision_id)`

create schema if not exists lung;

create or replace function lung.resolve_project_id(p_project text, p_fallback uuid) returns uuid
language plpgsql stable set search_path = lung, pg_temp as $$
declare v_id uuid;
begin
  if to_regclass('lung.projects') is not null then
    execute 'select project_id from lung.projects where slug = $1 or project_id::text = $1 limit 1'
      into v_id using btrim(coalesce(p_project, ''));
    if v_id is not null then return v_id; end if;
  end if;
  return p_fallback;
end $$;

create sequence if not exists lung.decision_number_seq as integer minvalue 1 start with 1;

-- 1. decisions: typed audit-trail records per scope
create table if not exists lung.decisions (
  decision_id     uuid primary key,
  decision_number integer not null unique default nextval('lung.decision_number_seq'),
  scope_type      text not null check (scope_type in ('tenant', 'organisation', 'portfolio', 'project')),
  scope_id        uuid not null,
  areas           text[] not null default '{}',
  title           text not null check (title <> ''),
  status          text not null default 'proposed' check (status in ('proposed', 'accepted', 'superseded', 'rejected')),
  decided_at      timestamptz,
  decided_by      uuid,
  sections        jsonb not null default '{}'::jsonb check (jsonb_typeof(sections) = 'object'),
  design_doc_refs text[] not null default '{}',
  created_at      timestamptz not null default now(),
  updated_at      timestamptz not null default now(),
  check (decision_number >= 1),
  check (status <> 'accepted' or (decided_at is not null and decided_by is not null))
);

create index if not exists idx_decisions_scope_status_num
  on lung.decisions (scope_type, scope_id, status, decision_number);
create index if not exists idx_decisions_areas_gin
  on lung.decisions using gin (areas);

-- 2. decision_links: directed relationships between decisions
create table if not exists lung.decision_links (
  from_decision_id uuid not null references lung.decisions (decision_id),
  to_decision_id   uuid not null references lung.decisions (decision_id),
  link_kind        text not null check (link_kind in ('supersedes', 'amends', 'builds_on')),
  created_at       timestamptz not null default now(),
  primary key (from_decision_id, to_decision_id, link_kind),
  check (from_decision_id <> to_decision_id)
);

