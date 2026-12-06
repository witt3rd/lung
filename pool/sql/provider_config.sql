-- pool/sql/provider_config.sql: per-project provider and extensible model-route config (decisions 0072, 0080).
-- Additive, idempotent DDL (schema `lung`, no superuser, no local file): identical on local Postgres and managed Postgres.
-- Creates: `lung.project_providers`, `lung.project_model_routes`, `lung.project_provider_history`
-- plus append-only trigger on `lung.project_provider_history`.
--
-- ProviderProfile invariants (spec/LungSpec/ProviderProfile.lean) enforced here as DB constraints:
--   * Safe `Ref` identifier (`[A-Za-z0-9._-]+`, non-empty): CHECK (provider_ref ~ '^[A-Za-z0-9._-]+$') and same for `model_class`, `credential_ref`
--   * Secrets stay out of Postgres: `credential_source` in ('scope','login','broker') + `credential_ref` (reference only, never raw key/token)
--   * Unique `(project_id, provider_ref)` per project and unique `(project_id, priority)` order
--   * Non-empty ordered routes per `(project_id, model_class)`: `hop_order >= 0`, unique `(project_id, model_class, hop_order)`,
--     and FK `(project_id, provider_ref) -> lung.project_providers(project_id, provider_ref)` (`unknownProviderRef`)
--   * Non-empty `model_id` and positive `version >= 1` for traceable UI edits
--   * Append-only audit history (`lung.project_provider_history`): trigger `lung.prevent_mutation()` refuses UPDATE/DELETE

create schema if not exists lung;

-- 0. Helper: resolve a project slug (or UUID) to its canonical `lung.projects.project_id`
-- when `lung.projects` exists, falling back to the provided UUID only when `lung.projects`
-- has not been bootstrapped yet (e.g. minimal provider-only scratch tests).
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

create or replace function lung.resolve_project_slug(p_project_id uuid) returns text
language plpgsql stable set search_path = lung, pg_temp as $$
declare v_slug text;
begin
  if to_regclass('lung.projects') is not null then
    execute 'select slug from lung.projects where project_id = $1 limit 1'
      into v_slug using p_project_id;
    if v_slug is not null then return v_slug; end if;
  end if;
  select h.payload->>'project' into v_slug
  from lung.project_provider_history h
  where h.project_id = p_project_id
  order by h.recorded_at desc, h.version desc
  limit 1;
  return v_slug;
end $$;

-- 1. project_providers: ordered provider backends per project (credential by reference only)
create table if not exists lung.project_providers (
  project_id        uuid not null,
  provider_ref      text not null check (provider_ref ~ '^[A-Za-z0-9._-]+$'),
  provider_kind     text not null check (provider_kind <> ''),
  priority          integer not null check (priority >= 0),
  credential_source text not null check (credential_source in ('scope', 'login', 'broker')),
  credential_ref    text not null check (credential_ref ~ '^[A-Za-z0-9._-]+$'),
  allowance_id      text not null check (allowance_id <> ''),
  adapter           jsonb not null default '{}'::jsonb check (jsonb_typeof(adapter) = 'object'),
  version           bigint not null default 1 check (version >= 1),
  created_at        timestamptz not null default now(),
  updated_at        timestamptz not null default now(),
  primary key (project_id, provider_ref),
  unique (project_id, priority),
  unique (credential_ref),
  unique (allowance_id)
);
create index if not exists idx_project_providers_order on lung.project_providers (project_id, priority);

-- 2. project_model_routes: extensible per-(project, model_class) ordered failover hops
create table if not exists lung.project_model_routes (
  project_id   uuid not null,
  model_class  text not null check (model_class ~ '^[A-Za-z0-9._-]+$'),
  hop_order    integer not null check (hop_order >= 0),
  provider_ref text not null check (provider_ref ~ '^[A-Za-z0-9._-]+$'),
  model_id     text not null check (model_id <> ''),
  reasoning    jsonb check (reasoning is null or jsonb_typeof(reasoning) = 'object'),
  cache_word   text check (cache_word is null or cache_word <> ''),
  is_default   boolean not null default false,
  version      bigint not null default 1 check (version >= 1),
  created_at   timestamptz not null default now(),
  updated_at   timestamptz not null default now(),
  primary key (project_id, model_class, hop_order),
  foreign key (project_id, provider_ref) references lung.project_providers (project_id, provider_ref)
);
create index if not exists idx_project_model_routes_lookup on lung.project_model_routes (project_id, model_class, hop_order);

-- 3. project_provider_history: append-only audit log of UI/operator config edits
create table if not exists lung.project_provider_history (
  event_id    uuid primary key,
  project_id  uuid not null,
  actor       text not null check (actor <> ''),
  action      text not null check (action in ('upsert_provider', 'delete_provider', 'upsert_route', 'delete_route')),
  payload     jsonb not null check (jsonb_typeof(payload) = 'object'),
  version     bigint not null check (version >= 1),
  recorded_at timestamptz not null default now()
);
create index if not exists idx_project_provider_history_proj on lung.project_provider_history (project_id, recorded_at);

create or replace function lung.prevent_mutation() returns trigger
language plpgsql as $$
begin
  raise exception 'lung: %.% is append-only (UPDATE and DELETE are forbidden)', tg_table_schema, tg_table_name
    using errcode = '42501';
end $$;

drop trigger if exists project_provider_history_append_only on lung.project_provider_history;
create trigger project_provider_history_append_only
  before update or delete on lung.project_provider_history
  for each row execute function lung.prevent_mutation();

