-- pool/sql/projects.sql: project orientation table (LungSpec.ProjectAdmission, LungSpec.ProjectInit).
-- Additive, idempotent DDL (schema `lung`, no superuser, no local file): identical on local Postgres and managed Postgres.
-- Enforces non-empty problem_statement and JSON array causal_links at the database boundary.

create schema if not exists lung;

create table if not exists lung.projects (
  project_id        uuid primary key,
  slug              text not null unique check (btrim(slug) <> ''),
  name              text not null check (btrim(name) <> ''),
  repo_url          text not null default '' check (repo_url = '' or repo_url ~ '^[^[:space:]]+$'),
  problem_statement text not null check (btrim(problem_statement) <> ''),
  causal_links      jsonb not null default '[]'::jsonb check (jsonb_typeof(causal_links) = 'array'),
  status            text not null default 'active' check (status in ('active', 'archived')),
  created_at        timestamptz not null default now(),
  updated_at        timestamptz not null default now()
);
