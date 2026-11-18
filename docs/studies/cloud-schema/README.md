# Cloud schema: lung's side of the cloud stack (Supabase and ClickHouse), a concrete schema and connection plan

Status: a study (docs only). Nothing here is built and nothing was run: no build, no test, no connection to any service. It answers "lung's side of the cloud stack, from decisions 0053 to 0055 and the telemetry audit".
Every statement about an external service (Supabase, Postgres as Supabase runs it, pgmq as installed there, ClickHouse, Cloudflare) is an ASSUMPTION and is marked `VERIFY ON DAY ONE (Vn)`. Section 5 holds the exact query or command of every `Vn`, in the order to run them. No version number or limit of any service is asserted; the only version named is one this repository pins itself (`pool/PGIMAGE`: pgmq tag `v1.13.1`).

## 0. What was read, and what was not

Read in full: decisions 0053, 0054, 0055 (and 0056, 0057 for the tenant rule and the wake hint); `docs/studies/telemetry-audit/README.md`; `docs/studies/mesh-wiring/README.md`; `pool/sql/lung.sql`, `pool/sql/grants.sql`, `pool/PGIMAGE`, `pool/conformance.sh`, `pool/dump`, `pool/lung-q`, `pool/loop`, `pool/README.md`, `docs/pool-hosts.md`. Read by headers and type declarations: `spec/LungSpec/Charter.lean` (landed, unwired), `Identity.lean`, `Backlog.lean`, `FleetView.lean`, `Tenant.lean`, `TickEvent.lean`, `Metrics.lean`, `Deployment.lean`, `QueueConn.lean`, `PoolEvent.lean`.

**Not read: the Loamis deployment notes** (`~/src/mantis/loamis/docs/deployment.md`). On this machine `~` is `/tmp` and neither `/tmp/src/mantis` nor `/home/dt/src/mantis` exists (`/home/dt/src` holds only `witt3rd`), and that repository is not mine to change anyway. Nothing below is derived from it: every statement about "the Loamis stack" is 0055's table and nothing more. If that file contradicts a `VERIFY` below, the file wins and the check still runs.

Not read, so every claim about them is an inference: `DispatchTick` and `DispatchTickRead` (whether every tick reads the whole `lung.outcomes`: it decides the largest number in section 6); `PoolRowsRead` beyond its declarations; the vendored dispatcher; the live database; any real `loop.log`; `docs/runs/*`. No measured volume is cited: the volumes of section 6 come from the figures in the item text, the constants in `pool/loop` and `docs/pool-hosts.md`, and my own estimates, each marked.

## 1. Why the fleet gets its own Supabase project and its own ClickHouse database

Lung's FLEET (the queue `pool`, the inboxes, outcomes, charters, identity registry, backlogs, console state) is a separate service from the Loamis application. It is the BUILDER deployment of 0056; the application's database is the RUNTIME deployment, and 0056 already says a builder never holds a runtime credential. The reasons, each a concrete difference:

1. **Blast radius.** A worker host runs agents that run code. Its database login (`h_<id>`) and its telemetry credential sit in that machine's environment. If one leaks, the damage must stop at "can claim and finish queue items and insert telemetry rows", never "can read a customer's rows". A fleet migration gone wrong (a `drop_queue`, a bad `grants.sql`) must not touch application data, and an application incident (pool exhaustion, a restore) must not stall the fleet.
2. **Roles.** The queue's security IS database logins: `lung.host()` reads `session_user`, and the fence of every `renew` and `finish` is that name (`pool/sql/lung.sql`; laws L2, L6, L7, L15 of `pool/conformance.sh`). A project with its own owner, its own `SECURITY DEFINER` functions and its own grants lets us say "nothing but lung's functions is granted to any role" and prove it with the law suite. Beside an application's roles and default grants that statement is much harder to make true.
3. **Console users are not application users.** Console users sign in with Supabase Auth and carry a `tenant` claim. A separate project gives separate `auth.users`, a separate JWT secret and a separate public API key: a leaked application key says nothing about the fleet, nor the other way round.
4. **Retention and recovery.** The fleet's recovery point is a day and its contents are re-derivable (`pool/dump` header: pending items re-enqueue by id, landed work is in git). The application's retention is a product matter. Separate projects mean a restore of one never rolls back the other.
5. **Load.** The fleet is a steady background load by design: a tick per host every 20 s (`pool/loop`), a lease renewal per running item per 30 s beat, reads of the whole queue (section 6). The application has interactive latency to protect. Pooler size, connection count and egress are per project.
6. **Versions.** The queue layer is proved against a pinned pgmq by a conformance suite. The pgmq version, its upgrade time and any extension in the fleet's database are ours to choose and gate; in a shared project they would be the application's too.
7. **What `tenant` means.** In the fleet a tenant is the OWNER OF A PROJECT the fleet works on (0055 leaves "which organisation owns the shared fleet" open: this study keeps `tenant` as data, default none). A row about the Loamis repository is fleet data about a repository, never customer data, and nothing in the fleet links to the application's database. Anything the application wants from the fleet arrives as an item through the one inbox (a door role or a gateway), never as a database link.
8. **Two bills, two teardowns, two quotas.**

The same holds for ClickHouse: the fleet's database `lung_fleet` is on its own service where the plan allows it (own users, quotas and merges), or at least its own database with its own users and row policies on a shared service. The application's events carry customer data and have their own TTLs; the fleet's carry ids, numbers and typed kinds (0054 principle 7) and one prompt fragment (`what`, audit N10: an owner's decision, see 3.2). The cost of the split is two things to operate. I did not look at any plan's price and assert none.

## 2. Supabase (the fleet project)

### 2.1 What lives where

| schema | contents | written by | read by |
|---|---|---|---|
| `lung` | today's layer (`sent`, `hold`, `outcome`, the functions of `lung.sql`) over pgmq | the functions only | host roles, through the functions |
| `pgmq` | `q_pool`, `a_pool`, `q_inbox_*`, `meta` | pgmq, called by lung's `SECURITY DEFINER` functions | nobody directly |
| `fleet` | tenants, trust edges, charter history and head, identity history and head, backlog entries, console state, audit | functions only (no login holds a write grant) | functions; console users through RLS |
| `console` | the ONLY schema the API exposes: `security_invoker` views over `fleet` and the few RPC functions the console may call | the owner | `authenticated` (console users), by JWT |

This rests on assumptions about Supabase: the Postgres major version supports `security_invoker` views, `auth.jwt()` exists, the API exposes only chosen schemas. `VERIFY ON DAY ONE (V1, V10, V11)`.

### 2.2 The queue layer: applied unchanged

`pool/sql/lung.sql` and `pool/sql/grants.sql` are applied as they are (both idempotent). Three assumptions decide whether they work on the managed server:

- `lung.send` calls `pgmq.send(queue, body, headers jsonb, delay int)` and `lung.claim` calls `pgmq.read(queue, vt, 1, filter jsonb)`: a pgmq whose `send` takes headers and whose `read` takes a conditional filter. `VERIFY ON DAY ONE (V2)`: list the installed signatures; do not trust a version string.
- Every `lung.*` function is `SECURITY DEFINER`, owned by whoever ran `lung.sql`, and reaches `pgmq.*` and the queue tables as that owner. That owner must not be a superuser and must be able to use pgmq and create queues. `VERIFY ON DAY ONE (V3, V4)`: that a role we create can own the `lung` schema and own working `SECURITY DEFINER` functions over `pgmq`. If it cannot, in order: (a) pgmq as plain SQL owned by that role (`pool/sql/pgmq.sql`, which `conformance.sh --plain` already proves with a non-superuser owner; the extension must then NOT be installed); (b) run `lung.sql` as the project's most privileged role (a wider owner behind the same function surface: a degraded mode that goes in `docs/trust-ledger.md`).
- The tables of `lung` and `pgmq` must not be reachable by the API roles. `VERIFY ON DAY ONE (V11)`: default privileges (`pg_default_acl`), whether row security is on for the pgmq tables (RLS that hid rows from the owner would make `claim` read nothing), and that no "expose queues through the API" setting is on.

The database name is host data (`LUNG_POOL_DB`, `queue.db`). The queues are `pool` and, new, `inbox_charters` (2.4).

### 2.3 The roles: the least grant each needs

Each login is created by the operator; its password lives in the secret store under the NAME in section 4, never in a file or a repository.

| login | member of | may execute | may select | may NOT |
|---|---|---|---|---|
| `lungpool_owner` | owns `lung`, `fleet`, `console` and their functions | everything it owns | everything it owns | be used by any host or by the console (migrations and `pool/dump` only) |
| `h_<host id>` (one per worker VM) | `lung_host` (`grants.sql`) | `lung.send, claim, renew, finish, snapshot, outcomes, original, reap` | nothing | read any table, call `pgmq.*`, call an admin function, call `lung.host()` (law L15) |
| `door_<name>` (enqueuer, timers, a gateway) | `lung_door` | `lung.send` | nothing | claim, snapshot (law L15) |
| `stw_<tenant>` (a project steward; a producer-only role is mesh-wiring step 5 option (ii), still the owner's call) | `lung_door`, `fleet_steward` (new) | `lung.send`; `fleet.charter_json`, `fleet.registry`, `fleet.backlog_json`, `fleet.backlog_put`, each checking the project's tenant against `fleet.role_tenant` | nothing | write a charter, claim |
| `feed_<name>` (the mirror adapter, 3.4) | `lung_feed` (new) | `lung.snapshot`, `lung.outcomes`, the paged feed functions (section 7, item 9) | `fleet.charter_history`, `fleet.project`, `fleet.backlog_sent` | send, claim, finish |
| `adm_<person>` (the captain) | `lung_admin` | all of `lung`, including `cancel`, `release`, `open_queue`, `close_queue` | via `lung_view` | be shared |
| `authenticated` (Supabase's role for a signed-in console user; the API switches to it from the JWT) | none of ours | the `console.*` functions | the `console.*` views, and `fleet.*` only through RLS | any `lung.*`, any `pgmq.*`, any direct write |
| `anon` | none | none | none | everything |

New groups (`lung_feed`, `fleet_steward`) go in a new idempotent `pool/sql/fleet-grants.sql`, in the style of `grants.sql`. Note `grants.sql` grants `select on all tables` once, at run time, not as a default privilege: a table added later needs the file run again; the same holds for `fleet`.

`lung.host()` strips the `h_` of the login, so the name in `lung.hold` is the login without it. The outcome body carries a second identity, the profile id (`body.host`): today they agree by convention (audit 7.4). In the cloud the login is `h_<profile id>`, so the item "one host identity" (section 7) makes it a rule.

### 2.4 The tables (DDL sketches)

Decisions stay in Lean: whether a charter is valid is `Charter.decode` and `Charter.append`, a registry is `Identity.decode`, a backlog is `Backlog.decode`. The SQL below is a STORAGE GUARD that repeats only the cheap refusals (`stale`, `foreign`), and each repeated refusal gets a law in the suite of section 7 (item 5): a history the SQL accepts is one `append` accepts. The key names used (`project`, `repoUrl`, `version`, `steward`, `budget.amountPico`, `budget.windowSeconds`) are the ones `Charter.parse` reads (read in `spec/LungSpec/Charter.lean`).

```sql
-- pool/sql/fleet.sql (proposed). Run by lungpool_owner after lung.sql. Idempotent. Nothing here is granted to a host login.
create schema if not exists fleet;
create schema if not exists console;

-- LungSpec.Tenant: a tenant is a name; the trust policy is a list of directional edges, never transitive.
create table if not exists fleet.tenant     (tenant text primary key, created_at timestamptz not null default now());
create table if not exists fleet.trust_edge (owner text not null references fleet.tenant, reader text not null references fleet.tenant,
  kind text not null check (kind in ('read','send')), primary key (owner, reader, kind));
create table if not exists fleet.role_tenant (role_name name primary key, tenant text not null references fleet.tenant);   -- stw_<tenant> -> tenant

create or replace function fleet.no_change() returns trigger language plpgsql as
$$ begin raise exception 'fleet: % is append-only', tg_table_name; end $$;

-- PROJECTS AND CHARTERS (Charter.Charter, Entry, History, append, current)
create table if not exists fleet.charter_history (
  project text not null, version int not null check (version >= 1), tenant text not null references fleet.tenant,
  charter jsonb not null,                                   -- exactly the JSON Charter.decode accepted: the record of authority
  repo_url text not null, steward text, budget_pico numeric(38,0), budget_window_s int,    -- copies for the console and the mirror
  at timestamptz not null default now(), by text not null,  -- Entry.at, Entry.by (the JWT subject, or the applier's login)
  primary key (project, version));
create or replace trigger charter_history_no_change before update or delete on fleet.charter_history for each row execute function fleet.no_change();
create or replace trigger charter_history_no_trunc  before truncate on fleet.charter_history for each statement execute function fleet.no_change();
create table if not exists fleet.project (                  -- the head; written only by fleet.charter_append
  project text primary key, tenant text not null references fleet.tenant, version int not null,
  foreign key (project, version) references fleet.charter_history);

create or replace function fleet.charter_append(p_charter jsonb, p_tenant text, p_by text) returns int
language plpgsql security definer set search_path = fleet, pg_temp as $$
declare p text := p_charter->>'project'; v int := (p_charter->>'version')::int; cur int; own text;
begin
  select version, tenant into cur, own from fleet.project where project = p for update;     -- serialises one project's appends
  if own is not null and own <> p_tenant then raise exception 'fleet: foreign project' using errcode = '42501'; end if;                  -- Refusal.foreign
  if v <> coalesce(cur, 0) + 1 then raise exception 'fleet: stale: want %, got %', coalesce(cur, 0) + 1, v using errcode = '40001'; end if;   -- Refusal.stale
  insert into fleet.charter_history (project, version, tenant, charter, repo_url, steward, budget_pico, budget_window_s, by)
    values (p, v, p_tenant, p_charter, p_charter->>'repoUrl', p_charter->>'steward',
            (p_charter#>>'{budget,amountPico}')::numeric, (p_charter#>>'{budget,windowSeconds}')::int, p_by);
  insert into fleet.project (project, tenant, version) values (p, p_tenant, v) on conflict (project) do update set version = excluded.version;
  return v;
end $$;
-- fleet.charter_json(project) returns the head's `charter` document: what a steward reads at every wake and what the dispatcher's spend breaker reads (Charter.mayFeed).
-- (Two simultaneous first appends of one NEW project both see no row; the primary key of charter_history refuses the second: a refusal, never a fork.)

-- IDENTITIES (Identity.Identity, Registry): versioned the same way; the registry document is what Identity.decode already reads.
create table if not exists fleet.identity_history (identity text not null, version int not null check (version >= 1), tenant text not null references fleet.tenant,
  profile text not null, banks jsonb not null default '[]', orientation text, retired boolean not null default false,
  at timestamptz not null default now(), by text not null, primary key (identity, version));
create or replace trigger identity_history_no_change before update or delete on fleet.identity_history for each row execute function fleet.no_change();
create table if not exists fleet.identity (identity text primary key, tenant text not null references fleet.tenant, version int not null,
  foreign key (identity, version) references fleet.identity_history);
-- fleet.registry(p_tenant) returns {"identities":[{"id","profile","banks","orientation"}, ...]} of the live (not retired) heads of one tenant: the shape of the
-- `identities` member of mesh.json, so Identity.decode reads it unchanged (absent or empty = the empty registry; a duplicate id is refused there, not here).
-- Which tenant's registry a host reads for an item is the item's project's tenant: a wiring choice (mesh-wiring step 2), not a SQL one.

-- ADDRESSES are not a table: `to`, `reply_to`, `about`, `thread`, `profile` are keys of the item's body (LungSpec.Addressing); the queue stores them as it does today.
-- Only a gateway needs data, and it is personal data, readable by the gateway's login alone and never by the console:
create table if not exists fleet.channel (identity text not null references fleet.identity, channel text not null, external_id text not null, primary key (identity, channel));

-- BACKLOG (Backlog.Entry: id, title, files, deps, priority, cls, doneWhen, brief). Backlog.Facts (landed, queued, blocked) are NOT stored: they are computed from the queue.
create table if not exists fleet.backlog_entry (project text not null references fleet.project, id text not null, title text not null default '',
  files jsonb not null default '[]', deps jsonb not null default '[]', priority int not null, class text not null default '',
  done_when text not null default '', brief text not null default '',
  created_at timestamptz not null default now(), updated_at timestamptz not null default now(), primary key (project, id));
create table if not exists fleet.backlog_sent (project text not null, entry_id text not null, queue text not null, item_id text not null,
  sent_at timestamptz not null default now(), primary key (project, entry_id), unique (queue, item_id));   -- which queue item an entry became
-- fleet.backlog_json(project) returns the array Backlog.decode reads (id, priority, title, class, done_when, brief, files, deps). Selection stays Backlog.select, in Lean.

-- CONSOLE READ STATE and AUDIT (0055 consequence 5: every console action is audited)
create table if not exists fleet.console_state (user_id uuid not null, tenant text not null, kind text not null, subject text not null,
  seen_at timestamptz, acked_at timestamptz, primary key (user_id, kind, subject));       -- an alert seen or acknowledged; a digest cursor
create table if not exists fleet.audit (id bigint generated always as identity primary key, at timestamptz not null default now(),
  tenant text not null, actor text not null, action text not null, subject text not null, request jsonb not null);
create or replace trigger audit_no_change before update or delete on fleet.audit for each row execute function fleet.no_change();
```

`create or replace trigger` needs a recent Postgres: `VERIFY ON DAY ONE (V1)`; if it is not there, use `drop trigger if exists` first.

**Why the console never writes a charter or an item directly.** 0055 says every console action is an item or a charter edit sent through the one inbox, authorised by the JWT and audited. In SQL: the console calls `console.request_charter_edit(charter)`; the function checks the claims, writes `fleet.audit` and calls `lung.send('inbox_charters', ...)`; a program on a worker host (the charter applier, section 7 item 7) claims it, runs `Charter.decode` and `Charter.append` in Lean, calls `fleet.charter_append`, and finishes the item with a typed outcome (`accepted`, or the refusal) which the console reads. The edge never decides whether a charter is valid. The queue `inbox_charters` is opened once by an admin (`lung.open_queue` accepts `inbox_[a-z0-9_]{1,40}`).

### 2.5 JWT, claims and RLS for console users

Claims: the tenant and the console role travel in `app_metadata` (not user-editable; `user_metadata` is editable by the user, so it is never read): `auth.jwt() -> 'app_metadata' ->> 'tenant'` and `->> 'fleet_role'` (`viewer`, `operator`, `admin`). `VERIFY ON DAY ONE (V10)`: `auth.jwt()` exists; the claims appear in a token the project issues; and how they are set (an admin API call, or an access-token hook).

```sql
create or replace function fleet.jwt_tenant() returns text language sql stable as $$ select nullif(auth.jwt() -> 'app_metadata' ->> 'tenant', '') $$;
create or replace function fleet.jwt_role()   returns text language sql stable as $$ select nullif(auth.jwt() -> 'app_metadata' ->> 'fleet_role', '') $$;

alter table fleet.project enable row level security;       -- the owner bypasses it (the SECURITY DEFINER functions are the owner's); do NOT `force`
create policy project_read on fleet.project for select to authenticated using (
  tenant = fleet.jwt_tenant()                                                  -- Tenant.allowed: the owner's own tenant
  or exists (select 1 from fleet.trust_edge e                                  -- or an explicit, directional read edge from the owner to the reader
             where e.owner = project.tenant and e.reader = fleet.jwt_tenant() and e.kind = 'read'));
-- No tenant claim: jwt_tenant() is null, the comparison is null, no row (Tenant.allowed_untenanted_none: fail closed).
-- No insert/update/delete policy exists, and no write grant: nobody writes a table through the API.
-- The same two predicates, select only, on charter_history, identity, identity_history, backlog_entry, backlog_sent, audit; console_state: using (user_id = auth.uid()).

create or replace view console.project with (security_invoker = true) as select project, tenant, version from fleet.project;   -- runs as the caller, so the policy applies
create or replace function console.request_charter_edit(p_charter jsonb) returns text
language plpgsql security definer set search_path = fleet, lung, pg_temp as $$
begin
  if fleet.jwt_tenant() is null or fleet.jwt_role() not in ('operator','admin') then raise exception 'console: not allowed' using errcode = '42501'; end if;
  -- the project must be the caller's tenant's (or new, for an admin): checked here against fleet.project
  insert into fleet.audit (tenant, actor, action, subject, request) values (fleet.jwt_tenant(), auth.uid()::text, 'charter_edit', p_charter->>'project', p_charter);
  return lung.send('inbox_charters', 'charter:' || (p_charter->>'project') || ':' || gen_random_uuid()::text,
                   jsonb_build_object('tenant', fleet.jwt_tenant(), 'by', auth.uid()::text, 'charter', p_charter))::text;
end $$;
grant execute on function console.request_charter_edit(jsonb) to authenticated;
```

The tenant in the item is taken from the TOKEN, never from an argument. The policy and the function repeat `LungSpec.Tenant.allowed`: reading in the owner's tenant or through a `read` edge, sending through a `send` edge, never writing across a tenant. The harness's rule is that a boundary must not decide, so this copy is covered by a DIFFERENTIAL suite (section 7, item 5): a table of (subject, owner, right) cases evaluated by `Tenant.allowed` and by the SQL as `authenticated` with `set local request.jwt.claims`; any disagreement fails. `VERIFY ON DAY ONE (V10)` includes that `set local request.jwt.claims` plus `set local role authenticated` reproduces what the API does.

### 2.6 Migrating today's database

Today: one Postgres (the fleet's pgvector server) with pgmq as plain SQL (`pool/sql/pgmq.sql`), database `lungpool`, owner `lungpool_owner`, host logins `h_<host>`, a door login, five hosts each running `pool/loop`. The queue's address is host DATA (`queue.host/port/db/user/sslmode` in the host profile, with `LUNG_POOL_*` over it: docs/pool-hosts.md), so the move needs NO code change, only data. Passwords come from the operator's secret store under `LUNGPOOL_<HOST>_PASSWORD` (`pool/loop`).

The order (the old database is only read and stopped, never changed; every step before 7 is reversible):

1. **Prove the new project first**: day-one steps 1 to 9 of section 5, on the empty project, including the law suite and a canary. Then empty the new queue so that only the old data will be in it (new database only): as the owner, `select pgmq.drop_queue('pool'); truncate lung.sent, lung.hold, lung.outcome; select lung.open_queue('pool');`.
2. **Drain, host by host**, with the mechanism that exists: `touch ~/.lung/pgmq/pool.off` on each host (docs/pool-hosts.md, "Stop taking new work": running items finish). Stop the producers (timers that `send`) the same way; on the OLD server `alter role <door login> nologin` is the reversible stop.
3. **Wait until nothing is held.** On the old database: `pool/lung-q snapshot pool | jq -s 'map(select(.visible == false and .host != null)) | length'` must print `0` (a held item is not visible and has a holder; a delayed item has no holder). A long item: wait. Cancelling it (`lung.cancel`) is an administrator's act on someone's work and irreversible: ask first.
4. **Back up** with the tool that exists: `LUNG_POOL_HOST=<old> LUNG_POOL_DB=lungpool LUNG_POOL_USER=lungpool_owner PGPASSWORD=<LUNGPOOL_OWNER_PASSWORD> pool/dump <dir>` writes `lungpool-<UTC>.dump` and its `.sha256`, reads the dump back with `pg_restore -l`, and prints the size and the number of tables with data. Then `sha256sum -c`.
5. **Load into the new project** over a connection that holds a session (see the matrix: not a transaction-mode pooler; `VERIFY ON DAY ONE (V7, V14)`). List first, read the list, restore exactly it:
   ```
   pg_restore -l lungpool-<UTC>.dump | grep -E 'TABLE DATA (lung|pgmq) (sent|hold|outcome|q_pool|a_pool) ' > toc.list ; cat toc.list
   pg_restore --data-only --no-owner -L toc.list -d "$NEWDSN" lungpool-<UTC>.dump
   ```
   A data-only restore does not move pgmq's message-id sequence: `select setval(pg_get_serial_sequence('pgmq.q_pool','msg_id'), greatest(coalesce((select max(msg_id) from pgmq.q_pool),0), coalesce((select max(msg_id) from pgmq.a_pool),0), 1));`. The archive is restored as well as the live rows because `lung.outcomes` finds an item's `id` by joining `a_pool` on `msg_id`. Compare `\d pgmq.q_pool` and `\d pgmq.a_pool` in both databases before restoring: pgmq's table layout may differ between the old plain-SQL copy and the new server's (`VERIFY ON DAY ONE (V6)`); if it does, restore through `lung.send` instead: for each pending item, `lung.original` (old) then `lung.send` (new), and carry the outcomes with an owner-only `insert` into `lung.outcome` and `lung.sent`. The old outcomes are what `choose` reads for dependencies, so they must arrive.
6. **Verify the copy**: the same counts on both sides: `select count(*) from lung.sent`, `lung.outcome`, `pgmq.q_pool`, `pgmq.a_pool`; `pool/lung-q outcomes pool | wc -l` against each host's connection; and `LUNG_Q=pool/lung-q pool/conformance.sh --live` against the new server (it runs on throwaway `inbox_*` queues and touches nothing else).
7. **Switch, host by host** (the point of no return for that host's new work): set `queue.host/port/db/user/sslmode` in the host profile (`user` verbatim, because a pooler may want `ROLE.PROJECTREF`), put the new password under the same Doppler name, restart the loop (`systemctl --user restart lung-pool-loop`), `rm ~/.lung/pgmq/pool.off`, watch `~/.lung/pgmq/loop.log`. Start with one host and one canary item; then the rest; then the producers, last.
8. **Retire the old database** only after a soak the owner agrees to: stop it, do not drop it; the nightly `pool/dump` timer is repointed at the new server first (`pool/dump` reads the same variables).

**Rollback.** Before step 7: remove `pool.off`; nothing changed. After step 7 on some hosts: set `pool.off` on all, wait for nothing held (step 3 on the NEW database), point the profiles back. Items that finished in the new database have no outcome in the old: they are finished by id in the new one and their ids are in the old `lung.sent`, so the old queue would run them again. Before pointing back, therefore, copy the new outcomes across with the same owner-only insert of step 5 and `lung.sent` for the ids sent since, or cancel the duplicates (`lung.cancel`, an administrator's act). This is the reason to switch one host first and to soak before the producers move.

## 3. ClickHouse (the fleet's database `lung_fleet`)

Everything about ClickHouse below is an assumption about a service I cannot reach: that its engines, `LowCardinality`, row policies, `TTL ... DELETE`, materialized views, `AggregatingMergeTree`, async inserts and `JSON`-free typed columns exist as used. None of them is asserted by version: `VERIFY ON DAY ONE (V20 to V27)` runs each statement of this section once on an empty database, and a statement that is refused is a finding, not a surprise at 3 a.m.

### 3.1 The events, and what is NOT an event

The telemetry audit (section 1) found the typed facts. A row in ClickHouse is one of five CLASSES, each its own table because each has its own rate, its own retention and its own columns (0054 principle 1 asks for one correlation vocabulary, not one table). The sort key of every table starts with `tenant` (0055 consequence 1; the default is the empty string, "none"):

| class | table | one row per | audit source | rate |
|---|---|---|---|---|
| outcome | `outcomes` | item ending (landed, blocked, cancelled, reaped, needs clarification) | row 10 (+ G1, G4, N6, N9 additions), N2 (a reaped item is a `runFailed` outcome since `lung.reap`) | hundreds a week |
| model call | `calls` | model call | row 3 (`usage` records), N8 | the largest of the item-bound ones (6) |
| tick | `ticks` | tick of a host (`TickEvent`: `ev`,`t`,`host`,`end`,`item`,`msg`,`gen`,`failing`,`claimable`,`held`,`claimed`) | rows 17, 19; G2; N3, N4 | one per host per 20 s: the highest rate |
| run | `run_events` | supervisor event except `beat` (N5): `renewRefused`, `renewUnreachable`, `deadline`, `workerGone`, `workerStopped`, `finished`, `finishRefused`, `finishUnreachable`, `cleaned` | row 16 | a few per item |
| series | `scoreboard`, `queue_samples` | a measurement of a binary at a commit; a queue depth sample | G3, N7; Metrics `queueOf` | tiny |

**Not events: the lease renewal and the beat.** One renewal per running item per beat is the largest regular write in Postgres (`update pgmq.q_pool set vt = ...`, `lung.renew`), and it is not worth a ClickHouse row: its information is "alive", which the outcome's `wallS` and the absence of a `renewRefused` already say. Only a REFUSED or unreachable renewal is an event (`run_events`). **Journals are not rows**: a journal holds prompts (principle 7) and is evidence BY REFERENCE: an object-storage key (`journal_ref`) and its head hash on the `outcomes` row; its own access rule is the store's. Nothing in `lung_fleet` carries a prompt, a tool argument or a model reply. The one exception is `what`, the first 70 characters of an item's intent, copied into every outcome body (audit N10): it is kept in `outcomes.what` as a plain column so that it can be dropped by one `ALTER ... DROP COLUMN` or never inserted, whichever the owner decides. The sink adapter takes a flag to omit it: default is to omit (a decision for the owner, not mine).

### 3.2 DDL sketches

Column names follow the outcome body keys that exist (`PoolEvent.event`: `outcome`, `kind`, `sha`, `landedSha`, `orchestrated`, `spentPico`, `rounds`, `calls`, `promptTokens`, `cachedTokens`, `wallS`) plus the audit's additions (`queue`, `enqAtS`, `claimedAtS`, `completionTokens`, `reasoningTokens`, `spentExact`, `routeClass`, `routeReasoning`, `model`) and 0054's (tenant, instance, profile, round). A number the worker did not report is NULL, never 0 (`PoolEvent`: "never a zero that looks like a measurement"), so those columns are `Nullable`. Timestamps are UTC milliseconds, `DateTime64(3, 'UTC')`; the queue's clock is the DATABASE's, whole seconds (audit G1), kept as separate `*_db_s` columns because the two clocks must not be subtracted from each other.

```sql
create database if not exists lung_fleet;

create table lung_fleet.outcomes (
  tenant          LowCardinality(String),                 -- '' = none
  project         LowCardinality(String),
  queue           LowCardinality(String),                 -- G1
  item            String,                                 -- the item id (high cardinality)
  gen             UInt32,                                 -- the delivery
  host            LowCardinality(String),                 -- the profile id (= the login without h_, once "one host identity" has landed)
  instance        String,                                 -- (host, item, gen) today; a per-agent id after the `ident` record (audit G1, deferred)
  profile         LowCardinality(String),
  outcome         LowCardinality(String),                 -- landed | blocked | cancelled | needsClarification | ...  (PoolRowsRead.Ending)
  kind            LowCardinality(String),                 -- the typed block kind; '' when not blocked
  class           LowCardinality(String),                 -- the WORK class (body.class)
  route_class     LowCardinality(String),  route_reasoning LowCardinality(String),  model LowCardinality(String),     -- G4, N8: '' when not routed
  sha             String, landed_sha String,
  rounds          Nullable(UInt32), calls Nullable(UInt32),
  prompt_tokens   Nullable(UInt64), cached_tokens Nullable(UInt64), completion_tokens Nullable(UInt64), reasoning_tokens Nullable(UInt64),   -- N9
  spent_pico      Nullable(UInt64), spent_exact Nullable(Bool),                                                                            -- N6
  wall_s          Nullable(UInt32),
  enq_db_s        Nullable(UInt32), claimed_db_s Nullable(UInt32), finished_db_s UInt32,   -- the queue's own clock, whole seconds (G1; `at` of lung.outcome)
  ts              DateTime64(3, 'UTC'),                    -- when the sink wrote it, by the writer's clock
  journal_ref     String, journal_head String,             -- evidence by reference
  what            String,                                  -- audit N10; omitted by default
  event_id        UUID                                     -- for the writer's idempotent retry (3.4)
) engine = ReplacingMergeTree(ts)
  partition by toYYYYMM(ts)
  order by (tenant, project, finished_db_s, queue, item, gen)    -- the key IS the identity of the row: a re-insert replaces
  ttl toDateTime(ts) + interval 5 year delete;                   -- evidence of work done: the longest; the owner sets it. Data, not a default of ours.

create table lung_fleet.calls (
  tenant LowCardinality(String), project LowCardinality(String), queue LowCardinality(String), item String, gen UInt32,
  host LowCardinality(String), instance String, profile LowCardinality(String), round UInt16, n UInt32,        -- n: the call's number in the run (journal `usage` rec)
  model LowCardinality(String), provider LowCardinality(String), route_class LowCardinality(String),
  ts DateTime64(3, 'UTC'),
  prompt_tokens UInt64, cached_tokens UInt64, completion_tokens UInt64, reasoning_tokens Nullable(UInt64),
  cost_pico Nullable(UInt64),                                    -- pc: null when unpriced
  latency_ms UInt32, ok Bool
) engine = MergeTree partition by toYYYYMMDD(ts) order by (tenant, project, ts, item, n)
  ttl toDateTime(ts) + interval 90 day delete;

create table lung_fleet.ticks (
  tenant LowCardinality(String), host LowCardinality(String), ts DateTime64(3, 'UTC'),
  end LowCardinality(String),                                    -- started | skipped | idle | storeUnreachable   (TickEvent.endName)
  failing Array(LowCardinality(String)),                         -- the guard names (TickEvent Guard.name): off, draining, cpuPressure, ...
  claimable UInt32, held UInt32, claimed UInt8,
  item Nullable(UInt32), msg Nullable(UInt64), gen Nullable(UInt32)
) engine = MergeTree partition by toYYYYMMDD(ts) order by (tenant, host, ts)
  ttl toDateTime(ts) + interval 30 day delete;

create table lung_fleet.run_events (
  tenant LowCardinality(String), project LowCardinality(String), queue LowCardinality(String), item String, gen UInt32,
  host LowCardinality(String), ts DateTime64(3, 'UTC'), event LowCardinality(String)       -- RunEvent name, without `beat`
) engine = MergeTree partition by toYYYYMM(ts) order by (tenant, project, ts, item) ttl toDateTime(ts) + interval 1 year delete;

create table lung_fleet.scoreboard (tenant LowCardinality(String), project LowCardinality(String), ts DateTime64(3,'UTC'), commit String,
  binary LowCardinality(String), specified_hundredths UInt32, deciding UInt32)
  engine = MergeTree order by (tenant, project, binary, ts);                   -- no TTL: it is the series (G3); a few rows a landing

create table lung_fleet.queue_samples (tenant LowCardinality(String), queue LowCardinality(String), ts DateTime64(3,'UTC'),
  pending UInt32, held UInt32, delayed UInt32, exhausted UInt32, db_now_s UInt32)
  engine = MergeTree partition by toYYYYMM(ts) order by (tenant, queue, ts) ttl toDateTime(ts) + interval 1 year delete;
```

Choices and why: `tenant` first in every key (the row policy of 3.5 and the tenant's data are then one contiguous range; 0054 principle 1); `LowCardinality` for the columns that take tens of values (host, project, model, outcome, kind, class) and plain `String` for the item id and the hashes, which are the high-cardinality ones; monthly partitions for rare tables, daily for the busy ones so that a TTL drops whole parts; `ReplacingMergeTree` only for `outcomes` (an outcome is written once by `finish`, and a retried insert must not double it; `FINAL` or `argMax` in the views reads the latest); the others are append-only and a rare duplicate on a retry is tolerated in a count (the sink's retry is idempotent by `event_id` only where it matters, 3.4). TTL by class: model calls 90 days (the largest per item and the least valuable once summed: the daily rollup below keeps the totals), ticks 30 days (their value is the last hour and the trend, kept by the rollups), run events and queue samples a year, outcomes five years (a record of what was done and what it cost; the owner's number, `VERIFY` is not the point, it is DATA: 0054 "Decide later": retention). Every TTL is a number that protects the money or the disk, not a limit on what a model reads: it belongs in `docs/limits.md` with the harm it prevents when the item lands (section 7, item 10).

### 3.3 The materialised views: the metrics of 0054

The definitions of the metrics are the proved functions of `LungSpec.Metrics` and `TickEvent` (0054 principle 2). A view in ClickHouse is a SECOND implementation of the arithmetic, so it computes only sums, counts and sums-of-states (no judgment, no thresholds), and the same differential rule as in 2.5 applies: a suite feeds one table of rows to `Metrics` and to the views and compares (section 7, item 11). Each view writes into a `SummingMergeTree` or `AggregatingMergeTree` target keyed `(tenant, ..., bucket)`. `VERIFY ON DAY ONE (V23)`: that these statements are accepted and a view fires on insert.

```sql
-- block rate by typed kind, per project and hour: Metrics.blockCount / kindCount / blockRate are sums of these
create table lung_fleet.m_outcomes_hour (tenant LowCardinality(String), project LowCardinality(String), hour DateTime('UTC'), outcome LowCardinality(String), kind LowCardinality(String),
  n UInt64, spent_pico UInt64, spent_unreported UInt64, wall_s UInt64, wall_unreported UInt64, prompt UInt64, cached UInt64)
  engine = SummingMergeTree order by (tenant, project, hour, outcome, kind);
create materialized view lung_fleet.mv_outcomes_hour to lung_fleet.m_outcomes_hour as
  select tenant, project, toStartOfHour(ts) as hour, outcome, kind, count() as n,
         sum(ifNull(spent_pico,0)) as spent_pico, countIf(spent_pico is null) as spent_unreported,
         sum(ifNull(wall_s,0)) as wall_s, countIf(wall_s is null) as wall_unreported,
         sum(ifNull(prompt_tokens,0)) as prompt, sum(ifNull(cached_tokens,0)) as cached        -- cache hit = cached / prompt over rows that reported both (Metrics.cacheHit); the view's sums are over all rows: see item 11
  from lung_fleet.outcomes group by tenant, project, hour, outcome, kind;
-- cost and wall per landing = spent_pico / n and wall_s / n where outcome = 'landed', with `spent_unreported` beside it (Metrics.perLanding: the total, the landings, the unreported)

-- enqueue-to-claim latency: whole seconds of the QUEUE's clock only (Metrics.latencyOf; a claim before the enqueue is refused, not clamped)
create table lung_fleet.m_latency_hour (tenant LowCardinality(String), project LowCardinality(String), hour DateTime('UTC'),
  n AggregateFunction(count), q AggregateFunction(quantiles(0.5, 0.9, 0.99), UInt32), refused UInt64)
  engine = AggregatingMergeTree order by (tenant, project, hour);
create materialized view lung_fleet.mv_latency_hour to lung_fleet.m_latency_hour as
  select tenant, project, toStartOfHour(ts) as hour, countStateIf(claimed_db_s >= enq_db_s) as n,
         quantilesStateIf(0.5, 0.9, 0.99)(claimed_db_s - enq_db_s, claimed_db_s >= enq_db_s and enq_db_s is not null and claimed_db_s is not null) as q,
         countIf(enq_db_s is null or claimed_db_s is null or claimed_db_s < enq_db_s) as refused
  from lung_fleet.outcomes group by tenant, project, hour;

-- queue depth: not a view, a sample series (queue_samples) written by the mirror each minute from lung.snapshot (Metrics: queue by state).
-- idle capacity with ready work: per host and minute, the tick facts (TickEvent.claimable, claimed, failing) summed; "ready work waiting while nobody took it" is
-- the minutes in which the fleet's max(claimable) > 0 and its sum(claimed) = 0. Which of those is an ALERT is LungSpec.Alerts's (audit item 10), not this view's.
create table lung_fleet.m_ticks_min (tenant LowCardinality(String), host LowCardinality(String), minute DateTime('UTC'),
  ticks UInt64, claimed UInt64, skipped UInt64, idle UInt64, unreachable UInt64, max_claimable UInt32, max_held UInt32, no_headroom UInt64)
  engine = SummingMergeTree order by (tenant, host, minute);       -- the two max_ columns are summed on a merge: read them with max() over a re-aggregated select, not from a merged row (a known SummingMergeTree trap; use AggregatingMergeTree with maxState if this is kept: item 11)
create materialized view lung_fleet.mv_ticks_min to lung_fleet.m_ticks_min as
  select tenant, host, toStartOfMinute(ts) as minute, count() as ticks, sum(claimed) as claimed, countIf(end = 'skipped') as skipped, countIf(end = 'idle') as idle,
         countIf(end = 'storeUnreachable') as unreachable, max(claimable) as max_claimable, max(held) as max_held, countIf(notEmpty(failing)) as no_headroom
  from lung_fleet.ticks group by tenant, host, minute;
-- "a host that stopped ticking" (G5) is the absence of a row here for longer than a period: computed by the reader, from `t`, never a column.
```

### 3.4 How events reach ClickHouse, and which Postgres tables are mirrored

**Principle 6 (events leave the host as they happen; the host is cattle) decides this; principle 4 (a sink is an adapter outside the core) fixes where the code goes.** The core writes one JSON line per event to a stream the operator names (the audit's plan: items 2, 6, 7, 9 emit lines; the first sink is a file or stderr, as now). The adapter `lung-sink` is a separate small process on each host: it reads that stream and inserts. Two routes, and the recommendation:

| route | path | for | against |
|---|---|---|---|
| **A. Direct** (recommended first) | each host's `lung-sink` posts batches over HTTPS to ClickHouse's HTTP interface, as `ins_<host group>`, `INSERT ... FORMAT JSONEachRow`, with async inserts so that many small batches are merged on the server | fewest parts to run and to prove; the writer user has nothing but `INSERT` | the host holds a ClickHouse credential (blast radius: it can add rows, never read); a ClickHouse outage must not stop work: the sink spools to a local file and retries (a bound is needed for the spool: it protects the host's disk, `docs/limits.md`); an IPv4/IPv6 or egress rule on a cloud VM is the VM's problem (`VERIFY V12`) |
| **B. Edge buffer** (when the number of hosts or the burst rate makes A fragile) | each host posts to an edge Worker, which validates the line against the event's key list and forwards in batches (a Worker, a queue, or a pipeline product of the platform) | the host holds no ClickHouse credential, only a signed URL or a token that can post lines; a bad line is refused at the edge; one place batches | one more thing to prove: the Worker must decide NOTHING but "is this a known event with the right keys" (a decoder, `TickEvent.keys` is the example); and platform limits on batch size, which I do not assert (`VERIFY V28`) |

Both routes carry `tenant` from the host's own data, and the writer's identity decides which `tenant` values it may insert (a policy on insert is not a ClickHouse feature I can assert: `VERIFY ON DAY ONE (V25)`; if absent, route B is where the tenant is checked). Every line carries an `event_id` (a hash of the event's key fields) so that a retry after a lost reply is idempotent where the table is a `ReplacingMergeTree`; the other tables tolerate a duplicate (section 3.2). The outcome events are the one class that MUST NOT be lost, and they already have a durable home, the queue's `lung.outcome`: the mirror below reconstructs them even when a sink was down.

**Which Postgres tables are mirrored (change data capture), and which are not.** The queue's source of truth stays Postgres. A mirror adapter (`feed_<name>`, 2.3) reads typed rows and inserts into ClickHouse, resuming from a cursor it keeps in ClickHouse itself (the largest `finished_db_s` and `msg_id` it has inserted; the same cursor idea as `lung-queue blocks CURSORFILE`):

| Postgres | to ClickHouse | how | why |
|---|---|---|---|
| `lung.outcome` (through `lung.outcomes`) | `outcomes` | the mirror polls `lung.outcomes('pool')` for `msg_id` above its cursor; one row per finished item | the outcome body is already the typed event; this also covers the items that no sink saw (a reaped item has an outcome, audit N2); idempotent by the table's key |
| `lung.snapshot` | `queue_samples` (counts only) | the mirror samples every minute and inserts the counts by state; the rows themselves are not copied | a depth series (Metrics queue by state); a held item's lease is not telemetry |
| `fleet.charter_history` | none (read by the console from Postgres); `m_charter` only if a trend of budgets is wanted | no CDC | append-only and tiny; the console reads Postgres through RLS |
| `fleet.audit` | none | the console reads Postgres | an audit trail has one home |
| `lung.sent`, `lung.hold`, `pgmq.*`, `fleet.identity*`, `fleet.backlog*`, `fleet.channel`, `fleet.console_state` | none | no CDC | working state, not events: a mirror of them is a second copy to keep true. Delivery history (`lung.hold`) is read through the paged feed function (section 7 item 9) if the lease-loss rate is wanted, and otherwise comes from `run_events` |

Why a polling mirror and not logical replication: a managed Postgres's logical replication needs a replication-capable role and a slot that, left unread, holds back the server's disk, and is one more privilege to give; the queue's own function surface already offers a cursor read of finished items. `VERIFY ON DAY ONE (V15)` records whether logical replication is available at all, as a later option; it is not planned.

### 3.5 Users, row policies, quotas

```sql
create user ins_fleet   identified with sha256_password by '<from the secret store: CLICKHOUSE_INS_FLEET_PASSWORD>' settings readonly = 0;   -- the writer
grant insert on lung_fleet.outcomes, lung_fleet.calls, lung_fleet.ticks, lung_fleet.run_events, lung_fleet.scoreboard, lung_fleet.queue_samples to ins_fleet;   -- INSERT and nothing else (no select, no alter, no create)
create user rd_<tenant> identified with sha256_password by '<CLICKHOUSE_RD_<TENANT>_PASSWORD>';                                                                     -- one reader per tenant
grant select on lung_fleet.* to rd_<tenant>;
create row policy if not exists p_<tenant>_outcomes on lung_fleet.outcomes using tenant = '<tenant>' to rd_<tenant>;      -- one policy per table; generated from fleet.tenant, never by hand
-- the console API reads through PARAMETERISED VIEWS that inject the tenant (0055): a parameter of a view is data the API fills from the JWT claim, NOT a user's own choice;
-- the row policy is the second wall, so a wrong view still cannot cross a tenant.
create settings profile if not exists sp_reader settings max_execution_time = 30, max_rows_to_read = 100000000, readonly = 1 to rd_<tenant>;   -- protects the service from one query; a number for the machine, not for a model
```

The row policy and the view parameter repeat `Tenant.allowed` (read in the owner's tenant; cross-tenant read only by an explicit edge, which is a row-policy `OR` generated from `fleet.trust_edge`). It is generated from the Postgres table and checked by the same differential suite (section 7, item 5). `VERIFY ON DAY ONE (V24, V25, V26)`: row policies exist and apply to the materialised views' target tables and to parameterised views; whether a user with only INSERT can use async inserts; and the settings-profile names accepted. A reader of an aggregate table sees rows of other tenants if the policy is missing on THAT table: the policy list is generated for every table of `lung_fleet`, and a new table without one fails the day-one check (a query over `system.tables` and `system.row_policies`, section 5).

## 4. The connection matrix

What each client is, what it connects to, and why. A secret is named, never given: the NAME is the key in the operator's secret store (today Doppler project `fleet`, config `dev_work`; the store is a port, so the names are the contract). `pool/lung-q` starts one `psql` process per verb (so one connection per call, no session state, one statement), which is why a transaction-mode pooler suits every verb of the queue; only `LISTEN` (the wake hint) and `pg_restore` need a session. Every assumption in this table about the pooler, the roles' names or the network is `VERIFY ON DAY ONE (V7, V8, V9, V12, V13, V14)`.

| client | endpoint | role | secret NAME | pooler mode | why |
|---|---|---|---|---|---|
| worker VM: `lung-serve` tick, `lung-work`, `lung-dispatch`, `lung-queue` (claim, renew, finish, snapshot, outcomes) | the project's POOLER host, port as `queue.port` (host data) | `h_<host id>`, verbatim in `queue.user` (it may need the form `ROLE.PROJECTREF`) | `LUNGPOOL_<HOST>_PASSWORD` (exists; `pool/loop` hands it to the program as `PGPASSWORD`) | transaction | a worker VM is cattle with a churn of connections (one per verb); the pooler absorbs it and keeps the server's connection count flat. IPv4 reachability: the pooler is the path to assume for a VM that may have only IPv4, because a direct connection may be IPv6-only (V8). TLS: `queue.sslmode` `verify-full` (V9) |
| worker VM: the wake listener (`LISTEN lung_ready`, decision 0057), when it exists | DIRECT or SESSION-mode endpoint | the same `h_<host id>` | the same | session (never transaction: a transaction pooler may not keep a `LISTEN`) | the hint is optional; if V13 fails, the poll stays the only path and nothing else changes |
| worker VM: the telemetry sink (`lung-sink`, route A) | ClickHouse HTTPS endpoint, database `lung_fleet` | `ins_fleet` (INSERT only) | `CLICKHOUSE_INS_FLEET_PASSWORD` | n/a (HTTP; async inserts) | a leak lets an attacker add rows, never read; the rows are tenant-stamped by the sink and checked on the way in (3.4) |
| steward instance (a program on a worker VM; `send`, charter and backlog reads) | pooler | `stw_<tenant>` | `LUNGPOOL_STW_<TENANT>_PASSWORD` | transaction | `lung.send` and the three read functions only; it cannot write a charter or claim an item |
| the charter applier (a program on a worker VM, claims `inbox_charters`) | pooler | `h_<host id>` for the claim and finish, plus a login `fleetapply_<tenant>` that may execute `fleet.charter_append` and `fleet.registry_put` | `LUNGPOOL_FLEETAPPLY_<TENANT>_PASSWORD` | transaction | the apply is a separate, narrower role than a worker's, so a worker that is subverted cannot rewrite a charter (a worker never holds it); item 7 of section 7 |
| console API on an edge Worker, reading and requesting | the project's REST API URL, with the console user's own JWT forwarded | `authenticated` (set by the API from the token) | none held by the Worker for Postgres: the user's token is the credential (the Worker verifies it with the project's verification key, named `FLEET_JWT_VERIFY_KEY`; whether it is a shared secret or a public key is V10) | n/a (HTTP) | RLS is the wall, so a Worker bug cannot return another tenant's rows. If a direct database connection from a Worker is ever needed (a Durable Object that tails changes), it uses a separate login `console_feed` with `select` on `console.*` only, through the platform's connection-pooling product (`VERIFY ON DAY ONE (V29)`) |
| console API: trends and digests | ClickHouse HTTPS, parameterised views | `rd_<tenant>` (SELECT with row policy, `readonly`) | `CLICKHOUSE_RD_<TENANT>_PASSWORD` (a Worker secret binding per tenant) | n/a | the tenant parameter comes from the verified JWT claim, never from the request; the row policy is the second wall. One secret per tenant is the price: the alternative (one reader, tenant passed as a setting) makes the view the only wall, and is not recommended |
| the mirror adapter (`lung-mirror`) | pooler for reads; ClickHouse for inserts | `feed_<name>`; `ins_fleet` | `LUNGPOOL_FEED_<NAME>_PASSWORD`, `CLICKHOUSE_INS_FLEET_PASSWORD` | transaction | reads only the paged feed functions; one instance, on one host (a second one only duplicates idempotent rows) |
| operator (the captain), a migration, `pool/dump`, `fleet.sql` | DIRECT (or session pooler) | `lungpool_owner` for DDL and the dump; `adm_<person>` for `lung-q cancel/release/open/close` | `LUNGPOOL_OWNER_PASSWORD` (exists), `LUNGPOOL_ADM_<PERSON>_PASSWORD` | session | DDL, `pg_dump` and `pg_restore` hold a session and long statements; `pool/dump` uses `timeout 600 pg_dump`. Used from one named machine, never from a worker |
| operator, ClickHouse DDL and TTL changes | ClickHouse HTTPS or native | `ch_admin` | `CLICKHOUSE_ADMIN_PASSWORD` | n/a | not on any worker; DDL for `lung_fleet` is applied from a checked-in file |
| conformance (day one, then Tier 2) | DIRECT or session pooler, `--live` | `lungpool_owner` + the canary logins | `LUNGPOOL_OWNER_PASSWORD`, `LUNGPOOL_CANARY1_PASSWORD`, ... | session | `pool/conformance.sh --live` reads `LUNGPOOL_<HOST>_PASSWORD` for each role it is told about (`LUNGQ_LIVE_ROLES`); a pooler's `ROLE.PROJECTREF` naming makes `session_user` differ from the login, and the laws compare the two: run the suite where `session_user` is the plain role name (V7) |

Not in the matrix on purpose: a host never connects to ClickHouse as a reader and never to `fleet.*`; the console never connects to the queue; nothing connects to the application's database.

## 5. Day-one verification

Run once the two services exist, in this order; stop at the first failure and record it (a failed check changes the plan, it is not an obstacle to push through). Every `Vn` above is checked here, by the command shown. `$ADMIN` is a DSN of the owner over a DIRECT or session connection; secrets come from the secret store into the environment, never onto a command line or into a file of the repository. Nothing here is run by this study.

**Step 1: the server (V1).**
`psql "$ADMIN" -Atc "show server_version; select current_user, session_user; select rolsuper, rolcreaterole, rolcreatedb from pg_roles where rolname = current_user"` records the major version and what the owner login may do. `psql "$ADMIN" -Atc "select name, default_version, installed_version from pg_available_extensions where name in ('pgmq','pg_cron','pgcrypto','pg_net')"` records what the project offers. Needed: `pgmq` available OR the plain-SQL route (V3 fallback (a)).

**Step 2: pgmq and its signatures (V2).**
`psql "$ADMIN" -c "create extension if not exists pgmq"` (its schema, and whether it asks for a different one, is part of the result). Then:
`psql "$ADMIN" -Atc "select extversion from pg_extension where extname='pgmq'; select p.oid::regprocedure from pg_proc p join pg_namespace n on n.oid=p.pronamespace where n.nspname='pgmq' and p.proname in ('send','read') order by 1"`.
Required: a `pgmq.send` taking `(text, jsonb, jsonb, integer)` and a `pgmq.read` taking `(text, integer, integer, jsonb)`. Compare the extension version with `pool/PGIMAGE` (`v1.13.1`) and record the difference; an older or different set that lacks either signature fails here, not at the conformance suite.

**Step 3: can a login own the layer (V3, V4, V6, V11).**
As the owner: `create role lungpool_owner login createrole password ...` (V3: whether the platform lets the project role create roles at all; record the exact refusal if not), `create schema lung authorization lungpool_owner`, grant it `usage, create` on `pgmq` as needed, reconnect as it and run `psql -v ON_ERROR_STOP=1 -f pool/sql/lung.sql`. Then `select lung.open_queue('pool')` and `select * from lung.snapshot('pool')`. V4 passes when both run as that login with no superuser. V6: `\d pgmq.q_pool`, `\d pgmq.a_pool` saved to a file, compared to `pool/sql/pgmq.sql`'s tables. V11: `select defaclrole::regrole, defaclnamespace::regnamespace, defaclacl from pg_default_acl; select relname, relrowsecurity from pg_class c join pg_namespace n on n.oid = c.relnamespace where n.nspname in ('pgmq','lung') and relkind = 'r'; select grantee, privilege_type, table_schema, table_name from information_schema.role_table_grants where table_schema in ('pgmq','lung') and grantee in ('anon','authenticated','public')`: the last must return no rows, and no RLS flag may be true on a pgmq table.

**Step 4: grants and the role set.**
`psql "$ADMIN_AS_OWNER" -v ON_ERROR_STOP=1 -f pool/sql/grants.sql` (it creates `lung_host`, `lung_door`, `lung_admin`, `lung_view` unless they exist), then `pool/sql/fleet.sql` and `pool/sql/fleet-grants.sql` (items 2 and 3 of section 7 once they exist; before that, only `lung.sql` and `grants.sql` exist and this step is the first two). Create ONE host role: `create role "h_canary1" login password '<LUNGPOOL_CANARY1_PASSWORD>' in role lung_host;`, one door role in `lung_door`, one admin role in `lung_admin`.

**Step 5: the pooler and the role naming (V7, V8, V9, V12, V13, V14).**
For each of the direct and the pooler DSNs, from the machine that will run the worker (a VM of the cloud provider chosen, not the laptop): `PGCONNECT_TIMEOUT=5 psql "<dsn>" -Atc "select session_user, current_user, inet_server_addr(), ssl_is_used from pg_stat_ssl where pid = pg_backend_pid()"` (ssl view columns: read `pg_stat_ssl`); V7 records what `session_user` is when the login is `ROLE.PROJECTREF` (the law suite and `lung.host()` need the plain role name: if the pooler passes the dotted name through to `session_user`, `lung.host()` will strip only `h_`, and the host name in `lung.hold` would carry the suffix: record it and decide in item 4 of section 7). V8: `getent ahosts <direct host>` and `curl -4 -sS --max-time 5 -o /dev/null -w '%{http_code}' https://<direct host>:5432 ; echo $?` on an IPv4-only VM: record whether the direct host resolves to an IPv6 address only, and whether it connects. V9: `PGSSLMODE=verify-full PGSSLROOTCERT=<the project's CA> psql ...` succeeds; `PGSSLMODE=disable` is refused. V12: the same commands from the real worker VM image, because egress is the VM's. V13: `psql "<session or direct dsn>" -c "listen lung_ready" -c "select pg_sleep(5)"` while another session runs `select lung.send(...)` as the door role: a notification line appears; repeat through the transaction-mode pooler and record that it does not (that is expected, and why the matrix names a session endpoint for the listener). V14: `pg_dump --schema-only "<pooler dsn, transaction mode>"` and the same direct: record which works (pool/dump needs it).

**Step 6: the law suite against the new queue (the proof that the queue behaves).**
`doppler run -p fleet -c <config> -- env LUNG_Q=pool/lung-q LUNGQ_LIVE_HOST=<host> LUNGQ_LIVE_PORT=<port> LUNGQ_LIVE_DB=<db> LUNGQ_LIVE_OWNER=lungpool_owner LUNGQ_LIVE_ROLES="a=h_canary1 b=h_canary2 c=h_canary3 door=h_door1" pool/conformance.sh --live` with `LUNGPOOL_OWNER_PASSWORD` and `LUNGPOOL_CANARY<N>_PASSWORD` for each role in the environment (`--live` reads exactly these names; its role-to-name rule is `LUNGPOOL_<ROLE minus h_, upper-cased>_PASSWORD`, so name the canary logins `h_canary1` ... accordingly). It runs on throwaway `inbox_*` queues, drops them in its trap and touches nothing else. Required result: `conformance: N passed, 0 failed, K skipped` and exit 0; READ the skips: a SKIP is not a pass (`--live` skips the laws needing a server it owns, `restart`, and `doorrole`, by its own CAPS list). Laws that need a capability the managed server may lack (`wake`: V13) print SKIP. Run it twice: once over the DIRECT endpoint, once over the pooler in the mode the workers will use; a law that differs between the two is a finding. The same command with `LUNG_Q` pointing at another implementation is how a second adapter is proved. Before relying on the result, run the mutant check: `LUNGQ_LUNG_SQL=<a mutated copy of lung.sql> ... pool/conformance.sh --live` must FAIL (a suite that cannot fail proves nothing); the law suite for the OWNER's mutants exists in Tier 2, this repeats one by hand.

**Step 7: the fleet schema and RLS (V10).**
`psql -f pool/sql/fleet.sql`; create two test tenants, two console users with `app_metadata` claims set by the admin API (V10), and run the table of (subject, owner, right) cases from item 5 of section 7 as `authenticated` with `set local role authenticated; set local request.jwt.claims = '{"sub":"...","app_metadata":{"tenant":"t1","fleet_role":"operator"}}'`; then do the same through the project's REST endpoint with a real token for one case and compare. A token with no tenant claim must return no row and `request_charter_edit` must refuse.

**Step 8: ClickHouse (V20 to V27).**
`clickhouse-client --host <h> --secure --user ch_admin --query "select version(), currentUser(); select name from system.table_engines where name in ('ReplacingMergeTree','SummingMergeTree','AggregatingMergeTree','MergeTree')"` (V20, V21). Apply section 3.2 and 3.3 (item 8 of section 7, once the file exists) and run: `select count() from system.tables where database = 'lung_fleet'` (the number of tables must equal the number in the file; V22 passes when each `create` was accepted, including `LowCardinality`, `ttl ... delete` and `partition by`); insert one row into `outcomes` and read `m_outcomes_hour` (V23: the view fired). `create row policy ...` for a test tenant, then as `rd_test`: `select count() from lung_fleet.outcomes` returns only that tenant's rows (V24); `select name from system.row_policies` and `system.tables` must show a policy on EVERY table of `lung_fleet`, a query whose result is the empty set when none is missing: `select t.name from system.tables t where t.database='lung_fleet' and t.name not in (select table from system.row_policies where database='lung_fleet')`. V25: as `ins_fleet`: an insert succeeds, a `select` is refused, a `create table` is refused, an `alter ... delete` is refused; and an insert with `async_insert=1` succeeds. V26: `create settings profile` accepted and `rd_test` is bounded by it (`select 1 from numbers(1e12)` is refused). V27: `select name, delete_ttl_info_min, partition from system.parts where database='lung_fleet'` shows TTL info is recorded; a TTL actually removing rows is NOT waited for (record how long the service takes to run its TTL merges, and that is all).

**Step 9: the canary item, end to end.**
1. `pool/lung-q send pool canary-001 '{"project":"canary","intent":"echo canary","done_when":"done","retries":1}'` as the door login (exit 0 and a message id).
2. As `h_canary1`: `pool/lung-q snapshot pool | jq` shows it pending; `pool/lung-q claim pool canary-001 60` returns `{"msg_id","gen":1,"body"}`; `renew pool <msg> 1 60` exits 0; `finish pool <msg> 1 '{"outcome":"done","kind":"","spentPico":1,"rounds":1,"calls":1,"wallS":1,"host":"canary1"}'` exits 0.
3. `pool/lung-q outcomes pool | jq 'select(.id=="canary-001")'` shows one row naming `canary1` and `gen` 1; a second `send` of the same id exits 10; a `claim` by `h_canary2` before the finish exits 10.
4. The same item through the REAL worker on one VM of the chosen provider: a host profile whose `queue` block names the new endpoint (`queue.user` verbatim, `queue.sslmode`), the host's `lung-serve` started once under the loop's own unit, one trivial item whose intent is "make no change", and the item's outcome read with `pool/task --status <id>`. This proves a worker VM can reach the queue the way it will in production, which no psql from a laptop does.
5. The event reaches ClickHouse: the mirror (or, before it exists, one hand-made `INSERT ... FORMAT JSONEachRow` as `ins_fleet` from the same VM) puts one `outcomes` row; as `rd_<tenant>` read it back through the parameterised view; the console path: a signed-in test user calls `console.request_charter_edit` and the item appears in `inbox_charters` (`pool/lung-q snapshot inbox_charters`).
6. Clean up what the canary made: `pool/lung-q cancel`/`finish` for any item left; `drop role` the canary logins when the day is done. The canary leaves rows in `lung.sent` and `lung.outcome` for ids `canary-*`: harmless, and not deleted (an id is never reused by design).

**The list of every VERIFY, for the day's log.** V1 Postgres major (incl. `create or replace trigger`, `security_invoker`) and owner rights; V2 pgmq signatures and version; V3 role creation; V4 `SECURITY DEFINER` over pgmq as a non-superuser; V6 pgmq table layout against `pool/sql/pgmq.sql`; V7 pooler role naming and `session_user`; V8 direct connection IPv6-only; V9 TLS modes; V10 `auth.jwt()`, `app_metadata` claims, how a Worker verifies a token, `set local request.jwt.claims` equals the API; V11 default privileges, RLS on pgmq tables, no API exposure of `lung`/`pgmq`/`fleet`; V12 egress from the worker VM image; V13 `LISTEN` through which endpoint; V14 `pg_dump` and `pg_restore` through which endpoint; V15 logical replication available; V16 autovacuum on the pgmq tables and no pause on inactivity (`select relname, last_autovacuum from pg_stat_user_tables where schemaname='pgmq'`, and the project's settings page); V17 the pooler's client and pool limits and the project's connection limit (`show max_connections` and the pooler's settings); V20 ClickHouse version and user; V21 the engines; V22 `LowCardinality`, `TTL`, `partition by` accepted; V23 the materialised views fire; V24 row policies; V25 INSERT-only users and async insert; V26 settings profiles; V27 TTL bookkeeping; V28 the edge buffer's limits (route B only); V29 how a Worker reaches Postgres directly (only if it must).

## 6. Sizes: rows and bytes per day, so the tiers can be chosen

**What is a measurement and what is not.** From the item text: hundreds of outcomes a week (I use 300 a week, about 43 a day), one lease renewal per running item per beat. From the repository: a tick per host every 20 s (`pool/loop`: `sleep 20`), a beat of 30 s and a lease of 120 s (`pool/loop` defaults), five hosts (`docs/pool-hosts.md`). EVERYTHING ELSE is my estimate and marked so: the number of model calls per item, the bytes per row (the figures are the sum of the column widths of 3.2 plus ClickHouse's own overhead guessed at, BEFORE compression, which I cannot predict for this data), and the length of an item. I measured no table, ran no query and read no `docs/runs` file.

| stream | rows per day | basis | raw bytes per row (estimate) | raw KB per day | raw MB per year |
|---|---|---|---|---|---|
| `ticks` | 21,600 | 5 hosts x 3 per minute x 1,440; one JSON line per tick (`TickEvent`), whether or not it claimed | 260 | 5,600 | 2,050 |
| `outcomes` | 43 | 300 a week / 7 | 700 | 30 | 11 |
| `calls` | 2,100 (low) to 10,700 (high) | 43 items a day x 50 or 250 model calls per item (ESTIMATE: neither number is measured; an item has rounds and an orchestrated run makes many calls) | 250 | 540 to 2,700 | 200 to 980 |
| `run_events` | about 210 | 43 items x about 5 non-beat events (estimate; a clean item has `finished` and `cleaned`, a troubled one more) | 150 | 32 | 12 |
| `scoreboard` | about 300 | 43 landings x 7 binaries (the baseline lists seven; audit item 21) | 120 | 36 | 13 |
| `queue_samples` | 1,440 | one sample a minute | 80 | 115 | 42 |
| **ClickHouse total** | **about 25,000 to 34,000** | | | **about 6,400 to 8,500** (6 to 9 MB) | **about 2,300 to 3,100** (2.3 to 3 GB), before compression and before TTL |

So the telemetry is DOMINATED BY THE TICKS, which carry no information on a quiet host, and that is a design choice the owner can make with a number in hand: the tick event could be written only when its content differs from the host's previous tick (changed `end`, `failing` or `claimable`) plus one heartbeat per minute, which cuts the rows by more than an order of magnitude while keeping "a host that stopped ticking" (G5) computable. That rule is the sink's, but it DECIDES what is sent, so it must be a function in `spec/` (`TickEvent` has no such function today; item 12 of section 7). At 2 to 3 GB a year raw, with the TTLs of 3.2 (30 days of ticks, 90 of calls) the steady state is well under 1 GB uncompressed: any tier of any managed ClickHouse holds this; the choice of tier is made by the NUMBER OF CONCURRENT READERS and the price per month, which I did not look up, not by the volume.

**Postgres (Supabase).** Writes, by estimate, with one to five items running at a time:

| write | per day | note |
|---|---|---|
| lease renewals (`lung.renew`: an `update` of one `q_pool` row; a dead tuple each time) | 2,900 (one item running all day) to 14,400 (five) | one per beat of 30 s per running item. Not events. Each update leaves a dead row version that autovacuum must clean; at this rate that is nothing, but `VERIFY ON DAY ONE (V16)`: that autovacuum is on for the `pgmq` tables and the project is not on a tier that pauses on inactivity |
| ticks reading the queue | 21,600 `lung.snapshot` + `lung.outcomes` calls, by estimate | each tick of each host calls both functions when it has headroom (I did NOT read `DispatchTick` to see whether a tick that skips for want of headroom still reads; if it does not, the read count is lower). One `lung.claim` call (which calls `lung.reap`) per claim attempt |
| `lung.send`, `finish`, `lung.hold`, `lung.sent`, `lung.outcome` rows | 43 items a day: about 43 sent, 43 to 90 holds (retries redeliver), 43 outcomes | tiny |
| `fleet.*` | a handful a day | charters and registries change by hand |

**The number that matters is the READ of the whole outcome table.** `lung.outcomes` returns every finished message of the queue, ordered, with a subselect against the archive for each id, and there is no cursor argument (`lung.sql` section 6). At 300 outcomes a week the table has about 1,300 rows after a month and 15,600 after a year; at an estimated 700 bytes a row that is about 1 MB and 11 MB a read. If every tick of every host reads it, that is 21,600 reads a day: about 20 GB a day of server-to-VM transfer after a month and about 235 GB a day after a year, from the VM's egress and the database's alike, and a per-row subselect cost on the server. I did not measure either the per-read time or whether a tick reads it. This is the one place where today's design does not survive the move to a metered cloud database unchanged. Two cheap answers, to be chosen when it is measured (item 9 of section 7): a cursor argument (`lung.outcomes(q, after_msg_id)`, with the dispatcher's own fact "dependencies landed" kept in a small fold, `pool/pool-fold`'s idea) or the dependencies' own query (`lung.landed(q, ids)`). Either changes `lung.sql`, so each is an item that lands with its conformance law, and the dispatcher's reader of the rows (`PoolRowsRead`) changes with it: not a study's change.

Storage in Postgres is tiny: the queue holds a few hundred live rows; the archive grows by the outcome and original bodies, a few KB each, about 40 to 60 MB a year; `fleet.charter_history` a few rows a day at most. The mirror (3.4) is the only thing that keeps long history, and it is in ClickHouse. The Postgres tier is therefore chosen by CONNECTIONS (every worker verb is a connection through the pooler: 21,600 ticks x 2 calls a day, roughly 0.5 a second on average, bursting when five hosts tick together) and by the read volume above, not by size. I assert no connection limit of any tier: `VERIFY ON DAY ONE (V17)`: the pooler's client and pool limits and the project's connection limit, read from the project's settings, against five hosts plus the console.

**What I could not measure:** the real number of model calls per item (the one number that decides `calls`); the bytes per row after compression; whether a tick without headroom reads the queue; the per-read time of `lung.outcomes` at 1,000 and 10,000 rows (a day-one check: time `pool/lung-q outcomes pool` after loading a synthetic archive through the owner role into a THROWAWAY database); the peak concurrent running items; the console's read rate (nobody has built it).

## 7. Ordered items this implies, and what each deletes or replaces

Each is a small item in the pool's sense (about 150 lines of production code, one landing), spec first and unwired, then wiring behind a flag defaulting off (AGENTS.md "Features"). "Deletes" says what leaves with it; where nothing independent leaves, it says what it makes deletable and which later item deletes it.

1. **Day one, no code** (section 5): run the verification steps 1 to 9 against the two services and write the findings into this file's `VERIFY` list (replace each `Vn` by its result). *Deletes*: every assumption in this study that the day settles; nothing in code.
2. **`pool/sql/fleet.sql` and a check of it, unwired** (section 2.4): the `fleet` schema, `charter_append`, the append-only triggers; run by a new law suite (`pool/fleet-conformance.sh`, in the style of `pool/conformance.sh`, against a throwaway database: a stale version refused, a foreign project refused, an update or delete of history refused, the head follows the last entry). *Deletes*: nothing; it replaces, at the later wiring, a charter or mesh file edited by hand on a host (`mesh.json` identities, `host.json` `repo_url`, the per-host budget keys).
3. **`pool/sql/fleet-grants.sql`** (2.3): the new groups and the console's `authenticated` grants, and the law that no login holds a write grant on `fleet.*` and no API role holds anything in `lung` or `pgmq` (the L15 of `fleet`). *Deletes*: the hand-run grants the day-one step 4 uses.
4. **One host identity** (audit 7.4 and 2.3): the profile `id` is the login's role name without `h_`, checked at start (`LungSpec.QueueConn` already computes `h_<id>`); a pooler's `ROLE.PROJECTREF` login must not change what `lung.host()` returns. A small change to `lung.host()` (strip a `.PROJECTREF` suffix only if the day-one V7 shows it is needed) and a law. *Deletes*: the convention that makes `body.host` and the row's `host` agree; `LUNG_HOST=$(hostname -s)` in `pool/loop` if nothing else reads it (to check).
5. **The differential suites for the two copies of the tenant rule** (2.5, 3.5): a table of cases through `LungSpec.Tenant.allowed` and through the SQL (`authenticated` with claims) and the row policies; mutants that must be caught (a policy that omits the tenant; one that ignores the edge's direction; a view that takes the tenant from the request). *Deletes*: nothing; without it the two copies are an unproved boundary that decides (AGENTS.md "a boundary never decides").
6. **The telemetry wire contract** (audit plan items 2 to 3 and 6 to 9, already planned; this study adds only the `tenant`, `instance`, `profile`, `route_class` and `model` keys and the `event_id`): each emitter writes one typed JSON line to the operator's stream: `outcome` (with `queue`, `enqAtS`, `claimedAtS`, tokens, exactness: audit items 2 and 3), `tick` (item 6; `TickEvent` is landed), `run` (item 7), `calls` (a line per `usage` record: new), `scoreboard` (item 9). *Deletes*: the prose `dispatch:` lines' role as the only record (`loop.log` stays for people), and `scripts/scoreboard.sh`'s `grep`/`sed` parse of a line written for a reader (N7).
7. **The charter applier** (2.4): a program that claims `inbox_charters`, runs `Charter.decode` and `Charter.append` over the stored history, calls `fleet.charter_append`, and finishes with a typed outcome. Spec: the item's body and the applier's outcome as a decoder pair with a round trip; `Charter` is landed and is reused, not copied. *Deletes*: hand edits of a project's budget and goals; makes deletable the per-host budget keys (the dispatcher reads `Charter.mayFeed`, 0055 consequence 2).
8. **`pool/clickhouse/lung_fleet.sql`** (3.2, 3.3, 3.5) and its check: the DDL as one idempotent file; the row-policy list generated from `fleet.tenant`; a test that every table in the file has a policy (the query of day-one step 8). Beside it the day-one `ins_fleet` and `rd_<tenant>` creation as a generated script. *Deletes*: nothing.
9. **The mirror and the paged feed functions** (3.4): `lung.outcomes_after(q, msg_id, n)` and the sample function in `lung.sql`, each with a law in `pool/conformance.sh`, and `lung-mirror`, an adapter outside the core with its own conformance suite (a recorded fake of both ends). If the day-one timing of `lung.outcomes` shows the whole-table read is a cost, the same cursor function replaces the dispatcher's read (a separate wiring item in `PoolRowsRead`/`DispatchTick`). *Deletes*: when the dispatcher reads the cursor, the whole-table read of `lung.outcomes` (the function stays, for the operator tools).
10. **The sink adapter `lung-sink`, route A** (3.4): reads the stream, batches, inserts as `ins_fleet`, spools to a file on failure. Spec first: the batching rule and the spool bound as a function in `spec/` (the spool bound is a number that protects the host's disk, named in `docs/limits.md` with that harm; so is each TTL of 3.2, the harm being the service's disk and the bill). *Deletes*: nothing yet; once it runs, the per-host `loop.log` stops being the only copy of a tick's facts.
11. **The views' differential**: rows through `LungSpec.Metrics` and through `m_outcomes_hour`, `m_latency_hour`, `m_ticks_min`; includes the `SummingMergeTree` trap noted in 3.3 (the `max_` columns) and the cache-hit rule (rows that reported both numbers only: `Metrics.cacheHit`; the first view's plain sums differ and must be made to agree or labelled). *Deletes*: nothing; it keeps the dashboard and `Metrics` from disagreeing.
12. **Quiet ticks** (6): a function in `spec/` that says when a tick event is sent (changed, or a heartbeat per minute), with the theorem that a silent host stays detectable. *Replaces*: the per-tick line for a quiet host; cuts about 20,000 of the 25,000 rows a day.
13. **Point one host at the new database** (2.6): the migration by the order of 2.6 steps 2 to 7, one host and a canary first. Data only. *Deletes*, at the end of the soak: the old database server's role for the queue, `pool/dump`'s NAS target for the old host (repointed), and, in fleet-ops data, the old `queue.host`.
14. **The console's `console.*` views and the Worker's reads** (2.5): after `FleetView` is wired; the rows `FleetView` defines (`WorkerRow`, `AlertRow`, `ProjectRow`, `TrendPoint`) are the views' columns. *Replaces*: any console reading of a host's files or `loop.log` (none exists yet).
15. **The migration of identities and addresses** into `fleet.identity*` (mesh-wiring step 2 and Q1): the registry as a table instead of the `identities` array of `mesh.json`. Mesh-wiring recommended the file; this study recommends the table ONLY once a console edits identities (0055 consequence 5) and the owner confirms the answer to Q1. *Deletes*, with mesh-wiring step 10: the per-host registry file.

**Order and dependencies.** 1 first (it can change everything after it). 2 and 3 and 5 are spec and SQL with a throwaway database and do not need the cloud: they can start now. 4 needs the V7 finding. 6 follows the audit's plan and needs nothing here but the key list. 8 needs 6's keys. 9 and 10 need 8. 11 needs 8 and 9. 12 needs 10 measured. 13 needs 1, 2, 3, 4 and the law suite of day one; it does not need ClickHouse. 14 needs 2, 3, 5 and the wired `FleetView`. 15 last.

## 8. What I doubt, and could not check

- Every `Vn`: the whole of section 5 exists because none of them is known.
- That `Charter.parse` reads exactly the keys I copied into `fleet.charter_append` (`project`, `repoUrl`, `version`, `steward`, `budget.amountPico`, `budget.windowSeconds`): I read `parse` and `budgetOf`; I did not read `autonomyOf` or `goalOf` beyond their signatures, and the SQL stores the whole document unread by them.
- That `console.request_charter_edit` can call `lung.send` as `SECURITY DEFINER`: `lung.send` is granted to `lung_door`, and the function's owner must be allowed to execute it, which is true of the owner role, but `lung.host()` there is `session_user`, which is the console's pooled login, not a person: the item's `from` header names the API's login, so the person is in the body (`by`) and the audit row, not in `lung.sent.sender`. The queue's own record of "who sent" is therefore not the person: this is by design here and must be kept in mind when reading `lung.sent`.
- That the trigger-based append-only guard holds against the owner: the owner can disable a trigger. The guard stops every login but the owner; against the owner it is only a tripwire (the nightly `pool/dump` is the other half). A `REVOKE` for the owner is not available.
- The ClickHouse `ReplacingMergeTree` key for `outcomes` assumes `(queue, item, gen)` with `finished_db_s` is unique per outcome and that a retried insert carries the same `finished_db_s`: it does when the mirror reads it from `lung.outcome.at`; a sink-written row (route A) carries the sink's clock and could differ; the mirror's row is the authority and the sink's only an early copy. That interplay needs a decision: it is cheaper to have only the mirror write `outcomes`, and the sink write the other four tables.
- The estimate of 21,600 ticks a day assumes each host's loop never stops and never skips the start (it starts a `lung-serve` per 20 s even when the previous one still runs).
- The size estimates in section 6 (bytes per row, calls per item).
- That `lung.reap` runs at every `claim` and so also in the new project's first minute with an empty queue: it does nothing then.

What I ran: file reads and `grep` only, and two in-memory arithmetic lines in the sandbox for section 6's totals. No build, test, connection, worktree, temporary directory, virtual environment, cache or container was created, so there is nothing of mine to destroy; the one change is this file.
