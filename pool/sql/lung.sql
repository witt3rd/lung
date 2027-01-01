-- pool/sql/lung.sql: the lung layer over pgmq (design: data/lung-pool-pgmq-design/report.md section 3, Appendix A).
-- What pgmq lacks and this adds: idempotent send, claim-by-id, fenced renew, fenced finish, who-holds, outcome. The lease is pgmq's own
-- visibility timeout: nothing in here runs on a timer and nothing deletes. Policy (priority, aging, dependencies, keys, labels) is NOT here: it is `choose`, client side.
-- Requires: `create extension pgmq`. Idempotent to re-run (create or replace; tables if not exists). Grants: pool/sql/grants.sql.
create schema if not exists lung;
create table if not exists lung.sent    (q text, id text, sender text not null default session_user, at timestamptz not null default now(), primary key (q, id));        -- the id outlives the message
create table if not exists lung.hold    (q text, msg_id bigint, gen int, host text not null, at timestamptz not null default now(), primary key (q, msg_id, gen));       -- who held which delivery
create table if not exists lung.outcome (q text, msg_id bigint, gen int not null, host text not null, body jsonb not null, at timestamptz not null default now(), primary key (q, msg_id));
create index if not exists idx_outcome_q_at on lung.outcome (q, at desc);
create index if not exists idx_outcome_at on lung.outcome (at desc);
create table if not exists lung.project_stewards (project text primary key check (project <> ''), project_id uuid not null, steward text not null check (steward <> ''), active boolean not null default true, updated_at timestamptz not null default now());
create table if not exists lung.meta (id int primary key check (id = 1), schema_version int not null check (schema_version >= 1), updated_at timestamptz not null default now());
insert into lung.meta (id, schema_version) values (1, 1)
  on conflict (id) do update set schema_version = greatest(lung.meta.schema_version, excluded.schema_version),
    updated_at = case when excluded.schema_version > lung.meta.schema_version then now() else lung.meta.updated_at end;

-- the current schema version from lung.meta (monotonically upward)
create or replace function lung.schema_version() returns int language sql stable security definer set search_path = lung, pg_temp as $$ select schema_version from lung.meta where id = 1 $$;

-- the calling host: the LOGIN role (session_user, never a field the caller wrote), without its `h_` prefix
create or replace function lung.host() returns text language sql stable as $$ select regexp_replace(session_user::text, '^h_', '') $$;
create or replace function lung.qcheck(p_q text) returns void language plpgsql stable set search_path = pgmq, pg_temp as $$
begin
  if not exists (select 1 from pgmq.meta where queue_name = p_q) then raise exception 'lung: no such queue %', p_q using errcode = 'P0002'; end if;
end $$;

-- 1. send: once per id, ever (pending, leased or finished). Returns the msg_id, or null when the id was sent before.
-- Every project implicitly has a steward (`steward:<project>`, `StewardWakes.implicitSteward`): when sending to `pool` with `project` and no `reply_to`, attaches `reply_to = 'steward:' || project`.
create or replace function lung.send(p_q text, p_id text, p_body jsonb default '{}', p_delay int default 0) returns bigint
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare m bigint; v_body jsonb := p_body; v_project text; v_steward text; v_proj_id uuid;
begin
  perform lung.qcheck(p_q);
  if coalesce(p_id, '') = '' then raise exception 'lung: empty id'; end if;
  if jsonb_typeof(p_body) is distinct from 'object' then raise exception 'lung: the body is a JSON object'; end if;
  insert into lung.sent (q, id) values (p_q, p_id) on conflict do nothing;
  if not found then return null; end if;
  v_project := nullif(v_body->>'project', '');
  if p_q = 'pool' and v_project is not null and coalesce(v_body->>'reply_to', '') = '' then
    select ps.steward, ps.project_id into v_steward, v_proj_id from lung.project_stewards ps where ps.project = v_project and ps.active;
    if found then
      v_body := v_body || jsonb_build_object('reply_to', v_steward);
      if coalesce(v_body->>'project_id', '') = '' then v_body := v_body || jsonb_build_object('project_id', v_proj_id::text); end if;
    else
      v_body := v_body || jsonb_build_object('reply_to', 'steward:' || v_project);
    end if;
  end if;
  if p_q = 'pool' and v_body ? 'salvage' then
    if lung_worker.salvage_source(v_body || jsonb_build_object('id', p_id)) is null then
      raise exception 'lung: no current salvage authorization';
    end if;
  end if;
  select pgmq.send(p_q, v_body || jsonb_build_object('id', p_id), jsonb_build_object('from', lung.host()), greatest(coalesce(p_delay, 0), 0)) into m;
  return m;
end $$;

-- Helper: unconditionally enqueue a coalesced `outcomeWake` on `p_q` (or `inbox_<steward>` when an explicit legacy inbox exists) for `reply_to` or implicit `steward:<project>`.
create or replace function lung.enqueue_outcome_wake(p_q text, p_msg_row bigint, p_gen int, p_msg jsonb, p_outcome_kind text) returns void
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare v_project text; v_steward text; v_item_id text; v_proj_id text; v_target_q text; v_at_us bigint; v_pending boolean;
begin
  if p_q <> 'pool' then return; end if;
  if coalesce(p_msg->>'kind', '') in ('outcome_wake', 'timer_wake', 'ask_answered', 'wake_hint')
     or coalesce(p_msg->>'id', '') like 'outcome:steward:%' then
    return;
  end if;
  v_project := nullif(p_msg->>'project', '');
  v_steward := coalesce(nullif(p_msg->>'reply_to', ''), case when v_project is not null then 'steward:' || v_project else null end);
  if v_steward is null then return; end if;
  if v_steward !~ '^steward:' and exists (select 1 from pgmq.meta where queue_name = 'inbox_' || v_steward) then
    v_target_q := 'inbox_' || v_steward;
  else
    v_target_q := p_q;
  end if;
  -- Coalesce: skip if an unprocessed wake for this steward is already pending in target_q.
  execute format('select exists (select 1 from pgmq.%I where message->>''kind'' = ''outcome_wake'' and message->>''steward'' = $1)', 'q_' || v_target_q)
    into v_pending using v_steward;
  if v_pending then return; end if;
  v_item_id := coalesce(nullif(p_msg->>'id', ''), p_msg_row::text);
  v_proj_id := coalesce(nullif(p_msg->>'project_id', ''), v_project, '');
  v_at_us := (extract(epoch from clock_timestamp()) * 1000000)::bigint;
  perform lung.send(v_target_q, 'outcome:' || v_steward || ':' || v_item_id || ':' || p_msg_row::text || ':' || p_gen::text,
    jsonb_build_object('kind', 'outcome_wake', 'to', v_steward, 'steward', v_steward, 'project', coalesce(v_project, ''),
      'project_id', v_proj_id, 'item_id', v_item_id, 'gen', p_gen, 'outcome_kind', coalesce(nullif(p_outcome_kind, ''), 'unknown'),
      'at_us', v_at_us, 'deps', '[]'::jsonb, 'keys', '[]'::jsonb, 'class', 'impl', 'needs', '[]'::jsonb, 'retries', 1, 'priority', 1), 0);
end $$;

-- 2. claim: lease ONE message for p_lease seconds. p_id null: the head (an inbox, send order); else THAT item (the claimant's `choose` picked it).
-- Returns nothing when it is leased, delayed, absent or EXHAUSTED (delivered retries+1 times: nobody claims it; `reap`, called first, finishes it as a runFailed block). gen = the delivery number = the fencing token.
create or replace function lung.claim(p_q text, p_id text, p_lease int) returns table(msg_id bigint, gen int, body jsonb)
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare m pgmq.message_record; ex boolean; flt jsonb := case when p_id is null then '{}'::jsonb else jsonb_build_object('id', p_id) end;
  fixed_limit int; claimant text := lung.host();
  project_key text; project_slug text; ancestors uuid[]; leaf uuid; over_limit boolean;
begin
  perform lung.qcheck(p_q);
  if p_lease is null or p_lease < 1 then raise exception 'lung: lease is at least 1 second'; end if;
  perform lung.reap(p_q);   -- the pool heals itself: an item that lost every lease becomes a typed block before anything is read (see 8)
  if p_id is not null then   -- by id (the pool): an item already delivered retries+1 times is exhausted; the head claim (an inbox) has no retries
    execute format('select exists (select 1 from pgmq.%I where message @> $1 and message ? ''retries'' and read_ct > (message->>''retries'')::int)', 'q_' || p_q) into ex using flt;
    if ex then return; end if;
  end if;
  -- The fixed host row serializes competing sessions using the same login.
  -- Read occupancy in a separate statement AFTER the lock. Successful claims
  -- also update the locked row below (stale repeatable reads must retry).
  -- Inbox delivery is not worker admission. Unregistered and elastic logins
  -- do not represent a fixed host and receive no fixed-pool guarantee here.
  if p_q = 'pool' then
    select case when enabled and not draining and
      last_heartbeat_at >= clock_timestamp() - make_interval(secs => heartbeat_ttl_s)
      then max_slots else 0 end into fixed_limit
    from lung.capacity_pools where pool_id = claimant and kind = 'fixed' for update;
    if found and fixed_limit = 0 then return; end if;
  end if;
  -- pgmq.read changes visibility and delivery count. Roll back that change
  -- on refusal, including for head claims where the id isn't known in advance.
  begin
    select * into m from pgmq.read(p_q, p_lease, 1, flt);
    if m.msg_id is null then return; end if;
    -- Count distinct assigned messages, not deliveries. Expiry alone does not
    -- free a different job's slot. A redelivery replaces its own generation.
    if fixed_limit is not null and (select count(distinct h.msg_id) from lung.hold h
        where h.q = p_q and h.host = claimant and h.msg_id <> m.msg_id) >= fixed_limit then
      raise sqlstate 'LU001' using message = 'fixed host at capacity';
    end if;
    -- A project and every containing scope share their configured slots across
    -- hosts. Only the canonical pool carries project work, never reply inboxes.
    project_key := nullif(lower(m.message->>'project_id'), '');
    project_slug := nullif(m.message->>'project', '');
    if p_q = 'pool' and (project_key is not null or project_slug is not null)
       and to_regclass('lung.scopes') is not null then
      -- Freeze policy edits, not other claims. A snapshot predating a competing
      -- grant cannot be used for the occupancy read after waiting for its lock.
      if current_setting('transaction_isolation') <> 'read committed' then
        raise exception 'scoped pool claims require READ COMMITTED';
      end if;
      lock table lung.scopes, lung.scope_edges in share mode;
      if exists (select from lung.scopes where kind = 'project') then
        select s.scope_id into leaf from lung.scopes s where s.kind = 'project'
          and (project_key is null or s.project_id::text = project_key)
          and (project_slug is null or s.slug = project_slug);
        if leaf is null then raise sqlstate 'LU001' using message = 'unresolved project scope'; end if;
        with recursive chain(id) as (
          select leaf union select e.parent_scope_id from chain c join lung.scope_edges e
            on e.child_scope_id = c.id and e.edge_kind = 'contains'
        ) select array_agg(id) into ancestors from chain;
        -- Global lock order for overlapping DAGs. UNION (not path counts)
        -- handles diamonds and has no depth cutoff. Hold locks through commit.
        perform 1 from lung.scopes s where s.scope_id = any(ancestors) and s.slot_cap is not null
          order by s.scope_id for no key update;
        if exists (select from lung.scopes s where s.scope_id = any(ancestors) and s.status <> 'active') then
          raise sqlstate 'LU001' using message = 'inactive scope';
        end if;
        with recursive members(root, id) as (
          select s.scope_id, s.scope_id from lung.scopes s
            where s.scope_id = any(ancestors) and s.slot_cap is not null
          union select d.root, e.child_scope_id from members d join lung.scope_edges e
            on e.parent_scope_id = d.id and e.edge_kind = 'contains'
        ), occupied as (
          select d.root, count(distinct h.msg_id) as used
          from lung.hold h join pgmq.q_pool q on q.msg_id = h.msg_id
          join lung.scopes s on s.kind = 'project' and
            (s.project_id::text = lower(q.message->>'project_id') or s.slug = q.message->>'project')
          join members d on d.id = s.scope_id
          where h.q = p_q and h.msg_id <> m.msg_id group by d.root
        ) select exists (select from lung.scopes s left join occupied o on s.scope_id = o.root
            where s.scope_id = any(ancestors) and coalesce(o.used, 0) >= s.slot_cap) into over_limit;
        if over_limit then raise sqlstate 'LU001' using message = 'scope at capacity'; end if;
        -- Waiting on an ancestor must not hand out an already elapsed lease.
        if m.vt <= clock_timestamp() then raise sqlstate 'LU001' using message = 'claim elapsed'; end if;
      end if;
    end if;
    insert into lung.hold (q, msg_id, gen, host) values (p_q, m.msg_id, m.read_ct, claimant);
  exception when sqlstate 'LU001' then return;
  end;
  if to_regclass('lung.capacity_pools') is not null then
    update lung.capacity_pools set last_heartbeat_at = now(), updated_at = now() where pool_id = lung.host();
  end if;
  return query select m.msg_id, m.read_ct, m.message;
end $$;

-- 3. renew: push the lease out. Fenced twice: by the delivery number and by the holder; allowed after expiry while nobody has taken the item (the number is unchanged).
create or replace function lung.renew(p_q text, p_msg bigint, p_gen int, p_lease int) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare n int;
begin
  perform lung.qcheck(p_q);
  if p_lease is null or p_lease < 1 then raise exception 'lung: lease is at least 1 second'; end if;
  if not exists (select 1 from lung.hold h where h.q = p_q and h.msg_id = p_msg and h.gen = p_gen and h.host = lung.host()) then return false; end if;
  execute format('update pgmq.%I set vt = clock_timestamp() + make_interval(secs => $1) where msg_id = $2 and read_ct = $3', 'q_' || p_q) using p_lease, p_msg, p_gen;
  get diagnostics n = row_count;
  if n = 1 and to_regclass('lung.capacity_pools') is not null then
    update lung.capacity_pools set last_heartbeat_at = now(), updated_at = now() where pool_id = lung.host();
  end if;
  return n = 1;
end $$;

-- 4. finish: record the outcome, archive the message, and unconditionally enqueue a coalesced `outcomeWake` (`StewardWakes.outcomeWakeFor`).
-- Fenced like renew (a stale holder, or another host, is refused); a retry after a lost reply returns true again without re-waking.
create or replace function lung.finish(p_q text, p_msg bigint, p_gen int, p_outcome jsonb) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare n int; v_msg jsonb;
begin
  perform lung.qcheck(p_q);
  if jsonb_typeof(p_outcome) is distinct from 'object' then raise exception 'lung: the outcome is a JSON object'; end if;
  if exists (select 1 from lung.outcome o where o.q = p_q and o.msg_id = p_msg and o.gen = p_gen and o.host = lung.host()) then return true; end if;
  if not exists (select 1 from lung.hold h where h.q = p_q and h.msg_id = p_msg and h.gen = p_gen and h.host = lung.host()) then return false; end if;
  execute format('select message from pgmq.%I where msg_id = $1 and read_ct = $2 for update', 'q_' || p_q) into v_msg using p_msg, p_gen;
  get diagnostics n = row_count; if n <> 1 then return false; end if;
  insert into lung.outcome (q, msg_id, gen, host, body) values (p_q, p_msg, p_gen, lung.host(), p_outcome);
  delete from lung.hold where q = p_q and msg_id = p_msg;
  perform pgmq.archive(p_q, p_msg);
  perform lung.enqueue_outcome_wake(p_q, p_msg, p_gen, v_msg, coalesce(nullif(p_outcome->>'outcome', ''), 'unknown'));
  return true;
end $$;

-- 5. snapshot: every live message of the queue, who held its last delivery, whether it can be claimed now: what `choose` reads. Times are the DATABASE's clock (epoch seconds).
-- exhausted = claimable but delivered more than its `retries` times: derived, nothing is written, nothing moves.
create or replace function lung.snapshot(p_q text) returns table(msg_id bigint, gen int, visible boolean, exhausted boolean, host text, enq_at double precision, vt_at double precision, db_now double precision, body jsonb)
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  perform lung.qcheck(p_q);
  if to_regclass('lung.capacity_pools') is not null then
    update lung.capacity_pools set last_heartbeat_at = now(), updated_at = now() where pool_id = lung.host();
  end if;
  return query execute format('select q.msg_id, q.read_ct, q.vt <= clock_timestamp(), q.vt <= clock_timestamp() and q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int,
      h.host, extract(epoch from q.enqueued_at)::float8, extract(epoch from q.vt)::float8, extract(epoch from clock_timestamp())::float8, q.message
    from pgmq.%I q left join lung.hold h on h.q = %L and h.msg_id = q.msg_id and h.gen = q.read_ct order by q.msg_id', 'q_' || p_q, p_q);
end $$;

-- 6. outcomes: how every finished message of the queue ended (the facts `choose` reads for dependencies), with the item id the message carried, in msg_id order.
drop function if exists lung.outcomes(text);
create function lung.outcomes(p_q text) returns table(msg_id bigint, id text, gen int, host text, at double precision, body jsonb)
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  perform lung.qcheck(p_q);
  return query execute format('select o.msg_id, (select a.message->>''id'' from pgmq.%I a where a.msg_id = o.msg_id), o.gen, o.host, extract(epoch from o.at)::float8, o.body
    from lung.outcome o where o.q = %L order by o.msg_id', 'a_' || p_q, p_q);
end $$;

-- 6b. outcomes_recent: recent finished messages of the queue, filtered by time window and bounded by row limit,
-- using the (q, at desc) index so `fleet-view` never scans unbounded history.
drop function if exists lung.outcomes_recent(text, bigint, int);
create function lung.outcomes_recent(p_q text, p_window_secs bigint default 604800, p_limit int default 500)
returns table(msg_id bigint, id text, gen int, host text, at double precision, body jsonb)
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  perform lung.qcheck(p_q);
  if p_window_secs is not null then
    return query execute format(
      'select o.msg_id, (select a.message->>''id'' from pgmq.%I a where a.msg_id = o.msg_id), o.gen, o.host, extract(epoch from o.at)::float8, o.body
       from lung.outcome o
       where o.q = %L and o.at >= now() - make_interval(secs => $1::double precision)
       order by o.at desc
       limit $2',
      'a_' || p_q, p_q)
      using p_window_secs, p_limit;
  else
    return query execute format(
      'select o.msg_id, (select a.message->>''id'' from pgmq.%I a where a.msg_id = o.msg_id), o.gen, o.host, extract(epoch from o.at)::float8, o.body
       from lung.outcome o
       where o.q = %L
       order by o.at desc
       limit $1',
      'a_' || p_q, p_q)
      using p_limit;
  end if;
end $$;

-- 6c. today_summary: lightweight KPIs, active workers, Human vs. System boundary (needs_you vs self_healing), and per-project portfolio counts in Postgres.
drop function if exists lung.today_summary(text);
create function lung.today_summary(p_q text default 'pool') returns jsonb
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare
  v_in_flight jsonb := '[]'::jsonb;
  v_active int := 0;
  v_landed_24h bigint := 0;
  v_blocked_24h bigint := 0;
  v_spend_24h_pico text := '0';
  v_open_asks_count bigint := 0;
  v_open_asks jsonb := '[]'::jsonb;
  v_needs_you jsonb := '[]'::jsonb;
  v_needs_you_count bigint := 0;
  v_recent_blocks jsonb := '[]'::jsonb;
  v_self_healing jsonb := '[]'::jsonb;
  v_portfolio jsonb := '[]'::jsonb;
  v_has_lineage boolean := (to_regclass('lung.item_lineage') is not null);
  v_has_incidents boolean := (to_regclass('lung.incidents') is not null and to_regclass('lung.incident_occurrences') is not null);
  v_has_items boolean := (to_regclass('lung.items') is not null);
  v_has_item_deps boolean := (to_regclass('lung.item_deps') is not null);
  v_idle_paused int := 0;
  v_total_slots int := null;
  v_ready_unblocked bigint := 0;
  v_q_waiting_deps bigint := 0;
  v_waiting_deps bigint := 0;
  v_fleet_status text := 'Queue empty';
begin
  perform lung.qcheck(p_q);

  execute format(
    'select coalesce(jsonb_agg(jsonb_build_object(
        ''host'', h.host,
        ''item'', coalesce(nullif(q.message->>''id'', ''''), q.msg_id::text),
        ''age_seconds'', greatest(0, floor(extract(epoch from (clock_timestamp() - coalesce(h.at, q.enqueued_at))))::bigint)
      ) order by q.msg_id), ''[]''::jsonb)
     from pgmq.%I q
     join lung.hold h on h.q = %L and h.msg_id = q.msg_id and h.gen = q.read_ct
     where q.vt > clock_timestamp()',
    'q_' || p_q, p_q
  ) into v_in_flight;
  v_active := coalesce(jsonb_array_length(v_in_flight), 0);

  -- 24h KPIs: landed, unresolved blocks (excluding superseded/resolved items), and total spend.
  execute format(
    'with out_24h as (
       select
         o.msg_id,
         o.body,
         coalesce(nullif((select a.message->>''id'' from pgmq.%I a where a.msg_id = o.msg_id), ''''), o.msg_id::text) as item_id_txt
       from lung.outcome o
       where o.q = %L
         and o.at >= now() - interval ''24 hours''
     )
     select
       count(*) filter (where o.body->>''outcome'' = ''landed''),
       count(*) filter (
         where o.body->>''outcome'' in (''blocked'', ''needsClarification'') and coalesce(o.body->>''kind'', '''') <> ''steward''
           and not (
             $1 and exists (
               select 1 from lung.item_lineage il
               where il.supersedes_item_id::text = o.item_id_txt
                  or (il.item_id::text = o.item_id_txt and (il.resolved_by_item_id is not null or il.resolved_by_commit is not null))
             )
           )
           and not (
             $2 and exists (
               select 1 from lung.incident_occurrences io
               join lung.incidents inc on inc.incident_id = io.incident_id
               where ((io.q = %L and io.msg_id = o.msg_id) or io.item_id = o.item_id_txt)
                 and inc.status in (''investigating'', ''fix_queued'', ''resolved'')
             )
           )
       ),
       coalesce(sum(case when (o.body->>''spentPico'') ~ ''^[0-9]+$'' then (o.body->>''spentPico'')::numeric else 0 end), 0)::text
     from out_24h o',
    'a_' || p_q, p_q, p_q
  ) into v_landed_24h, v_blocked_24h, v_spend_24h_pico using v_has_lineage, v_has_incidents;

  if to_regclass('lung.asks') is not null then
    select count(*) into v_open_asks_count from lung.asks where status = 'open';
    select coalesce(jsonb_agg(row_obj), '[]'::jsonb)
    into v_open_asks
    from (
      select jsonb_build_object(
        'kind', 'ask',
        'id', ask_id::text,
        'title', question,
        'reason_code', reason_code,
        'priority_rank', priority_rank,
        'floored', floored
      ) as row_obj
      from lung.asks
      where status = 'open'
      order by priority_rank asc, ask_id asc
      limit 10
    ) sub;
  end if;

  -- Human vs. System boundary:
  -- needs_you: ONLY open lung.asks (including hard-cap escalations) and unresolved high-severity items
  -- explicitly requiring human judgment (needsClarification, floor-*, or non-transient escalated blocks
  -- not superseded/resolved in lung.item_lineage and not handled by an active/resolved incident).
  execute format(
    'with out_rows as (
       select
         o.msg_id,
         o.at,
         o.body,
         coalesce(nullif((select a.message->>''id'' from pgmq.%I a where a.msg_id = o.msg_id), ''''), o.msg_id::text) as item_id_txt
       from lung.outcome o
       where o.q = %L
         and o.body->>''outcome'' in (''blocked'', ''needsClarification'')
     ),
     unresolved_human_blocks as (
       select
         o.item_id_txt as id,
         split_part(coalesce(nullif(o.body->>''what'', ''''), o.body->>''intent'', ''''), E''\n'', 1) as title,
         coalesce(o.body->>''project'', '''') as project,
         floor(extract(epoch from o.at))::bigint as at,
         coalesce(nullif(o.body->>''kind'', ''''), nullif(o.body->>''outcome'', '''')) as block_kind
       from out_rows o
       where (
         o.body->>''outcome'' = ''needsClarification''
         or coalesce(o.body->>''kind'', '''') in (''missingInput'', ''protectedPath'', ''contradiction'', ''noAccess'', ''humanJudgment'')
       )
       and not (
         $1 and exists (
           select 1 from lung.item_lineage il
           where il.supersedes_item_id::text = o.item_id_txt
              or (il.item_id::text = o.item_id_txt and (il.resolved_by_item_id is not null or il.resolved_by_commit is not null))
         )
       )
       and not (
         $2 and exists (
           select 1 from lung.incident_occurrences io
           join lung.incidents inc on inc.incident_id = io.incident_id
           where ((io.q = %L and io.msg_id = o.msg_id) or io.item_id = o.item_id_txt)
             and inc.status in (''investigating'', ''fix_queued'', ''resolved'')
         )
       )
       order by o.at desc
       limit 10
     )
     select coalesce(jsonb_agg(jsonb_build_object(
       ''kind'', ''block'',
       ''id'', id,
       ''title'', title,
       ''project'', project,
       ''at'', at,
       ''block_kind'', block_kind
     )), ''[]''::jsonb)
     from unresolved_human_blocks',
    'a_' || p_q, p_q, p_q
  ) into v_recent_blocks using v_has_lineage, v_has_incidents;

  v_needs_you := v_open_asks;
  v_needs_you_count := v_open_asks_count;

  -- self_healing: calm summary of recent auto-remediations, retries that succeeded, and open/resolved lung.incidents.
  with sh_incidents as (
    select
      jsonb_build_object(
        'kind', 'incident',
        'incident_id', inc.incident_id::text,
        'pattern_key', inc.pattern_key,
        'title', inc.title,
        'status', inc.status,
        'occurrence_count', (select count(*)::bigint from lung.incident_occurrences io where io.incident_id = inc.incident_id),
        'fix_item_id', inc.fix_item_id::text,
        'resolved_by_commit', inc.resolved_by_commit,
        'at', floor(extract(epoch from coalesce(inc.resolved_at, inc.created_at)))::bigint
      ) as obj,
      coalesce(inc.resolved_at, inc.created_at) as sort_at
    from lung.incidents inc
    where v_has_incidents
    order by coalesce(inc.resolved_at, inc.created_at) desc
    limit 10
  ),
  sh_retries as (
    select
      jsonb_build_object(
        'kind', 'auto_remediation',
        'item_id', il.item_id::text,
        'item_slug', case when v_has_items then (select it.slug from lung.items it where it.item_id = il.item_id) else null end,
        'item_title', case when v_has_items then (select it.title from lung.items it where it.item_id = il.item_id) else null end,
        'supersedes_item_id', il.supersedes_item_id::text,
        'supersedes_item_slug', case when v_has_items and il.supersedes_item_id is not null then (select it.slug from lung.items it where it.item_id = il.supersedes_item_id) else null end,
        'supersedes_item_title', case when v_has_items and il.supersedes_item_id is not null then (select it.title from lung.items it where it.item_id = il.supersedes_item_id) else null end,
        'resolved_by_item_id', il.resolved_by_item_id::text,
        'resolved_by_commit', il.resolved_by_commit,
        'remediation_note', il.remediation_note,
        'status', case when v_has_items then coalesce((select it.status from lung.items it where it.item_id = il.item_id), 'remediated') else 'remediated' end,
        'at', floor(extract(epoch from il.created_at))::bigint
      ) as obj,
      il.created_at as sort_at
    from lung.item_lineage il
    where v_has_lineage
    order by il.created_at desc
    limit 10
  ),
  sh_all as (
    select obj, sort_at from sh_incidents
    union all
    select obj, sort_at from sh_retries
    order by sort_at desc
    limit 10
  )
  select coalesce(jsonb_agg(obj), '[]'::jsonb) into v_self_healing from sh_all;

  execute format(
    'with live as (
       select
         coalesce(q.message->>''project'', '''') as project,
         case
           when q.vt <= clock_timestamp() and q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int then ''blocked''
           when q.vt <= clock_timestamp() then ''ready''
           when h.host is not null then ''claimed''
           else ''held''
         end as st
       from pgmq.%I q
       left join lung.hold h on h.q = %L and h.msg_id = q.msg_id and h.gen = q.read_ct
     ),
     fin as (
       select
         coalesce(o.body->>''project'', '''') as project,
         o.body->>''outcome'' as outcome,
         case when (o.body->>''spentPico'') ~ ''^[0-9]+$'' then (o.body->>''spentPico'')::numeric else 0 end as spent
       from lung.outcome o
       where o.q = %L and o.at >= now() - interval ''24 hours''
     ),
     projs as (
       select project from live where project <> ''''
       union
       select project from fin where project <> ''''
     )
     select coalesce(jsonb_agg(jsonb_build_object(
       ''key'', p.project,
       ''row'', jsonb_build_object(
         ''project'', p.project,
         ''ready'', (select count(*) from live l where l.project = p.project and l.st = ''ready''),
         ''held'', (select count(*) from live l where l.project = p.project and l.st = ''held''),
         ''blocked'', (select count(*) from live l where l.project = p.project and l.st = ''blocked'') + (select count(*) from fin f where f.project = p.project and f.outcome in (''blocked'', ''needsClarification'')),
         ''running'', (select count(*) from live l where l.project = p.project and l.st = ''claimed''),
         ''spent_pico'', coalesce((select sum(f.spent) from fin f where f.project = p.project), 0)::text,
         ''budget_pico'', null,
         ''alerts'', 0
       )
     ) order by p.project), ''[]''::jsonb)
     from projs p',
    'q_' || p_q, p_q, p_q
  ) into v_portfolio;

  execute format(
    'select
       count(*) filter (
         where q.vt <= clock_timestamp()
           and not (q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int)
           and jsonb_array_length(coalesce(q.message->''deps'', ''[]''::jsonb)) = 0
       ),
       count(*) filter (
         where q.vt <= clock_timestamp()
           and not (q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int)
           and jsonb_array_length(coalesce(q.message->''deps'', ''[]''::jsonb)) > 0
       )
     from pgmq.%I q',
    'q_' || p_q
  ) into v_ready_unblocked, v_q_waiting_deps;
  v_waiting_deps := coalesce(v_q_waiting_deps, 0);

  if v_has_items and v_has_item_deps then
    select v_waiting_deps + count(*)::bigint into v_waiting_deps
    from lung.items it
    where it.status in ('ready', 'queued')
      and exists (
        select 1 from lung.item_deps d
        join lung.items dep on dep.item_id = d.depends_on_item_id
        where d.item_id = it.item_id and dep.status <> 'landed'
      );
  end if;

  if v_active > 0 then
    v_fleet_status := 'Running';
  elsif v_idle_paused > 0 then
    v_fleet_status := 'Hosts paused';
  elsif v_waiting_deps > 0 and coalesce(v_ready_unblocked, 0) = 0 then
    v_fleet_status := 'Blocked on dependencies';
  else
    v_fleet_status := 'Queue empty';
  end if;

  return jsonb_build_object(
    'active', v_active,
    'idle_paused', v_idle_paused,
    'total_slots', v_total_slots,
    'fleet_status', v_fleet_status,
    'in_flight', v_in_flight,
    'landed_24h', v_landed_24h,
    'blocked_24h', v_blocked_24h,
    'spend_24h_pico', v_spend_24h_pico,
    'open_asks_count', v_open_asks_count,
    'open_asks', v_open_asks,
    'needs_you_count', v_needs_you_count,
    'needs_you', v_needs_you,
    'recent_blocks', v_recent_blocks,
    'self_healing', v_self_healing,
    'portfolio', v_portfolio
  );
end $$;

-- 6d. items_page: paginated, filtered queue + outcome items directly in Postgres using (q, at desc) index, enriched with lineage metadata.
drop function if exists lung.items_page(text, int, int, text, text, text);
create function lung.items_page(
  p_q text default 'pool',
  p_limit int default 20,
  p_offset int default 0,
  p_status text default null,
  p_q_filter text default null,
  p_project text default null
) returns jsonb
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare
  v_limit int := greatest(coalesce(p_limit, 20), 0);
  v_offset int := greatest(coalesce(p_offset, 0), 0);
  v_status text := nullif(lower(trim(coalesce(p_status, ''))), '');
  v_q text := nullif(lower(trim(coalesce(p_q_filter, ''))), '');
  v_proj text := nullif(trim(coalesce(p_project, '')), '');
  v_items jsonb := '[]'::jsonb;
  v_total bigint := 0;
  v_want_live boolean;
  v_want_out boolean;
  v_has_lineage boolean := (to_regclass('lung.item_lineage') is not null);
  v_has_incidents boolean := (to_regclass('lung.incidents') is not null and to_regclass('lung.incident_occurrences') is not null);
begin
  perform lung.qcheck(p_q);
  v_want_live := v_status is null or v_status in ('ready', 'held', 'claimed', 'blocked');
  v_want_out  := v_status is null or v_status in ('landed', 'blocked', 'cancelled');

  execute format(
    'with out_all as (
       select
         o.msg_id as msg_id,
         coalesce(nullif((select a.message->>''id'' from pgmq.%I a where a.msg_id = o.msg_id), ''''), o.msg_id::text) as id,
         coalesce(o.body->>''project'', '''') as project,
         coalesce(
           nullif((select a.message->>''title'' from pgmq.%I a where a.msg_id = o.msg_id), ''''),
           split_part(coalesce(nullif(o.body->>''what'', ''''), nullif(o.body->>''intent'', ''''), (select a.message->>''intent'' from pgmq.%I a where a.msg_id = o.msg_id), ''''), E''\n'', 1)
         ) as title,
         coalesce(
           nullif((select a.message->>''intent'' from pgmq.%I a where a.msg_id = o.msg_id), ''''),
           nullif(o.body->>''intent'', '''')
         ) as prompt,
         case
           when o.body->>''outcome'' = ''landed'' then ''landed''
           when o.body->>''outcome'' = ''cancelled'' then ''cancelled''
           else ''blocked''
         end as state,
         0 as priority,
         ''''::text as class,
         null::text as holder,
         ''[]''::jsonb as deps,
         case
           when o.body->>''outcome'' in (''landed'', ''cancelled'') then null
           else coalesce(nullif(o.body->>''kind'', ''''), nullif(o.body->>''outcome'', ''''))
         end as block_kind,
         floor(extract(epoch from o.at))::bigint as at,
         case when (o.body->>''spentPico'') ~ ''^[0-9]+$'' then (o.body->>''spentPico'')::text else null end as spent_pico,
         case when (o.body->>''wallS'') ~ ''^[0-9]+$'' then (o.body->>''wallS'')::bigint else null end as wall_seconds,
         case when o.body->>''outcome'' = ''landed'' then nullif(o.body->>''landedSha'', '''') else null end as landed_sha
       from lung.outcome o
       where o.q = %L
     ),
     live_raw as (
       select
         null::bigint as msg_id,
         coalesce(nullif(q.message->>''id'', ''''), q.msg_id::text) as id,
         coalesce(q.message->>''project'', '''') as project,
         coalesce(nullif(q.message->>''title'', ''''), split_part(coalesce(q.message->>''intent'', ''''), E''\n'', 1)) as title,
         nullif(q.message->>''intent'', '''') as prompt,
         (q.vt <= clock_timestamp()) as visible,
         (q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int) as exhausted,
         (h.host is not null) as has_holder,
         case when (q.message->>''priority'') ~ ''^[0-9]+$'' then (q.message->>''priority'')::int else 0 end as priority,
         coalesce(q.message->>''class'', '''') as class,
         case when q.vt > clock_timestamp() then h.host else null end as holder,
         coalesce(q.message->''deps'', ''[]''::jsonb) as deps,
         floor(extract(epoch from case when q.vt <= clock_timestamp() then (case when q.read_ct = 0 then q.enqueued_at else q.vt end) else q.enqueued_at end))::bigint as at
       from pgmq.%I q
       left join lung.hold h on h.q = %L and h.msg_id = q.msg_id and h.gen = q.read_ct
       where $1
     ),
     live_rows as (
       select
         lr.msg_id,
         lr.id,
         lr.project,
         lr.title,
         lr.prompt,
         case
           when lr.visible and lr.exhausted then ''blocked''
           when not lr.visible and lr.has_holder then ''claimed''
           when exists (
             select 1 from jsonb_array_elements_text(lr.deps) d(dep_id)
             join out_all oa on oa.id = d.dep_id
             where oa.state in (''blocked'', ''cancelled'')
           ) then ''blocked''
           when not lr.visible then ''held''
           when exists (
             select 1 from jsonb_array_elements_text(lr.deps) d(dep_id)
             where not exists (
               select 1 from out_all oa where oa.id = d.dep_id and oa.state = ''landed''
             )
           ) then ''held''
           else ''ready''
         end as state,
         lr.priority,
         lr.class,
         lr.holder,
         lr.deps,
         case
           when lr.visible and lr.exhausted then ''lost''
           when (not (lr.visible and lr.exhausted)) and not (not lr.visible and lr.has_holder) and exists (
             select 1 from jsonb_array_elements_text(lr.deps) d(dep_id)
             join out_all oa on oa.id = d.dep_id
             where oa.state in (''blocked'', ''cancelled'')
           ) then ''depFailed''
           else null
         end as block_kind,
         lr.at,
         null::text as spent_pico,
         null::bigint as wall_seconds,
         null::text as landed_sha
       from live_raw lr
       where not (
         $8 and exists (
           select 1 from lung.item_lineage il
           where il.supersedes_item_id::text = lr.id
              or (il.item_id::text = lr.id and (il.resolved_by_item_id is not null or il.resolved_by_commit is not null))
         )
       )
     ),
     out_rows as (
       select * from out_all oa
       where $2
         and ($3::text is null or oa.state = $3)
         and ($5::text is null or oa.project = $5)
       order by oa.at desc
     ),
     combined as (
       select * from live_rows
       where ($3::text is null or state = $3)
         and ($5::text is null or project = $5)
       union all
       select * from out_rows
     ),
     filtered as (
       select * from combined
       where $4::text is null
          or strpos(lower(id || '' '' || title || '' '' || project || '' '' || class), $4) > 0
     ),
     counted as (
       select count(*)::bigint as total from filtered
     ),
     paged as (
       select
         f.*,
         case when $8 then (
           select il.supersedes_item_id::text from lung.item_lineage il
           where il.item_id::text = f.id and il.supersedes_item_id is not null
           order by il.created_at desc limit 1
         ) else null end as supersedes_item_id,
         case when $8 then coalesce(
           (select il.resolved_by_item_id::text from lung.item_lineage il
            where il.item_id::text = f.id and il.resolved_by_item_id is not null
            order by il.created_at desc limit 1),
           (select il.item_id::text from lung.item_lineage il
            where il.supersedes_item_id::text = f.id
            order by il.created_at desc limit 1)
         ) else null end as resolved_by_item_id,
         case when $8 then (
           select il.resolved_by_commit from lung.item_lineage il
           where (il.item_id::text = f.id or il.supersedes_item_id::text = f.id)
             and il.resolved_by_commit is not null
           order by il.created_at desc limit 1
         ) else null end as resolved_by_commit,
         case when $9 then (
           select io.incident_id::text from lung.incident_occurrences io
           where (f.msg_id is not null and io.q = %L and io.msg_id = f.msg_id)
              or io.item_id = f.id
           order by io.created_at desc limit 1
         ) else null end as incident_id
       from filtered f
       order by f.at desc, f.id asc
       limit $6 offset $7
     )
     select
       (select total from counted),
       coalesce((select jsonb_agg(jsonb_build_object(
         ''key'', p.id,
         ''row'', jsonb_build_object(
           ''id'', p.id,
           ''project'', p.project,
           ''title'', p.title,
           ''prompt'', p.prompt,
           ''state'', p.state,
           ''priority'', p.priority,
           ''class'', p.class,
           ''holder'', p.holder,
           ''deps'', p.deps,
           ''block_kind'', p.block_kind,
           ''at'', p.at,
           ''spent_pico'', p.spent_pico,
           ''wall_seconds'', p.wall_seconds,
           ''landed_sha'', p.landed_sha,
           ''supersedes_item_id'', p.supersedes_item_id,
           ''resolved_by_item_id'', p.resolved_by_item_id,
           ''resolved_by_commit'', p.resolved_by_commit,
           ''incident_id'', p.incident_id
         )
       )) from paged p), ''[]''::jsonb)',
    'a_' || p_q, 'a_' || p_q, 'a_' || p_q, 'a_' || p_q, p_q, 'q_' || p_q, p_q, p_q
  ) into v_total, v_items using v_want_live, v_want_out, v_status, v_q, v_proj, v_limit, v_offset, v_has_lineage, v_has_incidents;

  return jsonb_build_object(
    'items', coalesce(v_items, '[]'::jsonb),
    'total', coalesce(v_total, 0),
    'limit', v_limit,
    'offset', v_offset
  );
end $$;

-- 6e. goals_overview: top-down "Why" projection for all goals (ordered by priority ASC, slug ASC),
-- including nested initiatives (status counts + summary list), typed OKR key_results, landed/remaining/blocked item split,
-- and resource allocation (active workers, queued items, 24h & 7d spend).
-- Links live workers, pending queue items, and 7d outcomes to a goal via:
--   1. lung.items -> lung.initiatives -> lung.goals, OR
--   2. message->>'goal' = g.slug, OR
--   3. message->>'initiative' = i.slug (resolved to i.goal_id).
-- Unlinked items roll up into the 'unassigned' goal (when present) so active workers across all goals match the fleet's active worker count.
drop function if exists lung.goals_overview(text);
create function lung.goals_overview(p_q text default 'pool') returns jsonb
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare
  v_goals jsonb := '[]'::jsonb;
  v_has_goals boolean := (to_regclass('lung.goals') is not null);
  v_has_initiatives boolean := (to_regclass('lung.initiatives') is not null);
  v_has_items boolean := (to_regclass('lung.items') is not null);
  v_has_krs boolean := (to_regclass('lung.key_results') is not null);
begin
  perform lung.qcheck(p_q);
  if not v_has_goals then
    return jsonb_build_object('goals', '[]'::jsonb);
  end if;

  execute format(
    'with goal_rows as (
       select g.goal_id, g.project_id, g.slug, g.title, g.metric, g.horizon, g.priority
       from lung.goals g
       order by g.priority asc, g.slug asc
     ),
     unassigned_goal as (
       select gr.goal_id
       from goal_rows gr
       where gr.slug = ''unassigned''
       order by gr.priority asc
       limit 1
     ),
     ini_rows as (
       select i.initiative_id, i.goal_id, i.slug, i.title, i.status, i.next_step, i.waiting_on_kind, i.waiting_ask_id, i.priority
       from lung.initiatives i
       where $1
     ),
     kr_rows as (
       select kr.kr_id, kr.goal_id, kr.metric_key, kr.label, kr.comparator, kr.target, kr.current, kr.unit, kr.status, kr.priority
       from lung.key_results kr
       where $3
     ),
     goal_items as (
       select i.goal_id, it.initiative_id, it.item_id, it.slug as item_slug, it.status as item_status
       from lung.items it
       join lung.initiatives i on i.initiative_id = it.initiative_id
       where $1 and $2
     ),
     ini_counts as (
       select
         gi.initiative_id,
         count(*)::bigint as total_cnt,
         count(*) filter (where gi.item_status = ''ready'')::bigint as ready_cnt,
         count(*) filter (where gi.item_status = ''queued'')::bigint as queued_cnt,
         count(*) filter (where gi.item_status = ''claimed'')::bigint as claimed_cnt,
         count(*) filter (where gi.item_status = ''blocked'')::bigint as blocked_cnt,
         count(*) filter (where gi.item_status = ''landed'')::bigint as landed_cnt,
         count(*) filter (where gi.item_status = ''cancelled'')::bigint as cancelled_cnt,
         count(*) filter (where gi.item_status in (''draft'', ''ready'', ''queued'', ''claimed''))::bigint as remaining_cnt
       from goal_items gi
       group by gi.initiative_id
     ),
     live_msgs as (
       select
         q.msg_id,
         coalesce(nullif(q.message->>''id'', ''''), q.msg_id::text) as msg_key,
         nullif(q.message->>''goal'', '''') as msg_goal,
         nullif(q.message->>''initiative'', '''') as msg_ini,
         (h.host is not null and q.vt > clock_timestamp()) as is_active,
         (q.vt <= clock_timestamp() and not (q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int)) as is_pending,
         (q.vt <= clock_timestamp() and q.message ? ''retries'' and q.read_ct > (q.message->>''retries'')::int) as is_exhausted
       from pgmq.%I q
       left join lung.hold h on h.q = %L and h.msg_id = q.msg_id and h.gen = q.read_ct
     ),
     live_matched as (
       select
         lm.msg_id,
         lm.msg_key,
         lm.is_active,
         lm.is_pending,
         lm.is_exhausted,
         coalesce(
           (select gi.goal_id from goal_items gi where lm.msg_key = gi.item_id::text or lm.msg_key = gi.item_slug limit 1),
           (select gr.goal_id from goal_rows gr where lm.msg_goal is not null and gr.slug = lm.msg_goal limit 1),
           (select ir.goal_id from ini_rows ir where lm.msg_ini is not null and ir.slug = lm.msg_ini limit 1),
           (select ug.goal_id from unassigned_goal ug)
         ) as goal_id
       from live_msgs lm
     ),
      -- Materialize so archive JSON keys are extracted once per outcome before the correlated goal_items lookup, not once per item.
     out_7d as materialized (
       select
         o.msg_id,
         o.at,
         coalesce(nullif(a.message->>''id'', ''''), o.msg_id::text) as msg_key,
         nullif(a.message->>''goal'', '''') as msg_goal,
         nullif(a.message->>''initiative'', '''') as msg_ini,
         coalesce(o.body->>''outcome'', '''') as outcome_kind,
         case when (o.body->>''spentPico'') ~ ''^[0-9]+$'' then (o.body->>''spentPico'')::numeric else 0 end as spent
       from lung.outcome o
       left join pgmq.%I a on a.msg_id = o.msg_id
       where o.q = %L
         and o.at >= now() - interval ''7 days''
     ),
     out_matched as (
       select
         o.msg_id,
         o.at,
         o.outcome_kind,
         o.spent,
         coalesce(
           (select gi.goal_id from goal_items gi where o.msg_key = gi.item_id::text or o.msg_key = gi.item_slug limit 1),
           (select gr.goal_id from goal_rows gr where o.msg_goal is not null and gr.slug = o.msg_goal limit 1),
           (select ir.goal_id from ini_rows ir where o.msg_ini is not null and ir.slug = o.msg_ini limit 1),
           (select ug.goal_id from unassigned_goal ug)
         ) as goal_id
       from out_7d o
     )
     select coalesce(jsonb_agg(jsonb_build_object(
       ''goal_id'', gr.goal_id::text,
       ''project_id'', gr.project_id::text,
       ''slug'', gr.slug,
       ''title'', gr.title,
       ''metric'', gr.metric,
       ''horizon'', gr.horizon,
       ''priority'', gr.priority,
       ''key_results'', coalesce((
         select jsonb_agg(jsonb_build_object(
           ''kr_id'', kr.kr_id::text,
           ''metric_key'', kr.metric_key,
           ''label'', kr.label,
           ''comparator'', kr.comparator,
           ''target'', kr.target,
           ''current'', kr.current,
           ''unit'', kr.unit,
           ''status'', kr.status,
           ''priority'', kr.priority
         ) order by kr.priority asc, kr.metric_key asc)
         from kr_rows kr
         where kr.goal_id = gr.goal_id
       ), ''[]''::jsonb),
       ''items_split'', jsonb_build_object(
         ''landed'', (select count(*)::bigint from goal_items gi where gi.goal_id = gr.goal_id and gi.item_status = ''landed''),
         ''running'', (
           select count(*)::bigint from goal_items gi
           where gi.goal_id = gr.goal_id
             and (gi.item_status = ''claimed'' or exists (
               select 1 from live_msgs lm
               where lm.is_active and (lm.msg_key = gi.item_id::text or lm.msg_key = gi.item_slug)
             ))
         ),
         ''left'', (
           select count(*)::bigint from goal_items gi
           where gi.goal_id = gr.goal_id
             and gi.item_status in (''draft'', ''ready'', ''queued'')
             and not exists (
               select 1 from live_msgs lm
               where lm.is_active and (lm.msg_key = gi.item_id::text or lm.msg_key = gi.item_slug)
             )
         ),
         ''remaining'', (select count(*)::bigint from goal_items gi where gi.goal_id = gr.goal_id and gi.item_status in (''draft'', ''ready'', ''queued'', ''claimed'')),
         ''blocked'', (select count(*)::bigint from goal_items gi where gi.goal_id = gr.goal_id and gi.item_status = ''blocked'')
       ),
       ''initiatives'', jsonb_build_object(
         ''total'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id),
         ''by_status'', jsonb_build_object(
           ''proposed'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''proposed''),
           ''active'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''active''),
           ''waiting_decision'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''waiting_decision''),
           ''blocked'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''blocked''),
           ''paused'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''paused''),
           ''completed'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''completed''),
           ''abandoned'', (select count(*)::bigint from ini_rows ir where ir.goal_id = gr.goal_id and ir.status = ''abandoned'')
         ),
         ''items'', coalesce((
           select jsonb_agg(jsonb_build_object(
             ''initiative_id'', ir.initiative_id::text,
             ''slug'', ir.slug,
             ''title'', ir.title,
             ''status'', ir.status,
             ''next_step'', (
               case
                 when ir.status in (''completed'', ''abandoned'', ''paused'') then ''none''
                 when ir.status = ''waiting_decision'' then ''wait_for_ask''
                 when ir.status = ''blocked'' then
                   case ir.waiting_on_kind
                     when ''ask'' then ''wait_for_ask''
                     when ''upstream_project'' then ''wait_for_upstream''
                     else ''plan_items''
                   end
                 when ir.waiting_on_kind = ''ask'' or exists (
                   select 1 from lung.asks a where a.ask_id = ir.waiting_ask_id and a.status = ''open''
                 ) then ''wait_for_ask''
                 when ir.waiting_on_kind = ''upstream_project'' then ''wait_for_upstream''
                 when coalesce(ic.total_cnt, 0) = 0 then ''plan_items''
                 when coalesce(ic.ready_cnt, 0) > 0 or coalesce(ic.queued_cnt, 0) > 0 then ''dispatch_ready''
                 when coalesce(ic.claimed_cnt, 0) > 0 then ''verify_outcome''
                 when coalesce(ic.blocked_cnt, 0) > 0 then ''plan_items''
                 when (coalesce(ic.landed_cnt, 0) + coalesce(ic.cancelled_cnt, 0)) = coalesce(ic.total_cnt, 0) then
                   case when ir.next_step = ''close'' then ''close'' else ''plan_items'' end
                 else coalesce(nullif(ir.next_step, ''''), ''plan_items'')
               end
             ),
             ''items_split'', jsonb_build_object(
               ''landed'', coalesce(ic.landed_cnt, 0),
               ''running'', (
                 select count(*)::bigint from goal_items gi
                 where gi.initiative_id = ir.initiative_id
                   and (gi.item_status = ''claimed'' or exists (
                     select 1 from live_msgs lm
                     where lm.is_active and (lm.msg_key = gi.item_id::text or lm.msg_key = gi.item_slug)
                   ))
               ),
               ''left'', (
                 select count(*)::bigint from goal_items gi
                 where gi.initiative_id = ir.initiative_id
                   and gi.item_status in (''draft'', ''ready'', ''queued'')
                   and not exists (
                     select 1 from live_msgs lm
                     where lm.is_active and (lm.msg_key = gi.item_id::text or lm.msg_key = gi.item_slug)
                   )
               ),
               ''remaining'', coalesce(ic.remaining_cnt, 0),
               ''blocked'', coalesce(ic.blocked_cnt, 0)
             ),
             ''priority'', ir.priority
           ) order by ir.priority asc, ir.slug asc)
           from ini_rows ir
           left join ini_counts ic on ic.initiative_id = ir.initiative_id
           where ir.goal_id = gr.goal_id
         ), ''[]''::jsonb)
       ),
       ''allocation'', jsonb_build_object(
         ''active_workers'', (
           select count(distinct lm.msg_id)::bigint
           from live_matched lm
           where lm.is_active and lm.goal_id = gr.goal_id
         ),
         ''queued_items'', (
           (select count(*)::bigint from goal_items gi where gi.goal_id = gr.goal_id and gi.item_status in (''ready'', ''queued''))
           + (
             select count(distinct lm.msg_id)::bigint
             from live_matched lm
             where lm.is_pending
               and lm.goal_id = gr.goal_id
               and not exists (
                 select 1 from goal_items gi
                 where gi.goal_id = gr.goal_id
                   and gi.item_status in (''ready'', ''queued'')
                   and (lm.msg_key = gi.item_id::text or lm.msg_key = gi.item_slug)
               )
           )
         ),
         ''spend_24h_pico'', coalesce((
           select sum(om.spent)
           from out_matched om
           where om.at >= now() - interval ''24 hours''
             and om.goal_id = gr.goal_id
         ), 0)::text,
         ''spend_7d_pico'', coalesce((
           select sum(om.spent)
           from out_matched om
           where om.goal_id = gr.goal_id
         ), 0)::text
       )
     ) order by gr.priority asc, gr.slug asc), ''[]''::jsonb)
     from goal_rows gr',
    'q_' || p_q, p_q, 'a_' || p_q, p_q
  ) into v_goals using v_has_initiatives, v_has_items, v_has_krs;

  return jsonb_build_object('goals', coalesce(v_goals, '[]'::jsonb));
end $$;


-- 7. original: the body an item was sent with, read from the queue's archive by the message id of its outcome (null when there is none). A resubmission sends it again.
create or replace function lung.original(p_q text, p_msg bigint) returns jsonb
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare b jsonb;
begin
  perform lung.qcheck(p_q);
  execute format('select a.message - ''id'' from pgmq.%I a where a.msg_id = $1', 'a_' || p_q) into b using p_msg;
  return b;
end $$;

-- 8. reap: finish, as a typed block, every item that lost its lease on every delivery (the worker died each time). Such an item is `exhausted` (the definition of `snapshot`: claimable but
-- delivered more than its `retries` times, so its lease is not live) and would otherwise sit there with no outcome, unseen by `lung-queue blocks` and never run again. One outcome is written (its `cause` is `leaseLapsed` with the delivery count and the last holder: `RunFailedCause`, producer P3), the
-- shape `finish` writes (kind runFailed, the infrastructure kind that `--requeue` resubmits once), host = the last holder, and the message is archived. Fenced: `for update skip locked` means two
-- reapers at once never take the same row, and the outcome's primary key refuses a second. Returns how many were reaped; idempotent, and a scan that finds none writes nothing. `claim` calls it first.
create or replace function lung.reap(p_q text) returns int
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare r record; n int := 0;
begin
  perform lung.qcheck(p_q);
  for r in execute format('select msg_id, read_ct, message from pgmq.%I where vt <= clock_timestamp() and message ? ''retries'' and read_ct > (message->>''retries'')::int order by msg_id for update skip locked', 'q_' || p_q) loop
    insert into lung.outcome (q, msg_id, gen, host, body)
      values (p_q, r.msg_id, r.read_ct, coalesce((select h.host from lung.hold h where h.q = p_q and h.msg_id = r.msg_id and h.gen = r.read_ct), lung.host()),
              jsonb_build_object('outcome', 'blocked', 'kind', 'runFailed', 'what', 'the item lost its lease on every delivery (the worker died)', 'rounds', 0, 'calls', 0,
                                 -- the typed cause (`LungSpec.RunFailedCause`, `leaseLapsed`): the row's own delivery count and last holder (null when none was recorded), never words
                                 'cause', jsonb_build_object('cause', 'leaseLapsed', 'deliveries', r.read_ct,
                                   'holder', (select h.host from lung.hold h where h.q = p_q and h.msg_id = r.msg_id and h.gen = r.read_ct), 'retryOf', null)))
      on conflict do nothing;
    if found then
      perform lung.enqueue_outcome_wake(p_q, r.msg_id, r.read_ct, r.message, 'blocked');
    end if;
    delete from lung.hold where q = p_q and msg_id = r.msg_id;
    perform pgmq.archive(p_q, r.msg_id);
    n := n + 1;
  end loop;
  return n;
end $$;

-- ADMIN (lung_admin only: the captain, the chief): withdraw an item, force a lease back, open and close an inbox. A forced release is the one administrative verb of the lease.
create or replace function lung.cancel(p_q text, p_id text) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare m bigint; g int;
begin
  perform lung.qcheck(p_q);
  execute format('select msg_id, read_ct from pgmq.%I where message @> jsonb_build_object(''id'', $1::text) for update', 'q_' || p_q) into m, g using p_id;
  if m is null then return false; end if;
  insert into lung.outcome (q, msg_id, gen, host, body) values (p_q, m, g, lung.host(), '{"outcome":"cancelled"}');
  delete from lung.hold where q = p_q and msg_id = m;
  perform pgmq.archive(p_q, m); return true;
end $$;
create or replace function lung.release(p_q text, p_msg bigint) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  perform lung.qcheck(p_q);
  return exists (select 1 from pgmq.set_vt(p_q, p_msg, 0));
end $$;
create or replace function lung.open_queue(p_q text) returns void
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  if p_q !~ '^(pool|steer|inbox_[a-z0-9_]{1,40})$' then raise exception 'lung: queue names are pool, steer, inbox_<instance>'; end if;
  if not exists (select 1 from pgmq.meta where queue_name = p_q) then perform pgmq.create(p_q); end if;
end $$;
create or replace function lung.close_queue(p_q text) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare n bigint;
begin
  if p_q !~ '^inbox_[a-z0-9_]{1,40}$' then raise exception 'lung: only an inbox is closed'; end if;
  perform lung.qcheck(p_q);
  execute format('select count(*) from pgmq.%I', 'q_' || p_q) into n;
  if n > 0 then return false; end if;   -- an inbox with a message in it is not closed: the instance finishes reading first
  return pgmq.drop_queue(p_q);
end $$;
create or replace function lung.register_steward(p_project text, p_project_id uuid, p_steward text) returns void
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  if coalesce(p_project, '') = '' then raise exception 'lung: empty project'; end if;
  if coalesce(p_steward, '') = '' then raise exception 'lung: empty steward'; end if;
  insert into lung.project_stewards (project, project_id, steward, active, updated_at)
    values (p_project, p_project_id, p_steward, true, now())
    on conflict (project) do update set project_id = excluded.project_id, steward = excluded.steward, active = true, updated_at = now();
end $$;
create or replace function lung.unregister_steward(p_project text) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare n int;
begin
  update lung.project_stewards set active = false, updated_at = now() where project = p_project and active;
  get diagnostics n = row_count; return n > 0;
end $$;


-- 0017_capacity_pools: unified fixed + elastic capacity model (decision 0084, LungSpec.Capacity)

create table if not exists lung.capacity_pools (
  pool_id           text primary key,
  kind              text not null check (kind in ('fixed', 'elastic')),
  labels            text[] not null default '{}'::text[],
  min_slots         int not null default 0 check (min_slots >= 0),
  max_slots         int not null check (max_slots >= 0 and max_slots >= min_slots),
  enabled           boolean not null default true,
  draining          boolean not null default false,
  heartbeat_ttl_s   int not null default 180 check (heartbeat_ttl_s > 0),
  last_heartbeat_at timestamptz,
  updated_at        timestamptz not null default now()
);

-- Seed fixed/elastic pools from any existing host_profiles rows when host_profiles is present.
do $$
begin
  if to_regclass('lung.host_profiles') is not null then
    insert into lung.capacity_pools (pool_id, kind, labels, min_slots, max_slots, enabled, draining, last_heartbeat_at)
    select
      hp.host_id,
      case when 'cloud' = any(hp.labels) then 'elastic' else 'fixed' end,
      coalesce(hp.labels, '{}'::text[]),
      0,
      greatest(1, coalesce((hp.limits->>'slots')::int, (hp.limits->>'lanes')::int, 1)),
      true,
      false,
      now()
    from lung.host_profiles hp
    on conflict (pool_id) do nothing;
  end if;
end $$;

-- Single unified capacity projection implementing LungSpec.Capacity.effectiveDispatchBudget:
--   min(chainRemaining(scope -> ... -> root), fleetAvailable(fixed + elastic pools matching required_labels))
create or replace function lung.capacity_projection(
  p_project_id uuid default null,
  p_q text default 'pool',
  p_required_labels text[] default '{}'::text[]
) returns jsonb
language plpgsql stable security definer set search_path = lung, pgmq, pg_temp as $$
declare
  v_scope_id uuid;
  v_has_q boolean := (p_q is not null and p_q <> '' and to_regclass('pgmq.q_' || p_q) is not null);
  v_has_hold boolean := (to_regclass('lung.hold') is not null);
  v_fleet_gross int := 0;
  v_chain_cap int := null;
  v_active int := 0;
  v_effective int := 0;
  v_pools jsonb := '[]'::jsonb;
begin
  -- 1. Resolve target scope for p_project_id (if given and lung.scopes exists)
  if p_project_id is not null and to_regclass('lung.scopes') is not null then
    select s.scope_id into v_scope_id
    from lung.scopes s
    where s.project_id = p_project_id
    order by s.created_at asc
    limit 1;
  end if;

  -- 2. Compute gross available pool capacity across fixed (heartbeat fresh & not draining) + elastic (enabled)
  with combined_pools as (
    select pool_id, kind, labels, min_slots, max_slots, enabled, draining, heartbeat_ttl_s, last_heartbeat_at
    from lung.capacity_pools
    union all
    select
      hp.host_id as pool_id,
      case when 'cloud' = any(hp.labels) then 'elastic' else 'fixed' end as kind,
      coalesce(hp.labels, '{}'::text[]) as labels,
      0 as min_slots,
      greatest(1, coalesce((hp.limits->>'slots')::int, (hp.limits->>'lanes')::int, 1)) as max_slots,
      true as enabled,
      false as draining,
      180 as heartbeat_ttl_s,
      now() as last_heartbeat_at
    from lung.host_profiles hp
    where not exists (select 1 from lung.capacity_pools)
  ),
  pool_eval as (
    select
      cp.pool_id,
      cp.kind,
      cp.labels,
      cp.min_slots,
      cp.max_slots,
      cp.enabled,
      cp.draining,
      case
        when cp.kind = 'fixed' then
          (cp.last_heartbeat_at is not null and cp.last_heartbeat_at >= now() - make_interval(secs => cp.heartbeat_ttl_s))
        else true
      end as heartbeat_fresh,
      case
        when not cp.enabled then 0
        when cp.kind = 'fixed' then
          case
            when not cp.draining
             and cp.last_heartbeat_at is not null
             and cp.last_heartbeat_at >= now() - make_interval(secs => cp.heartbeat_ttl_s)
            then cp.max_slots
            else 0
          end
        when cp.kind = 'elastic' then cp.max_slots
        else 0
      end as gross_slots
    from combined_pools cp
    where cp.labels @> coalesce(p_required_labels, '{}'::text[])
  )
  select
    coalesce(sum(gross_slots)::int, 0),
    coalesce(jsonb_agg(jsonb_build_object(
      'pool_id', pool_id,
      'kind', kind,
      'labels', labels,
      'max_slots', max_slots,
      'enabled', enabled,
      'draining', draining,
      'heartbeat_fresh', heartbeat_fresh,
      'gross_slots', gross_slots
    ) order by kind, pool_id), '[]'::jsonb)
  into v_fleet_gross, v_pools
  from pool_eval;

  -- 3. Compute monotonic Scope-DAG cap across [target scope, parent, ..., root]
  if v_scope_id is not null then
    with recursive anc(scope_id, depth) as (
      select v_scope_id, 0
      union
      select e.parent_scope_id, a.depth + 1
      from anc a
      join lung.scope_edges e on e.child_scope_id = a.scope_id and e.edge_kind = 'contains'
      where a.depth < 16
    )
    select
      case
        when bool_or(s.status <> 'active') then 0
        else min(coalesce(s.slot_cap, v_fleet_gross))::int
      end
    into v_chain_cap
    from anc a
    join lung.scopes s on s.scope_id = a.scope_id;
  end if;

  -- 4. Count live active worker slots (excluding steward wakes)
  if v_has_q and v_has_hold then
    execute format(
      'select count(distinct h.msg_id)::int
         from lung.hold h
         join pgmq.%I q on q.msg_id = h.msg_id
        where h.q = $1
          and q.vt > clock_timestamp()
          and coalesce(q.message->>''kind'', '''') not in (''outcome_wake'',''timer_wake'',''wake_hint'',''blocked_digest_wake'')
          and coalesce(q.message->>''to'', '''') not like ''steward:%%''',
      'q_' || p_q
    ) into v_active using p_q;
  end if;

  -- 5. Effective gross slot ceiling = min(chain_cap, fleet_gross) (or fleet_gross if no scope cap exists)
  v_effective := case
    when v_chain_cap is null then v_fleet_gross
    else least(v_chain_cap, v_fleet_gross)
  end;

  return jsonb_build_object(
    'free_slots', v_effective,
    'fleet_gross_slots', v_fleet_gross,
    'scope_chain_cap', v_chain_cap,
    'active_slots', v_active,
    'available_slots', greatest(0, v_effective - v_active),
    'pools', v_pools
  );
end $$;

-- 0048_reject_item_deps_cycles: structurally reject 2+ node dependency cycles on lung.item_deps at the DB boundary
create or replace function lung.reject_item_deps_cycle()
returns trigger
language plpgsql security definer set search_path = lung, pg_temp as $$
begin
  if new.item_id = new.depends_on_item_id then
    raise exception 'lung.item_deps: self-dependency cycle detected (% -> %)', new.item_id, new.depends_on_item_id
      using errcode = '23514';
  end if;

  if exists (
    with recursive anc(item_id) as (
      select new.depends_on_item_id
      union
      select d.depends_on_item_id
      from lung.item_deps d
      join anc a on a.item_id = d.item_id
    )
    select 1 from anc where item_id = new.item_id limit 1
  ) then
    raise exception 'lung.item_deps: dependency cycle detected (% -> %)', new.item_id, new.depends_on_item_id
      using errcode = '23514';
  end if;

  return new;
end $$;

do $$
begin
  if to_regclass('lung.item_deps') is not null then
    drop trigger if exists trg_reject_item_deps_cycle on lung.item_deps;
    create trigger trg_reject_item_deps_cycle
      before insert or update on lung.item_deps
      for each row execute function lung.reject_item_deps_cycle();
  end if;
end $$;
