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

-- the calling host: the LOGIN role (session_user, never a field the caller wrote), without its `h_` prefix
create or replace function lung.host() returns text language sql stable as $$ select regexp_replace(session_user::text, '^h_', '') $$;
create or replace function lung.qcheck(p_q text) returns void language plpgsql stable set search_path = pgmq, pg_temp as $$
begin
  if not exists (select 1 from pgmq.meta where queue_name = p_q) then raise exception 'lung: no such queue %', p_q using errcode = 'P0002'; end if;
end $$;

-- 1. send: once per id, ever (pending, leased or finished). Returns the msg_id, or null when the id was sent before.
-- When sending to `pool` for a project with an active registered steward (`lung.project_stewards`), attaches `reply_to` (and `project_id` if absent) per `StewardWakes.attachSteward`.
create or replace function lung.send(p_q text, p_id text, p_body jsonb default '{}', p_delay int default 0) returns bigint
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare m bigint; v_body jsonb := p_body; v_steward text; v_proj_id uuid;
begin
  perform lung.qcheck(p_q);
  if coalesce(p_id, '') = '' then raise exception 'lung: empty id'; end if;
  if jsonb_typeof(p_body) is distinct from 'object' then raise exception 'lung: the body is a JSON object'; end if;
  insert into lung.sent (q, id) values (p_q, p_id) on conflict do nothing;
  if not found then return null; end if;
  if p_q = 'pool' and v_body ? 'project' and coalesce(v_body->>'reply_to', '') = '' then
    select ps.steward, ps.project_id into v_steward, v_proj_id from lung.project_stewards ps where ps.project = v_body->>'project' and ps.active;
    if found then
      v_body := v_body || jsonb_build_object('reply_to', v_steward);
      if coalesce(v_body->>'project_id', '') = '' then v_body := v_body || jsonb_build_object('project_id', v_proj_id::text); end if;
    end if;
  end if;
  select pgmq.send(p_q, v_body || jsonb_build_object('id', p_id), jsonb_build_object('from', lung.host()), greatest(coalesce(p_delay, 0), 0)) into m;
  return m;
end $$;

-- 2. claim: lease ONE message for p_lease seconds. p_id null: the head (an inbox, send order); else THAT item (the claimant's `choose` picked it).
-- Returns nothing when it is leased, delayed, absent or EXHAUSTED (delivered retries+1 times: nobody claims it; `reap`, called first, finishes it as a runFailed block). gen = the delivery number = the fencing token.
create or replace function lung.claim(p_q text, p_id text, p_lease int) returns table(msg_id bigint, gen int, body jsonb)
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare m pgmq.message_record; ex boolean; flt jsonb := case when p_id is null then '{}'::jsonb else jsonb_build_object('id', p_id) end;
begin
  perform lung.qcheck(p_q);
  if p_lease is null or p_lease < 1 then raise exception 'lung: lease is at least 1 second'; end if;
  perform lung.reap(p_q);   -- the pool heals itself: an item that lost every lease becomes a typed block before anything is read (see 8)
  if p_id is not null then   -- by id (the pool): an item already delivered retries+1 times is exhausted; the head claim (an inbox) has no retries
    execute format('select exists (select 1 from pgmq.%I where message @> $1 and message ? ''retries'' and read_ct > (message->>''retries'')::int)', 'q_' || p_q) into ex using flt;
    if ex then return; end if;
  end if;
  select * into m from pgmq.read(p_q, p_lease, 1, flt);
  if m.msg_id is null then return; end if;
  insert into lung.hold (q, msg_id, gen, host) values (p_q, m.msg_id, m.read_ct, lung.host());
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
  get diagnostics n = row_count; return n = 1;
end $$;

-- 4. finish: record the outcome, archive the message, and enqueue an `outcomeWake` to `reply_to` when present (`StewardWakes.outcomeReply`).
-- Fenced like renew (a stale holder, or another host, is refused); a retry after a lost reply returns true again without re-waking.
create or replace function lung.finish(p_q text, p_msg bigint, p_gen int, p_outcome jsonb) returns boolean
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
declare n int; v_msg jsonb; v_steward text; v_item_id text; v_proj_id text; v_inbox text; v_at_us bigint;
begin
  perform lung.qcheck(p_q);
  if jsonb_typeof(p_outcome) is distinct from 'object' then raise exception 'lung: the outcome is a JSON object'; end if;
  if exists (select 1 from lung.outcome o where o.q = p_q and o.msg_id = p_msg and o.gen = p_gen and o.host = lung.host()) then return true; end if;
  if not exists (select 1 from lung.hold h where h.q = p_q and h.msg_id = p_msg and h.gen = p_gen and h.host = lung.host()) then return false; end if;
  execute format('select message from pgmq.%I where msg_id = $1 and read_ct = $2 for update', 'q_' || p_q) into v_msg using p_msg, p_gen;
  get diagnostics n = row_count; if n <> 1 then return false; end if;
  insert into lung.outcome (q, msg_id, gen, host, body) values (p_q, p_msg, p_gen, lung.host(), p_outcome);
  perform pgmq.archive(p_q, p_msg);
  v_steward := nullif(v_msg->>'reply_to', '');
  if v_steward is not null then
    v_inbox := 'inbox_' || v_steward;
    if exists (select 1 from pgmq.meta where queue_name = v_inbox) then
      v_item_id := coalesce(nullif(v_msg->>'id', ''), p_msg::text);
      v_proj_id := coalesce(nullif(v_msg->>'project_id', ''), nullif(v_msg->>'project', ''), '');
      v_at_us := (extract(epoch from clock_timestamp()) * 1000000)::bigint;
      perform lung.send(v_inbox, 'outcome:' || v_steward || ':' || v_item_id || ':' || p_gen::text,
        jsonb_build_object('kind', 'outcome_wake', 'steward', v_steward, 'project_id', v_proj_id,
          'item_id', v_item_id, 'gen', p_gen, 'outcome_kind', coalesce(nullif(p_outcome->>'outcome', ''), 'unknown'), 'at_us', v_at_us), 0);
    end if;
  end if;
  return true;
end $$;

-- 5. snapshot: every live message of the queue, who held its last delivery, whether it can be claimed now: what `choose` reads. Times are the DATABASE's clock (epoch seconds).
-- exhausted = claimable but delivered more than its `retries` times: derived, nothing is written, nothing moves.
create or replace function lung.snapshot(p_q text) returns table(msg_id bigint, gen int, visible boolean, exhausted boolean, host text, enq_at double precision, vt_at double precision, db_now double precision, body jsonb)
language plpgsql security definer set search_path = lung, pgmq, pg_temp as $$
begin
  perform lung.qcheck(p_q);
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
declare r record; n int := 0; v_steward text; v_item_id text; v_proj_id text; v_inbox text; v_at_us bigint;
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
      v_steward := nullif(r.message->>'reply_to', '');
      if v_steward is not null then
        v_inbox := 'inbox_' || v_steward;
        if exists (select 1 from pgmq.meta where queue_name = v_inbox) then
          v_item_id := coalesce(nullif(r.message->>'id', ''), r.msg_id::text);
          v_proj_id := coalesce(nullif(r.message->>'project_id', ''), nullif(r.message->>'project', ''), '');
          v_at_us := (extract(epoch from clock_timestamp()) * 1000000)::bigint;
          perform lung.send(v_inbox, 'outcome:' || v_steward || ':' || v_item_id || ':' || r.read_ct::text,
            jsonb_build_object('kind', 'outcome_wake', 'steward', v_steward, 'project_id', v_proj_id,
              'item_id', v_item_id, 'gen', r.read_ct, 'outcome_kind', 'blocked', 'at_us', v_at_us), 0);
        end if;
      end if;
    end if;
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
