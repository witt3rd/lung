-- pool/sql/grants.sql: who may call what. Run after lung.sql, by the admin. The functions are SECURITY DEFINER; nothing else is granted:
-- a host role cannot read lung's tables, cannot touch pgmq's, cannot call the admin functions. Group names are overridable (psql -v host_grp=... -v door_grp=... -v admin_grp=... -v view_grp=...).
\if :{?host_grp}  \else \set host_grp  lung_host  \endif
\if :{?door_grp}  \else \set door_grp  lung_door  \endif
\if :{?admin_grp} \else \set admin_grp lung_admin \endif
\if :{?view_grp}  \else \set view_grp  lung_view  \endif
select format('create role %I nologin', g) from (values (:'host_grp'), (:'door_grp'), (:'admin_grp'), (:'view_grp')) v(g) where not exists (select 1 from pg_roles where rolname = g) \gexec
revoke all on schema lung from public;
revoke all on all tables in schema lung from public;
revoke all on all functions in schema lung from public;
grant usage on schema lung to :"host_grp", :"door_grp", :"admin_grp", :"view_grp";
-- the eight: a host's whole interface (original is read only by `lung-queue blocks --requeue`)
grant execute on function lung.send(text, text, jsonb, int), lung.claim(text, text, int), lung.renew(text, bigint, int, int),
                          lung.finish(text, bigint, int, jsonb), lung.snapshot(text), lung.outcomes(text), lung.outcomes_recent(text, bigint, int), lung.today_summary(text), lung.items_page(text, int, int, text, text, text), lung.goals_overview(text), lung.original(text, bigint), lung.reap(text), lung.schema_version() to :"host_grp";
-- Only on stores with the private salvage migration; no table grant.
select format('grant execute on function lung.stage_patch(jsonb,uuid,text,text), lung.read_patch(jsonb,text) to %I', :'host_grp')
where to_regprocedure('lung.read_patch(jsonb,text)') is not null \gexec
-- producers (the enqueuer, timers, the door): send and schema_version only
grant execute on function lung.send(text, text, jsonb, int), lung.schema_version() to :"door_grp";
-- the captain and the chief: everything, including withdrawing, forcing a lease back and opening or closing an inbox
grant execute on all functions in schema lung to :"admin_grp";
revoke execute on function lung.host(), lung.qcheck(text) from :"host_grp", :"door_grp";
-- dashboards: read-only tables and schema_version()
grant select on all tables in schema lung to :"view_grp";
grant execute on function lung.schema_version() to :"view_grp";
