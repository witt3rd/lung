-- pool/sql/producer-role.sql: make a host's login role PRODUCER-ONLY (send, nothing else). Run by the pool's owner or admin (the janus-runtime-caretaker), never by a producer:
--   psql -h <pool host> -p <pool port> -d <pool database> -U <pool owner> -v role=h_et -f pool/sql/producer-role.sql
-- A role that does not exist is created with a login and NO password (set it: alter role h_et password '...'; the value is Doppler's LUNGPOOL_ET_PASSWORD). An existing role is moved out of
-- the host group (a host may claim, renew and finish: that is a worker) into the door group (lung.send only: the interface grants.sql gives it).
\if :{?host_grp} \else \set host_grp lung_host \endif
\if :{?door_grp} \else \set door_grp lung_door \endif
select format('create role %I login', :'role') where not exists (select 1 from pg_roles where rolname = :'role') \gexec
select format('revoke %I from %I', :'host_grp', :'role') where pg_has_role(:'role', :'host_grp', 'member') \gexec
grant :"door_grp" to :"role";
