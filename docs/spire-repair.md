# Spire repair: lung as the repair agent of a red `main` (pilot)

When `main` of janus-infra/spire-venue goes red, the Spire watchdog (host et) posts the red evidence as ONE pool item; the claim loop on host x (it holds the janus work key `github-janus`, node, the PG bundle) takes it, makes the smallest fix, verifies it with the venue's fast checks and lands it with the venue's own `scripts/land-spire/land`. The spire-caretaker (a pi session) steps in only if no green fix has landed in 15 minutes. Every repair is one row (`pool/task --status ID`): what failed, calls, seconds, outcome, landed sha; the human fix, if the caretaker had to step in, is added by hand.

## Producer (et, watchdog)
`pool/redmain-send COMMIT TESTS LOGFILE` (`-` = stdin): the item id is `redmain-<COMMIT>`, so a re-run posts nothing (exit 0, "already sent"). It carries the brief `pool/redmain-brief.md` with the failing tests and the last 20000 bytes of the log as full text. Connection: `LUNG_POOL_HOST, LUNG_POOL_PORT, LUNG_POOL_DB (or the host profile's `queue`) and LUNG_POOL_USER=h_et PGPASSWORD=$LUNGPOOL_ET_PASSWORD` (Doppler fleet/dev_work). The queue is the existing `pool` (the claim reads only it; `lung.open_queue` allows `pool|steer|inbox_*`); the item says `needs: [spire]`, so only a host whose profile labels include `spire` takes it, and `keys: [repo:spire-venue:main]` serialises repairs.

**Owner statement (roger Postgres; nothing here is run by the lane).** `h_et` exists but is a member of `lung_host` (a worker: it may claim, renew, finish). Make it producer-only, as the owner or admin of the pool:

    psql -h <pool host> -p <pool port> -d <pool database> -U <pool owner> -v role=h_et -f pool/sql/producer-role.sql
    -- which is: revoke lung_host from h_et; grant lung_door to h_et;   (idempotent; creates the role if absent, then set its password to LUNGPOOL_ET_PASSWORD)
## Consumer (x): the host profile (`~/.lung/host.json`)
Per-project keys read by `pool/repo-cache` and `lung-work` (a project without them behaves as before):

| key | meaning |
|---|---|
| `labels` | add `spire` |
| `repo_urls.<project>` | the clone url of this project, overriding the profile's `repo_url` template (`git@host:org/{name}.git`, required: no default); `git@github.com:janus-infra/spire-venue.git` goes through the host's `insteadOf` to the `github-janus` alias |
| `landers.<project>` | the lander command run in the worktree (default `scripts/land-direct`): `scripts/land-spire/land` |
| `prep.<project>` | only for what this host alone needs: a shell command run in the worktree, outside the jail, before the agent, after the repository's own `.land/land.d/prepare` (preferred home of `npm ci` and the like: `docs/pool-hosts.md`) |
| `tools.<project>` | directories put on PATH of the run and bound read-only in the jail (the jail hides HOME): node 22.23.4 (`mise`; the system node is below the venue engine); `ro.<project>`: other read-only paths |

The fast check of a repository (`LAND_GATES_CMD` of its `scripts/land.conf`, `scripts/land-spire/checks.sh "$LAND_BASE_REF"`) reads `merge-base..HEAD`, not the working tree, and names `$LAND_BASE_REF`; `scripts/task` therefore runs it through `scripts/verify-committed BASE CMD` (a scratch clone with the tree committed on the worktree's base, `LAND_BASE_REF=BASE`), in the jail as the agent's loop and outside it as the verdict. In the jail HOME is hidden and the network is off: PG-lane tests skip there (checks.sh says so) and run in the harness's check, which has the real HOME (`~/.cache/spire-pg-bundle`, built once by `scripts/land-spire/pg-bundle.sh` from the venue's own image; no Postgres on PATH is needed).
