# Pool hosts: a share of the machine, enforced by the kernel

Any host takes any item for any project, side by side, as long as its **slice has headroom**. There is no count of items per host and no weight: the number running is whatever fits.

**The share.** The pool runs in one systemd slice per host, `lung-pool.slice`. Its `CPUQuota` (100% is one core) and `MemoryMax` are the host's share of the machine: together the workers can never take more, however many run, and never starve what else the box does. Raise the quota to give the pool more of the box; with it very high the pool saturates it. The slice also has a low `CPUWeight` and `IOWeight` (20, the default is 100): the quota caps the pool, the weight makes it yield to everything else on the box whenever the CPU is scarce, which is how it plays nicely while the machines are shared.

**Headroom.** Each tick `lung-serve` reads the slice's own CPU pressure (the share of the last 10 s that a task of the slice waited for a CPU, because of its quota or because the box is busy) and its memory use against its limit. Above `pressureCeil` (permille, default 250) or `memCeil` (permille, default 750) in the host profile it skips the tick and writes nothing; another host takes the item. Free disk and free memory floors stay (`diskFloorGB`, `memFloorGB`): they guard a full disk and an exhausted box, not the work.

**Reserve.** The ceilings read what the slice uses NOW, and a validation (a Lean build and the whole Tier 1) peaks near 5 GB some minutes after it starts, so claims admitted in the same minute each see an empty slice and peak together (systemd-oomd killed a 6 GB slice's whole loop twice in one morning, 2026-11-18). The optional host-profile key `claim_reserve_gb` (GiB, absent = off, the guard exactly as above) is the memory one claim needs at its peak: the host claims only if the slice's `memory.max` minus the larger of its current use and (the run records of this host that are not dead x the reserve) is at least the reserve, so one more peak still fits (`LungSpec.DispatchHostRead.reserveOk`; a slice with no limit is not measured). A slice of 6 with one item running refuses a reserve of 5; an idle one admits it.

**A host** is `~/.lung/host.json` (id, labels, model, `usd_cap`; the optional ceilings above), the pinned agent binary, `~/.lung/mesh.json` and a clone of lung at `~/src/witt3rd/lung`. Its loop is `pool/loop`, one claim per 20 s, each running to the end in the background.

```
# the share (runtime: set it again after a reboot, until fleet-ops declares it)
systemctl --user start lung-pool.slice
systemctl --user set-property --runtime lung-pool.slice CPUQuota=<share% x cores> MemoryMax=<G>G MemoryHigh=<0.9 x G>G CPUWeight=20 IOWeight=20
# the loop, in the slice
systemd-run --user --unit=lung-pool-loop --slice=lung-pool.slice --collect ~/src/witt3rd/lung/pool/loop
```

**The queue's address is host data.** `~/.lung/host.json` carries `"queue": {"host": "...", "port": N, "db": "..."}`; the role is `h_<id>` from the profile's `id`. `lung-serve`, `lung-dispatch` and `lung-queue` build the connection from it (`LungSpec.QueueConn`), and `LUNG_POOL_HOST`, `LUNG_POOL_PORT`, `LUNG_POOL_DB`, `LUNG_POOL_USER` in the environment take precedence when set. A host, port or database in neither is refused, naming the key (`queue.host`, ...): there is no default address, so any operator runs their own queue by writing their own profile. `lung-dispatch` and `lung-queue` read the profile at `$LUNG_HOST_PROFILE` (default `$LUNG_HOME/host.json`). The **password** is not host data: it stays the operator's secret store, a port (`pool/loop` hands it to the program from Doppler as `PGPASSWORD`, or the program reads `PGPASSFILE`, default `$LUNG_HOME/pool.pgpass`); nothing in the repository names it.

**A managed queue: the role and TLS.** Two optional keys under `queue`: `user` is the FULL role name, verbatim and never rewritten (a managed pooler may want `ROLE.PROJECTREF`, a suffix the profile's `id` cannot give); precedence is `LUNG_POOL_USER`, then `queue.user`, then `h_<id>`. `sslmode` is one of the libpq modes (`disable`, `allow`, `prefer`, `require`, `verify-ca`, `verify-full`); precedence is `PGSSLMODE`, then `queue.sslmode`, and any other value is refused, naming the key (`queue.sslmode`, or `PGSSLMODE`). The chosen mode is passed to every `psql` as `PGSSLMODE`; with neither set nothing is passed and libpq's default applies, as before.

Stop taking new work: `touch ~/.lung/pgmq/pool.off` (running items finish). Stop everything: `systemctl --user stop lung-pool-loop` (the workers are in its cgroup and stop; their leases lapse and other hosts take the items).

| host | cores | RAM | share | CPUQuota | MemoryMax |
|---|---|---|---|---|---|
| x | 22 | 62 GB | 40% | 880% | 24G |
| chef | 20 | 62 GB | 25% | 500% | 15G |
| et | 16 | 62 GB | 25% | 400% | 15G |
| mcfeely | 20 | 31 GB | 20% | 400% | 6G |
| roger | 32 | 62 GB | 10% | 320% | 6G |

These are the shares while the boxes are shared with other work; they move up as work moves here.

**Not durable yet.** The slice's properties are runtime (they go at a reboot) and the loop is a transient unit; both are set by hand on each host today. They belong in fleet-ops (a `lung-pool.slice` drop-in and a `lung-pool-loop.service` per host, with the share above as host data), applied by the captain from roger.

**One fleet, projects of several owners (`repo_urls`).** The host profile's `repo_url` is one template (`git@host:owner/{name}.git`) and serves one owner. The optional `repo_urls` is an object from project name to a FULL clone URL (`"repo_urls": {"proj": "git@host:other-org/proj.git"}`): a project with an entry is cloned from it verbatim (it is data, never rewritten), any other project from the template, and a project with neither is refused with a message naming both keys (`LungSpec.RepoUrl.resolve`; the name rule applies in every case). `lung-work` and `pool/enqueue` read the same two keys.

## Wake hint (`lung_ready`, optional)

`lung.send` raises `pg_notify('lung_ready', '{"queue": Q, "lane": L}')` when, and only when, it wrote a NEW message (a re-send of an existing id returns null and notifies nothing); `L` is the item's own `lane` key, else `batch`. It is the local adapter of the optional `wake` capability of the queue port (decision 0057): a session that runs `LISTEN lung_ready` can start a tick at once. It is a HINT: the claim with its lease and fencing stays the arbiter, the poll stays the safety net (a lost or missing hint costs the poll interval, never an item), and a deployment whose database cannot notify simply does not subscribe. `pool/conformance.sh` law L18 checks it and is skipped when the `wake` capability is not offered. A live database needs `pool/sql/lung.sql` applied by the admin (no new grant: `send` is already granted).

## A lost item is reaped (`lung.reap`)

A worker that dies loses its lease; the item is claimed again and, when it is lost on every delivery (`retries`+1 times), it is `exhausted`: visible in `lung.snapshot`, never claimed, and with no outcome, so `lung-queue blocks` could not see it (2026-11-18: systemd-oomd killed a host's loop twice and two items sat so, silently). `lung.reap(queue)` finishes each such item that is not held: it writes ONE outcome of the shape `finish` writes (`outcome` blocked, `kind` `runFailed`, `what` "the item lost its lease on every delivery (the worker died)", `rounds` 0, `calls` 0, `host` the last holder) and archives the message. It uses `snapshot`'s own definition of exhausted, takes the rows with `for update skip locked` and the outcome's primary key, so two hosts reaping at once write one outcome; it returns how many it reaped and writes nothing when none is exhausted. `lung.claim` calls it before it reads, so the pool heals itself with no watcher running. `lung-queue blocks` then lists the item as a `runFailed` block and `--requeue` resubmits it ONCE under `-retry`; a retry lost again is reaped again, is a `-retry` and needs a person (the one bound of `docs/limits.md`). `pool/conformance.sh` law L19 checks it. A live database needs `pool/sql/lung.sql` and `pool/sql/grants.sql` applied by the admin (`reap` is granted to the host group).

## Switches to the program path (work, serve)

Two host profile keys (`~/.lung/host.json`) move a host off the shell path, each on its own; both default to absent, which is the old path.

- **`work` = 1**: `lung-work run` is the supervised worker; the re-attach reaps with `lung-work reap` under the same key. (The shell `pool/claim` that prepared and ran an item itself is deleted.)
- **`identities` = 1** (mesh wiring step 2, optional, absent = off): the host routes an item addressed `to` an identity at the launch (`LungSpec.LaunchRoute`): the registry is the `identities` array of the mesh file (`LUNG_MESH`, else `~/.lung/mesh.json`), the item's identity reaches the agent as `LUNG_IDENTITY` and its profile as `LUNG_AGENT_PROFILE`; an unknown identity or a registry that does not decode starts nothing (exit 4, no report: the lease lapses and another host takes the item). The claim (`lung-dispatch tick`) then stops holding back items with a `to`. Turn `addressed` on all hosts first. Absent: the launch is byte for byte what it was. `lung-work` reads the key per item; the claim reads it per tick.
- **An orphan is stopped** (`LungSpec.Reattach.step`): at each tick `lung-serve` reads the queue's snapshot once, when a live worker's run record names a lease, and a worker whose lease (message and delivery of its `claimed.json`) the queue does not show as held by THIS host (the item has an outcome, another host holds it, or this host holds another delivery) is stopped (TERM to its process group, KILL after the supervisor's grace) and its leftovers reaped; the tick logs `orphan: ITEM is not held by this host (outcome|other holder|stale delivery): stopping its worker`. A snapshot that cannot be read (store unreachable) never stops a worker.
- **`serve` = 1**: `pool/loop` runs `lung-serve <host.json> pool <lease> <beat>`. The loop always runs it and refuses to start, naming `lung-serve`, when the binary is not on `PATH`; the shell `pool/claim --run` it replaced is deleted.

### Each worker in its own scope (`scope_slice`)

`"scope_slice": "lung-pool.slice"` in `~/.lung/host.json` makes `lung-serve` run each worker as `systemd-run --user --scope --quiet --slice=lung-pool.slice lung-work run` (decision 0051): a transient scope per worker under the pool's slice, so that when memory pressure in the slice stays high `systemd-oomd` kills the offending worker and not every worker of the host. Absent: the worker is not given a scope, as before (a host or a test without a reachable user manager bus). Takes effect on the next claimed item, with no restart (each tick starts a fresh `lung-serve`); the binary must be rolled first.

**Workers follow the loop (`scope_bind_unit`).** A worker's scope lives outside the loop unit's control group, so a killed or restarted loop used to leave its workers running as orphans. `"scope_bind_unit": "<the loop's unit name>"` (optional, with `scope_slice`; absent = as above) makes the scope command `systemd-run --user --scope --quiet --slice=S -p BindsTo=UNIT -p After=UNIT lung-work run`: the scope is stopped when the unit stops, fails or restarts (decision 0051, "Amended"). No unit name is a default: name your own loop's unit.

### Rolling a host

1. Drain it: `touch ~/.lung/pgmq/pool.off` and wait for the running items to finish, so no worker is killed mid-run.
2. Sync the clone (`~/src/witt3rd/lung`) and build: `scripts/build-all.sh`.
3. Copy the binary (`lung-work`, `lung-serve`) to `~/.lung/pool/bin` (on the loop's `PATH`).
4. Set the key in `~/.lung/host.json` (`"work": 1`, `"serve": 1`).
5. For `serve`, restart the loop: `systemctl --user restart lung-pool-loop` (or stop and start the transient `systemd-run` unit above). The loop is a running bash script that reads its own code only at start, so it does not see the new key until it restarts; `work` reaches the next tick through `lung-serve` and needs no restart.
6. Remove `~/.lung/pgmq/pool.off` and watch `~/.lung/pgmq/loop.log`.

## Blocked items, seen without looking (`lung-queue blocks`)

`lung-queue blocks CURSORFILE [--requeue] [--retry-kinds K1,K2] [--alert CMD]` reads the queue `pool`'s outcomes, prints `lung pool: N blocked, M landed since the last look` and one line per new blocked item (`ID on HOST: KIND after R rounds, C calls, $S.SS: WHAT`), then writes the new cursor to CURSORFILE by temp file and rename, and exits 10 when anything is blocked, else 0. **The cursor is the pair (finish instant, message id)**, ordered lexicographically, and the file holds `AT_MICROSECONDS MSGID` (two integers, one space): an outcome row carries the message id the item was SENT with, not the order it FINISHED in, so an id-only cursor skipped every item sent early and finished late (8 of 11 non-landed outcomes on 2026-11-18). A row is new iff its (`at`, `msg_id`) is greater than the cursor; the new cursor is the greatest pair seen; `at` is read exactly (whole microseconds from the JSON number, no floating point), and a row with no readable `at` is skipped and counted. A missing CURSORFILE means "from now": the first run is quiet and only records the cursor. A file holding ONE integer (the old format) also means "from now": nothing is reported, the verb prints one line saying the old cursor was migrated, and the file is rewritten as a pair (to report what an old cursor missed, delete the file's content and write the pair you want, e.g. `0 0`). The file may end in a newline or spaces. A line that does not decode is skipped and counted, never guessed at; the decisions are `spec/LungSpec/BlockDigest.lean`'s and `spec/LungSpec/Requeue.lean`'s. Run it from a timer and alert on exit 10.

The three flags are all the operator's data; nothing in lung names a host, a project or a chat service.
- `--requeue`: a block whose typed `kind` is an infrastructure one is sent again ONCE, under the item's id plus `-retry` (a valid git reference component: the worker's branch is `agent/<id>`), with its original body (read from the queue's archive by `lung.original`, so the same priority, files and class). Each blocked line then ends `=> resubmitted as ID-retry` or `=> needs a person: WHY`, and the exit code is 10 exactly when some new block is left for a person (a digest in which every block was resubmitted exits 0 and still prints). A `-retry` item (or one with the old `~retry` suffix) that blocks again is never resubmitted, and a block whose body cannot be read is left for a person. This needs `lung.original` in the store: re-run `pool/sql/lung.sql` and `pool/sql/grants.sql`.
- `--retry-kinds K1,K2`: the kinds that count as infrastructure (default `runFailed,noAccess`: the workspace did not build or the lander was held; a provider refused for a reason fixed on our side). Any other kind (`checksFailed`, `noProgress`, `fuse`, `timeout`, ...) needs judgment and is left for a person.
- `--alert CMD`: when the exit code would be 10, `sh -c CMD` runs with the digest text on its standard input. The command is the operator's: mail, a chat webhook, a desktop or phone notifier. For example `--alert 'mail -s "lung pool: blocked items" ops@example.org'`, or `--alert 'curl -fsS -X POST --data-binary @- "$LUNG_ALERT_URL"'`. The cursor moves only after the alert command succeeded: a failing one exits 11 and leaves the cursor, so the next run reports the same blocks again and a block is never lost to a failed alert.
