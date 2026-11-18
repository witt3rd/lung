# Pool hosts: a share of the machine, enforced by the kernel

Any host takes any item for any project, side by side, as long as its **slice has headroom**. There is no count of items per host and no weight: the number running is whatever fits.

**The share.** The pool runs in one systemd slice per host, `lung-pool.slice`. Its `CPUQuota` (100% is one core) and `MemoryMax` are the host's share of the machine: together the workers can never take more, however many run, and never starve what else the box does. Raise the quota to give the pool more of the box; with it very high the pool saturates it. The slice also has a low `CPUWeight` and `IOWeight` (20, the default is 100): the quota caps the pool, the weight makes it yield to everything else on the box whenever the CPU is scarce, which is how it plays nicely while the machines are shared.

**Headroom.** Each tick `claim` reads the slice's own CPU pressure (the share of the last 10 s that a task of the slice waited for a CPU, because of its quota or because the box is busy) and its memory use against its limit. Above `pressureCeil` (permille, default 250) or `memCeil` (permille, default 750) in the host profile it skips the tick and writes nothing; another host takes the item. Free disk and free memory floors stay (`diskFloorGB`, `memFloorGB`): they guard a full disk and an exhausted box, not the work.

**A host** is `~/.lung/host.json` (id, labels, model, `usd_cap`; the optional ceilings above), the pinned agent binary, `~/.lung/mesh.json` and a clone of lung at `~/src/witt3rd/lung`. Its loop is `pool/loop`, one claim per 20 s, each running to the end in the background.

```
# the share (runtime: set it again after a reboot, until fleet-ops declares it)
systemctl --user start lung-pool.slice
systemctl --user set-property --runtime lung-pool.slice CPUQuota=<share% x cores> MemoryMax=<G>G MemoryHigh=<0.9 x G>G CPUWeight=20 IOWeight=20
# the loop, in the slice
systemd-run --user --unit=lung-pool-loop --slice=lung-pool.slice --collect ~/src/witt3rd/lung/pool/loop
```

**The queue's address is host data.** `~/.lung/host.json` carries `"queue": {"host": "...", "port": N, "db": "..."}`; the role is `h_<id>` from the profile's `id`. `lung-serve`, `lung-dispatch` and `lung-queue` build the connection from it (`LungSpec.QueueConn`), and `LUNG_POOL_HOST`, `LUNG_POOL_PORT`, `LUNG_POOL_DB`, `LUNG_POOL_USER` in the environment take precedence when set. A host, port or database in neither is refused, naming the key (`queue.host`, ...): there is no default address, so any operator runs their own queue by writing their own profile. `lung-dispatch` and `lung-queue` read the profile at `$LUNG_HOST_PROFILE` (default `$LUNG_HOME/host.json`). The **password** is not host data: it stays the operator's secret store, a port (`pool/loop` hands it to the program from Doppler as `PGPASSWORD`, or the program reads `PGPASSFILE`, default `$LUNG_HOME/pool.pgpass`); nothing in the repository names it.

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

## Switches to the program path (work, serve)

Two host profile keys (`~/.lung/host.json`) move a host off the shell path, each on its own; both default to absent, which is the old path.

- **`work` = 1**: `lung-work run` is the supervised worker in place of the worker half of `pool/claim` (which otherwise prepares and runs the item itself); the re-attach reaps with `lung-work reap` under the same key. `claim` also wants the binary on `PATH`.
- **`serve` = 1**: `pool/loop` runs `lung-serve <host.json> pool <lease> <beat>` in place of `pool/claim --run`. `loop` also wants the binary on `PATH`; a host without it keeps `claim`.

### Each worker in its own scope (`scope_slice`)

`"scope_slice": "lung-pool.slice"` in `~/.lung/host.json` makes `lung-serve` run each worker as `systemd-run --user --scope --quiet --slice=lung-pool.slice lung-work run` (decision 0051): a transient scope per worker under the pool's slice, so that when memory pressure in the slice stays high `systemd-oomd` kills the offending worker and not every worker of the host. Absent: the worker is not given a scope, as before (a host or a test without a reachable user manager bus). Takes effect on the next claimed item, with no restart (each tick starts a fresh `lung-serve`); the binary must be rolled first.

### Rolling a host

1. Drain it: `touch ~/.lung/pgmq/pool.off` and wait for the running items to finish, so no worker is killed mid-run.
2. Sync the clone (`~/src/witt3rd/lung`) and build: `scripts/build-all.sh`.
3. Copy the binary (`lung-work`, `lung-serve`) to `~/.lung/pool/bin` (on the loop's `PATH`).
4. Set the key in `~/.lung/host.json` (`"work": 1`, `"serve": 1`).
5. For `serve`, restart the loop: `systemctl --user restart lung-pool-loop` (or stop and start the transient `systemd-run` unit above). The loop is a running bash script that reads its own code only at start, so it does not see the new key until it restarts; `work` reaches the next tick through `claim` and needs no restart.
6. Remove `~/.lung/pgmq/pool.off` and watch `~/.lung/pgmq/loop.log`.

## Blocked items, seen without looking (`lung-queue blocks`)

`lung-queue blocks CURSORFILE [--requeue] [--retry-kinds K1,K2] [--alert CMD]` reads the queue `pool`'s outcomes, prints `lung pool: N blocked, M landed since the last look` and one line per new blocked item (`ID on HOST: KIND after R rounds, C calls, $S.SS: WHAT`), then writes the new cursor (the largest message id seen) to CURSORFILE by temp file and rename, and exits 10 when anything is blocked, else 0. A missing CURSORFILE means "from now": the first run is quiet and only records the cursor. The file may end in a newline or spaces: the digits are read. A line that does not decode is skipped and counted, never guessed at; the decisions are `spec/LungSpec/BlockDigest.lean`'s and `spec/LungSpec/Requeue.lean`'s. Run it from a timer and alert on exit 10.

The three flags are all the operator's data; nothing in lung names a host, a project or a chat service.
- `--requeue`: a block whose typed `kind` is an infrastructure one is sent again ONCE, under the item's id plus `~retry`, with its original body (read from the queue's archive by `lung.original`, so the same priority, files and class). Each blocked line then ends `=> resubmitted as ID~retry` or `=> needs a person: WHY`, and the exit code is 10 exactly when some new block is left for a person (a digest in which every block was resubmitted exits 0 and still prints). A `~retry` item that blocks again is never resubmitted, and a block whose body cannot be read is left for a person. This needs `lung.original` in the store: re-run `pool/sql/lung.sql` and `pool/sql/grants.sql`.
- `--retry-kinds K1,K2`: the kinds that count as infrastructure (default `runFailed,noAccess`: the workspace did not build or the lander was held; a provider refused for a reason fixed on our side). Any other kind (`checksFailed`, `noProgress`, `fuse`, `timeout`, ...) needs judgment and is left for a person.
- `--alert CMD`: when the exit code would be 10, `sh -c CMD` runs with the digest text on its standard input. The command is the operator's: mail, a chat webhook, a desktop or phone notifier. For example `--alert 'mail -s "lung pool: blocked items" ops@example.org'`, or `--alert 'curl -fsS -X POST --data-binary @- "$LUNG_ALERT_URL"'`. The cursor moves only after the alert command succeeded: a failing one exits 11 and leaves the cursor, so the next run reports the same blocks again and a block is never lost to a failed alert.
