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
