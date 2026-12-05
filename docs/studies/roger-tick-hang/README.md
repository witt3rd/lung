# Roger's tick hang, 2026-11-17

**What happened.** From 15:25 UTC every `lung-dispatch tick` started by roger's pool loop (one every 20 s) hung and never ended. By 16:20, when the service was stopped, roger held 50 `pool/claim --run` processes and 12 ticks in state R, burning about 92% of one core between them, and two orphaned workers (one with a live agent) for items that had already landed elsewhere. The other four hosts ran the same binary and had no stuck tick at any time.

**What the evidence says**
- The loop log is normal until 15:24 (ticks end `idle: nothing to claim`, then `skipped: this host has no headroom` for two ticks while a build ran on the machine), and from 15:25:00 not one tick ends.
- A stuck tick had no `psql` child, no syscall in flight (`/proc/PID/syscall` empty, state R), three threads (one an `iou-sqp` io_uring thread), two pairs of pipes (a spawned child's stdout and stderr) and a stderr file in the run directory. It is in user space, not blocked on a read.
- The pool's Postgres is the `prospecta-roger-postgres` container on roger itself (on the supervisor host's private overlay address), reported healthy by its watcher at 07:17 and 07:32 local; at the time of inspection it had 11 connections of 100 and no waiting locks.
- Roger differs from the others in its file-descriptor soft limit (524,288, against 65,536), its thread count (4,056 against 600 to 1,600) and its load of other work. None of these slows the tick in isolation: 25 consecutive real ticks on roger with the guard, the host readings and the queue reads all running took 0.3 s each; `scripts/test_serve.sh` runs in 1.3 s on both roger and mcfeely.
- It could not be reproduced afterwards, and a stuck process cannot be traced here (`kernel.yama.ptrace_scope = 1`).

**What is not known:** the mechanism. A spawned child's pipes, an io_uring thread and a user-space spin point at the Lean runtime's process-output reading, but this is a hypothesis.

**What was done**
1. Every `psql` call is `timeout 60 psql` (`LungSpec.QueueCli.clientOf`): a killed call reads as the store being away, never as a lost lease (`renewEvent`).
2. `lung-serve` has a **tick watchdog** (`LungSpec.ServeWatch`, 120 s): a tick phase that has not ended writes `<home>/hang.<pid>.txt` (threads with their kernel wait points, children, descriptors, pressure, load) and kills its own process. A clean exit is not used: the runtime waits for its reader tasks, and a hung child's pipe is what they wait on (measured: 30 s instead of 2 s).
3. docs/limits.md names both numbers and the harm they prevent.

**What to read next time.** If a `hang.<pid>.txt` appears, its "per-thread wait and syscall" and "children" sections say whether the process was spinning in user space, waiting on a child, or in the kernel; that is the missing evidence.
