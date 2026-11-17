> **Retired 2026-11-17 (decision 0049):** the chief and the steward this document describes no longer exist; the pool (`docs/pool-hosts.md`) replaced them. Kept as history.

# The standing queue (slice S5 of "lung builds lung")

Asks reach the chief through a **charter issue**; `scripts/chief-run` is the tick that wakes it. The process start *is* the tick (a real `tick` event is host
slice H1).

## The charter

One pinned issue per repo ("lung: standing queue"). Each ask is a native sub-issue whose body is `## Intent` plus one paragraph, then a line
`Done when: <one checkable line>` (what `Ledger.parseBody` reads). Only what the owner puts under the charter is queued; there is no label filter. An ask
missing either part is refused by the chief, never guessed, so it does not wake a run either. Backends: `LUNG_LEDGER=gh:OWNER/REPO#CHARTER` (live) or
`file:DIR` (offline; asks are `DIR/asks/N.json`).

## `scripts/chief-run`

1. **Lock.** `flock -n` on `$LUNG_CHIEF_DIR/runner.lock` (default `~/.lung/chief/$LUNG_PROJECT`). A second runner while one is live prints so and exits 0. The
   run inherits the lock, so an orphan it leaves behind still blocks the next tick (never two chiefs, never two stewards for one ask). The chief's journal
   fence is a second, independent guard.
1a. **OFF switch** (below): `LUNG_QUEUE=off` or `$LUNG_HOME/queue.off` => print `queue off`, status `ok: off`, exit 0; nothing else runs.
2. **Liveness gate (decision 0010).** If the chief dir's previous run left a journal (`$LUNG_JOURNAL`, default `$LUNG_CHIEF_DIR/run.journal`), its member's
   state, read with `lung-agent ls` (the spec's `Heartbeat.state`: fresh beat and lock held, else dead; no beat is unknown, and unknown is dead), must be alive or
   retired (it ended cleanly, or the owner ran `lung-agent retire ID`). Dead, stalled or unknown and not retired => the runner **refuses to run**: it prints
   `chief-run: chief ID dead since T` (`T` is the last beat, UTC; `stalled since T` for a stalled one), writes the same line to `$LUNG_CHIEF_DIR/status`, starts
   nothing, and exits 3. The runner itself records the end on any exit after it started the agent (an EXIT trap: agent non-zero, timeout, SIGTERM, its own failure): it rewrites the chief's beat as `ended`, only once the agent has released the journal lock, so a run that ended badly is retired, not dead; only a SIGKILL of the runner itself (or a host crash) leaves a dead chief to retire by hand. An idle queue still refuses
   (a dead supervisor is the alarm, not the ledger). `status` holds one line, rewritten every tick: `<UTC> ok: idle`, `<UTC> ok: ran, agent ok|exit N`, or
   `<UTC> refused: chief ID dead since T`; the dead-man timer (fleet-ops, outside the fleet) alerts the owner when it says `refused` or is older than two ticks.
3. **Pre-check, no model, no `lung-agent`.** Work exists if any of: open well-formed asks not in the chief's record (`queue.journal`, last record per ask wins) **and room under `LUNG_MAX_ITEMS`** (the record's cap counts every item ever taken, held and retired ones too, so an ask over it cannot be taken and does not wake a run; the line says `N asks over the item cap`);
   items in flight (`assigned`, `active`, `stalled`: the chief's own definition of unsettled); a held item whose key has a file in `resolutions/` (the principal
   answered with `lung-agent resolve`). None => print `idle`, exit 0: **an idle tick costs zero tokens**. A ledger or record that cannot be read exits non-zero
   without a run. The pre-check reads the record without verifying its chain; the chief verifies it when it opens it.
4. **Run.** `timeout 1800 lung-agent "Work the ledger."` with `LUNG_ROLE=chief` and caps, each overridable from the environment:
   `LUNG_MAX_ITEMS=2`, `LUNG_MAX_TASKS=3`, `LUNG_CALLS_PER_HOUR=120` (the machine-wide breaker), `LUNG_BUDGET=400000`, `CHIEF_RUN_TIMEOUT=1800`.
   `LUNG_AGENT` names the binary (pin a copy: a rebuild under a running chief once killed a run); `LUNG_JOURNAL` defaults to `$LUNG_CHIEF_DIR/run.journal`;
   `LUNG_REPO` defaults to this checkout (the chief's `git fetch` runs there).
   **Landed** (S8) means the item's pull request is MERGED: `close_ask` runs `git fetch` then `gh pr view PR --json state` (so a GitHub squash merge counts; no
   ancestor guess). `verify_ask` takes the PR URL as `pr` beside `ref`; the item records it and the merge hold carries it. A done item with no `pr` is landed only
   when it was judged on `main` itself.
5. **Outcome.** Every run appends exactly one plain line to `$LUNG_CHIEF_DIR/runs.log` (an idle tick or a refusal is not a run and adds none):
   `<UTC> run issue=1,2 agent=ok|timeout|exitN verdict=PASS,- pr=<url>,- merged=yes,no calls=N`. Per-issue columns are comma lists in issue order (`-` when
   absent); the issues are those whose record this run wrote; `verdict` is the item's validator verdict; `pr` is the pull-request URL found in the item's record;
   `merged` is yes when the ask was retired (the chief retires only landed work); `calls` is the model calls the machine-wide breaker logged since the run started.

**Landing (decision 0012, no pull requests).** A steward lands a validated task with `land_task`, which runs `scripts/land-direct` in the task's worktree (rebase, Tier 1, fast-forward push to main) and reads exit 0 as
"merged to main"; it still needs the principal's grant (`lung-agent grant`, scoped to a project and an ask), without which the task stays `done` and the chief holds the ask for the principal. A box can instead carry the **standing grant** (`docs/decisions/0017-standing-grant.md`): chief-run then mints that token itself for the asks of the run, and `land-direct` refuses any steward landing that touches its own files or a signing key, or while frozen. The chief then asks for `verify_ask` with no `ref`
(the work is on main) and `close_ask` finds it landed on main. `deliver_task` (a PR) is not used. A steward that stops with a failed quota or auth report is not offered a restart (`ChiefSettle.limitStop`). Tier 1 inside the
validator gate and the lander runs through `scripts/tier1-clean` (no `LUNG_*`, `MOCK_*` or `OPENROUTER_API_KEY` of the run). Calls: one crew coder uses about 30 model calls, a steward and a validator more, and the breaker is machine-wide,
so `LUNG_CALLS_PER_HOUR=120` is tight for two items at once; set it deliberately in the unit (the cap is the cost guard).

**Defaults.** Timer: every 15 minutes (a fleet-ops user unit, spec below, off until the live leg passes). `LUNG_MAX_ITEMS=2` per run.

Restart is a non-event: a fresh chief is told of orphans by reconcile. Secrets are not the runner's job: wrap it (`doppler run -p fleet -c dev_work -- scripts/chief-run`).

## The OFF switch

`LUNG_QUEUE=off` in the environment, or the file `$LUNG_HOME/queue.off` (default `~/.lung/queue.off`), makes the tick do nothing: no pre-check, no liveness gate,
no model, no run. It prints `chief-run: queue off ...`, rewrites `$LUNG_CHIEF_DIR/status` as `<UTC> ok: off` (so the dead-man check still sees a live timer) and exits 0.
The file wins: `LUNG_QUEUE=on` does not lift it. Lift it by removing the file / unsetting the variable. Test: `scripts/test_chief_run.sh` section 7 (Tier 1).
Stop the queue with `touch ~/.lung/queue.off` (reversible, instant, a run already in flight finishes under its own timeout); remove the unit only to stop the ticks themselves.

## Host: chef

The queue tick runs on **chef** (`ssh chef`, user `dt`), by the owner's ruling: x's Doppler cannot read `fleet/dev_work` and will not be widened; chef's
Doppler (the chef-dev token) reads `dev_work`, and lung is witt3rd's work. No GPU is used. (The timer spec below is for this host.)

**What chef already has** (checked 2026-11-04): `mise`, `doppler` (`fleet/dev_work` readable), `gh`, `git`, `flock`, `bwrap`, `python3`, `timeout`.

**What chef lacks, and what to know before provisioning**
- No clone of lung, no `~/.lung/`, and no Lean toolchain on `PATH`: `lake` and `lean` are not installed; the pinned toolchain comes through mise from the clone.
- **`gh` has two logins; the active one is the wrong one for lung.** `gh auth status` on chef lists `dothompson_jforg` (the work account, **active**) and `witt3rd`
  (inactive). House rule: never `gh auth switch`, never change the active account; the tick takes the witt3rd token **per command**:
  `GH_TOKEN=$(gh auth token -u witt3rd)`. `scripts/deliver-pr`, the landed check in `close_ask` (`gh pr view`) and the ledger's `gh api` all call plain `gh` and
  inherit the environment (the members' spawner sets and removes only named variables, it does not clear the rest), so one `GH_TOKEN` on the tick covers them;
  no account name is hard-coded anywhere. `git push` in `deliver-pr` goes over ssh, not through `GH_TOKEN`: check that chef's ssh identity for `github.com` is witt3rd's
  (`ssh -T git@github.com` greets `witt3rd`) before the first delivery.
- chef's user systemd is **degraded** (two failed transient `run-*.scope` units from other work). Check `systemctl --user --failed` before installing the unit and
  make sure nothing relevant to `lung-chief` is in it.
- `/home` is 88% full (116 GB free). The tick's footprint is small (the clone plus its `.lake` build, ~GBs; journals and logs under `~/.lung/`); keep an eye on it.

**Provisioning checklist** (the owner's one-time steps; the unit itself comes through fleet-ops)
1. `git clone git@github.com:witt3rd/lung.git ~/src/witt3rd/lung` (with the identity above); the unit fast-forwards it from `origin main` before each tick.
2. Build with the pinned toolchain: `cd ~/src/witt3rd/lung && mise exec -- lake build lung-agent` (mise installs Lean from `mise.toml`; `lake`/`lean` are not on `PATH`, so always go through `mise exec --`).
3. Pin the binary: `mkdir -p ~/.lung/bin && cp ~/src/witt3rd/lung/.lake/build/bin/lung-agent ~/.lung/bin/lung-agent`. The unit runs **only** the pinned copy (`LUNG_AGENT`);
   **never rebuild or overwrite it under a running chief** (a rebuild under a running chief once killed a run): pin a new build only between ticks, with the queue off.
   `scripts/tier1-clean` (in the repo) is what the validator gate and the lander run Tier 1 through; no owner-made wrapper is needed.
4. Make the directories: `mkdir -p ~/.lung/chief/lung/journals` (`LUNG_HOME=~/.lung`, `LUNG_CHIEF_DIR=~/.lung/chief/lung`, `LUNG_TASK_JOURNALS=~/.lung/chief/lung/journals`) and the ledger directory.
5. Give the model login: one `lung-agent auth import-pi`, which puts the Copilot login in `$LUNG_HOME/oauth` (see the timer notes).
6. `GH_TOKEN=$(gh auth token -u witt3rd) gh repo view witt3rd/lung` succeeds as the user the unit runs as (and `gh auth status` still shows `dothompson_jforg` active: do not switch it).
7. Environment: the user unit's `ExecStart` takes the witt3rd token and wraps the tick in Doppler (systemd needs `$$` for a literal `$`):
   `ExecStart=/usr/bin/bash -c 'GH_TOKEN=$$(gh auth token -u witt3rd) exec doppler run -p fleet -c dev_work -- %h/src/witt3rd/lung/scripts/chief-run'`, with the
   `Environment=` lines of the timer spec below; secrets live in Doppler and the gh keyring only, never in the unit.
8. `touch ~/.lung/queue.off` **before** the unit is installed or enabled, so the first ticks do nothing; remove it (and enable the timer) only when the owner says.

**Where things live on chef:** the tick's status line `~/.lung/chief/lung/status` (rewritten every tick, idle and off included), the outcome log `~/.lung/chief/lung/runs.log`
(one line per run), the breaker log `~/.lung/calls.log`, journals under `~/.lung/chief/lung/`. **OFF switch:** `touch ~/.lung/queue.off` (see above); the
unit stays disabled until the owner enables it.

**Dead-man check** (from outside the fleet, e.g. a timer on `roger`; healthy exits 0, anything else alerts the owner):
`ssh chef 'f=$HOME/.lung/chief/lung/status; test -n "$(find "$f" -mmin -31)" && ! grep -q refused "$f" && LUNG_HOME=$HOME/.lung $HOME/.lung/bin/lung-agent ls >/dev/null'`
(the same command as under the timer spec).

## The timer: exact spec for fleet-ops (host `chef`)

Installed through fleet-ops only (never by hand), **disabled** (`enabled: false`; the OFF is the unit not enabled, plus the file above) until the owner switches it on.
One user service and its timer; the service is a oneshot that runs the tick ONCE.

```
# ~/.config/systemd/user/lung-chief.service
[Unit]
Description=lung standing queue: one chief tick (docs/queue.md)
[Service]
Type=oneshot
WorkingDirectory=%h/src/witt3rd/lung            # the clone of witt3rd/lung on main (Host: chef): the tick's own checkout, never a worktree anyone edits
Environment=LUNG_HOME=%h/.lung LUNG_CHIEF_DIR=%h/.lung/chief/lung LUNG_REPO=%h/src/witt3rd/lung
Environment=LUNG_AGENT=%h/.lung/bin/lung-agent     # the PINNED binary: a copy made by the owner's step below; never the build output
Environment=LUNG_LEDGER=file:%h/.lung/queue/ledger # gh:witt3rd/lung#CHARTER once the charter issue exists; LUNG_LEDGER_WRITE stays unset (off) until then
Environment=LUNG_PROVIDER=github-copilot LUNG_MODEL=claude-sonnet-5.5 LUNG_MODEL_VALIDATOR=openrouter:deepseek/deepseek-v4.1-flash-1017
Environment=LUNG_MAX_ITEMS=2 LUNG_MAX_TASKS=3 LUNG_CALLS_PER_HOUR=120 LUNG_BUDGET=400000 CHIEF_RUN_TIMEOUT=1800 LUNG_PR_WRITE=1
Environment=LUNG_GATE_TIER1="bash %h/.lung/bin/tier1-clean" LUNG_TASK_BIN=%h/.lung/bin/lung-agent LUNG_TASK_JOURNALS=%h/.lung/chief/lung/journals
ExecStartPre=/usr/bin/git -C %h/src/witt3rd/lung pull --ff-only -q origin main   # scripts/chief-run and the gates come from main
ExecStart=/usr/bin/bash -c 'GH_TOKEN=$$(gh auth token -u witt3rd) exec doppler run -p fleet -c dev_work -- %h/src/witt3rd/lung/scripts/chief-run'   # witt3rd's gh token per command, never `gh auth switch`
TimeoutStartSec=1900                               # the run's own timeout is 1800 s
Nice=10

# ~/.config/systemd/user/lung-chief.timer
[Timer]
OnCalendar=*:0/15            # every 15 minutes
Persistent=false             # no catch-up burst after a reboot
AccuracySec=30s
[Install]
WantedBy=timers.target
```

- **Stays OFF** until: `systemctl --user enable --now lung-chief.timer` (fleet-ops sets `enabled: true`). While `enabled: false` nothing ticks.
- The pinned binary and the clean-tier1 wrapper are the owner's one-time step: `cp <lung>/.lake/build/bin/lung-agent ~/.lung/bin/lung-agent` after a green build of main; and `~/.lung/bin/tier1-clean` = `unset $(compgen -e | grep -E '^(LUNG_|MOCK_|GH$|GIT_CONFIG_)'); export LUNG_HOME=<a scratch dir>; exec mise exec -- scripts/tier1.sh`
  (Tier 1 must not inherit the run's models, caps or home). One `lung-agent auth import-pi` gives `$LUNG_HOME/oauth` the Copilot login.
- Files: status `~/.lung/chief/lung/status` (one line, rewritten every tick, including idle and off), outcomes `~/.lung/chief/lung/runs.log` (one line per run), the model-call breaker log `~/.lung/calls.log`, journals under `~/.lung/chief/lung/` and `.../journals/`. Secrets: doppler only, never in the unit.
- **Dead-man check** (run by a timer OUTSIDE the fleet, e.g. on `roger`, every 15 min; healthy exits 0, anything else alerts the owner):
  `ssh chef 'f=$HOME/.lung/chief/lung/status; test -n "$(find "$f" -mmin -31)" && ! grep -q refused "$f" && LUNG_HOME=$HOME/.lung $HOME/.lung/bin/lung-agent ls >/dev/null'`
  (the status file is younger than two ticks and says no `refused`, and `lung-agent ls` exits 0: no unretired member is stale or dead). Read the line with `ssh chef cat .lung/chief/lung/status`.

## Seeding

`scripts/seed-queue DIR` loads the asks in `docs/queue-seed/` (`N.md` plus the `asks/N.json` the file ledger reads) into `DIR/asks/`, refusing any ask without an Intent or a Done-when, and starts no run. Test: `scripts/test_seed_queue.sh` (Tier 1).

## Not here

The timer (15 min) is installed through fleet-ops, never by hand; nothing in this repo installs a unit. Offline test: `scripts/test_chief_run.sh` (Tier 1; mock
model, stub steward; empty charter => zero model calls).

## Shadow (decision 0016, slice W3)
With `LUNG_WAKE_SHADOW=1` (default off; only with a pinned binary that has `lung-agent wake`) each tick, after it has decided (off, refused, idle, working, pre-check failed), asks `lung-agent wake` the same
question, read-only (`LUNG_WAKE_HELD=1`: it is under this runner's lock; no provider and no key, so an older binary that reads `wake` as a prompt cannot spend) and appends one line to
`$LUNG_CHIEF_DIR/wake-shadow.log`: `<UTC> same|DIFF old=[...] new=[...]` (the last 10,000 lines are kept: `LUNG_WAKE_SHADOW_KEEP`). It never changes what the tick does: the pre-check above stays the decision until a clean soak (a day with no DIFF), after which
the timer producer (T1) and the deletion of this pre-check (T4) follow. Read it with `grep -c DIFF wake-shadow.log`.

## Order of a re-pin (decision 0016, slice S3: the stamped inbox)
Since S3 every writer of an inbox (`lung-agent stop`, a steward steering its crew, the chief steering a steward, a finished member reporting back) files an **envelope**; an agent reads it by its stamp, and a stop is
a cancel only because its envelope says `stop` from the owner channel. A binary older than S2 reads that envelope as plain steer text, so **a stop sent to it does not cancel it**. The order is therefore fixed:
1. **The pinned agent on a host is re-pinned FIRST** (`cp <lung>/.lake/build/bin/lung-agent ~/.lung/bin/lung-agent`, between ticks), and only then is the new CLI, `scripts/chief-run` of main or a new unit used there. **Never the reverse.**
2. Nothing outlives the re-pin: the chief, its stewards and its crews are **one-shot per tick** (a fresh process each), so after the re-pin no old-binary agent is running. (A long-lived instance started before it, listed by
   `lung-agent ls`, is stopped by retiring it, not by `stop`.)
3. `lung-agent --version` prints `lung-agent inbox-envelope/1` (and nothing else; it starts no agent). A binary that does not know it reads `--version` as a PROMPT, so a probe must run with no key, a zero call budget (`LUNG_CALLS_PER_HOUR=0`)
   and a scratch directory. The chef tick unit's `ExecStartPre` runs exactly that probe and **refuses the tick, loudly**, when the pinned agent does not answer the line (fleet-ops `files/systemd/chef/lung-chief-tick.service`).
