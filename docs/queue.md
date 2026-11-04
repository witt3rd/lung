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
   nothing, and exits 3. A run killed by its timeout leaves no `ended` beat, so it counts as dead: look at why, then retire it. An idle queue still refuses
   (a dead supervisor is the alarm, not the ledger). `status` holds one line, rewritten every tick: `<UTC> ok: idle`, `<UTC> ok: ran, agent ok|exit N`, or
   `<UTC> refused: chief ID dead since T`; the dead-man timer (fleet-ops, outside the fleet) alerts the owner when it says `refused` or is older than two ticks.
3. **Pre-check, no model, no `lung-agent`.** Work exists if any of: open well-formed asks not in the chief's record (`queue.journal`, last record per ask wins);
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

**Defaults.** Timer: every 15 minutes (a fleet-ops user unit, spec below, off until the live leg passes). `LUNG_MAX_ITEMS=2` per run.

Restart is a non-event: a fresh chief is told of orphans by reconcile. Secrets are not the runner's job: wrap it (`doppler run -p fleet -c dev_work -- scripts/chief-run`).

## The OFF switch

`LUNG_QUEUE=off` in the environment, or the file `$LUNG_HOME/queue.off` (default `~/.lung/queue.off`), makes the tick do nothing: no pre-check, no liveness gate,
no model, no run. It prints `chief-run: queue off ...`, rewrites `$LUNG_CHIEF_DIR/status` as `<UTC> ok: off` (so the dead-man check still sees a live timer) and exits 0.
The file wins: `LUNG_QUEUE=on` does not lift it. Lift it by removing the file / unsetting the variable. Test: `scripts/test_chief_run.sh` section 7 (Tier 1).
Stop the queue with `touch ~/.lung/queue.off` (reversible, instant, a run already in flight finishes under its own timeout); remove the unit only to stop the ticks themselves.

## The timer: exact spec for fleet-ops (host `mcfeely-dev`)

Installed through fleet-ops only (never by hand), **disabled** (`enabled: false`; the OFF is the unit not enabled, plus the file above) until the owner switches it on.
One user service and its timer; the service is a oneshot that runs the tick ONCE.

```
# ~/.config/systemd/user/lung-chief.service
[Unit]
Description=lung standing queue: one chief tick (docs/queue.md)
[Service]
Type=oneshot
WorkingDirectory=%h/.lung/checkout/lung            # a clone of witt3rd/lung main: lung's OWN checkout, never a developer's worktree
Environment=LUNG_HOME=%h/.lung LUNG_CHIEF_DIR=%h/.lung/chief/lung LUNG_REPO=%h/.lung/checkout/lung
Environment=LUNG_AGENT=%h/.lung/bin/lung-agent     # the PINNED binary: a copy made by the owner's step below; never the build output
Environment=LUNG_LEDGER=file:%h/.lung/queue/ledger # gh:witt3rd/lung#CHARTER once the charter issue exists; LUNG_LEDGER_WRITE stays unset (off) until then
Environment=LUNG_PROVIDER=github-copilot LUNG_MODEL=claude-sonnet-5.5 LUNG_MODEL_VALIDATOR=openrouter:deepseek/deepseek-v4.1-flash-1017
Environment=LUNG_MAX_ITEMS=2 LUNG_MAX_TASKS=3 LUNG_CALLS_PER_HOUR=120 LUNG_BUDGET=400000 CHIEF_RUN_TIMEOUT=1800 LUNG_PR_WRITE=1
Environment=LUNG_GATE_TIER1="bash %h/.lung/bin/tier1-clean" LUNG_TASK_BIN=%h/.lung/bin/lung-agent LUNG_TASK_JOURNALS=%h/.lung/chief/lung/journals
ExecStartPre=/usr/bin/git -C %h/.lung/checkout/lung pull --ff-only -q origin main   # scripts/chief-run and the gates come from main
ExecStart=/usr/bin/doppler run -p fleet -c dev_work -- scripts/chief-run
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
  `ssh mcfeely-dev 'f=$HOME/.lung/chief/lung/status; test -n "$(find "$f" -mmin -31)" && ! grep -q refused "$f" && LUNG_HOME=$HOME/.lung $HOME/.lung/bin/lung-agent ls >/dev/null'`
  (the status file is younger than two ticks and says no `refused`, and `lung-agent ls` exits 0: no unretired member is stale or dead). Read the line with `ssh mcfeely-dev cat .lung/chief/lung/status`.

## Seeding

`scripts/seed-queue DIR` loads the asks in `docs/queue-seed/` (`N.md` plus the `asks/N.json` the file ledger reads) into `DIR/asks/`, refusing any ask without an Intent or a Done-when, and starts no run. Test: `scripts/test_seed_queue.sh` (Tier 1).

## Not here

The timer (15 min) is installed through fleet-ops, never by hand; nothing in this repo installs a unit. Offline test: `scripts/test_chief_run.sh` (Tier 1; mock
model, stub steward; empty charter => zero model calls).
