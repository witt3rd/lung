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

**Defaults.** Timer: every 15 minutes (a fleet-ops user unit, off until the live leg passes). `LUNG_MAX_ITEMS=2` per run.

Restart is a non-event: a fresh chief is told of orphans by reconcile. Secrets are not the runner's job: wrap it (`doppler run -p fleet -c dev_work -- scripts/chief-run`).

## Seeding

`scripts/seed-queue DIR` loads the asks in `docs/queue-seed/` (`N.md` plus the `asks/N.json` the file ledger reads) into `DIR/asks/`, refusing any ask without an Intent or a Done-when, and starts no run. Test: `scripts/test_seed_queue.sh` (Tier 1).

## Not here

The timer (15 min) is installed through fleet-ops, never by hand; nothing in this repo installs a unit. Offline test: `scripts/test_chief_run.sh` (Tier 1; mock
model, stub steward; empty charter => zero model calls).
