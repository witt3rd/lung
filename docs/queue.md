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
2. **Pre-check, no model, no `lung-agent`.** Work exists if any of: open well-formed asks not in the chief's record (`queue.journal`, last record per ask wins);
   items in flight (`assigned`, `active`, `stalled`: the chief's own definition of unsettled); a held item whose key has a file in `resolutions/` (the principal
   answered with `lung-agent resolve`). None => print `idle`, exit 0: **an idle tick costs zero tokens**. A ledger or record that cannot be read exits non-zero
   without a run. The pre-check reads the record without verifying its chain; the chief verifies it when it opens it.
3. **Run.** `timeout 1800 lung-agent "Work the ledger."` with `LUNG_ROLE=chief` and caps, each overridable from the environment:
   `LUNG_MAX_ITEMS=3`, `LUNG_MAX_TASKS=3`, `LUNG_CALLS_PER_HOUR=120` (the machine-wide breaker), `LUNG_BUDGET=400000`, `CHIEF_RUN_TIMEOUT=1800`.
   `LUNG_AGENT` names the binary (pin a copy: a rebuild under a running chief once killed a run); `LUNG_JOURNAL` defaults to `$LUNG_CHIEF_DIR/run.journal`;
   `LUNG_REPO` defaults to this checkout (the chief's landed check reads it).

Restart is a non-event: a fresh chief is told of orphans by reconcile. Secrets are not the runner's job: wrap it (`doppler run -p fleet -c dev_work -- scripts/chief-run`).

## Not here

The timer (15 min) is installed through fleet-ops, never by hand; nothing in this repo installs a unit. Offline test: `scripts/test_chief_run.sh` (Tier 1; mock
model, stub steward; empty charter => zero model calls).
