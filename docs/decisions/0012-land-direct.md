# 0012 Land direct to main: no pull requests, one coordinator (`scripts/land-direct`)

Status: accepted (the owner's decision, via main). Slice 1 (single-commit mode) is built here; the batch cycle below is designed here and lands as the next slices.
**Superseded in part by `0020-lander-without-lock.md`** (the PR lander `scripts/land`, Topology A, and the landing Action are deleted too): the lock, the lease, exit 15 `busy`, `scripts/land-queue` (the batch cycle below) and `--group` are deleted; landers run at once in their own run directories. The text below is the history of the lock design.
Sources: `~/donald-azkg/agentic-delta-proofs.md` (Topology B: ephemeral worktree rebase, mutex, fast-forward push), `docs/decisions/0011-delta-selection.md`, `scripts/land`.

## Decision
Lung has **no pull requests**. A PR is overhead for a repo with no human reviewer and simple CI, and was the source of the conflicts, stalls and mail (the stale-head stall,
the recreated PR, the Action/interactive lander race). Every lung worker runs on roger, in worktrees of one clone, so they share one git common dir: that is where the single
coordinator lives. A worker commits locally (never pushes a branch), then runs `scripts/land-direct`, which lands the commits on `origin/main` itself.

## Slice 1: single-commit mode (what `scripts/land-direct` does today)
Under one `flock` on `<git common dir>/land.lock` (the file `scripts/land` also takes, so the two landers exclude each other while workers move over):
`scripts/red-check` (the one definition of red/frozen) -> fetch -> rebase the worker's local commits onto `origin/main` in this run's own scratch worktree (`<common>/lung-land-direct/run.<pid>.<random>/wt`, warm `.lake` copied from the worker's worktree, removed at exit) ->
regenerate (a conflict only in `scripts/generated-paths.txt` takes main's file and runs `scripts/regen-baselines.sh`: improvements only; the maps/aggregates `scripts/regen-maps.sh` always) ->
F3 (`scripts/baseline-monotone.py`: a rise needs an approval already on main) and, when the commit touches the protected set, `scripts/gate-diff-improving.sh` (the landing Action's rule; the generators' own output, the tests map and the aggregates, is not a "hand edit") -> Tier 1 on that exact combination (`LUNG_SELECT=1`: delta selection, ON by default here since decision 0013;
`LUNG_SELECT=0` runs every test) -> fetch: main moved during Tier 1 = rebase and run again (3 tries) -> `git push origin <sha>:main`, plain, never forced
(`receive.denyNonFastForwards` on the remote as well; a refused push re-enters the loop). Each commit lands as itself: linear history, its own trailers. Regenerated files that Tier 1
renders land as one extra `chore:` commit of the lander on top.
Before the lock, on every commit: Conventional subject, `Task-ID:` trailer, no `Agent-Run: none recorded`, the 150-production-line budget (a `Diff-Budget:` trailer waives it).
Exit codes (the last stdout line is JSON `{sha, commits, tier1_seconds, handler_mass, specified_share, result, exit}`): 0 landed, 1 stopped (plain message), 2 bad input,
10 main red, 11 rebase conflict (aborted, the files named: the worker resolves it and runs again), 12 gate-diff, 13 Tier 1 fails (nothing lands), 14 held (frozen main, or the hold marker
`scripts/land --hold`), 15 busy (no lock within `LAND_LOCK_WAIT_SECONDS`, default 90: run it again). No branch, tag or PR is ever created; the only ref it updates is `main`.
Every run appends a line to `<common>/land-direct.metrics.jsonl` (ts, result, commits, wait_s, tier1_s, total_s, group, bisect).

## Next slices: the batch cycle (designed here)
At 20-50 commits per hour a serial Tier 1 per commit is the bottleneck (~2.5 min today); the lander amortises it over a group.
- **Spool.** A worker enqueues instead of waiting for the lock: `<common>/land-queue/<id>/` with `request.json` (tip sha, task, enqueued_at; the objects are already in the shared object store)
  and, later, `result.json` (written by the coordinator, atomically). `<id>` is `<zero-padded epoch ns>-<tip12>`: arrival order is the C-locale sort of the directory names. The worker then
  waits on its own result file and exits with the contract above. No daemon: **leaderless** (whoever gets the lock runs the cycle for everyone's entries), so a dead coordinator cannot stall the queue.
- **Cycle** (inside the lock, taking up to 50 entries, no artificial idle: a cycle starts when the previous one ends, ~60-90 s at the target Tier 1; entries that arrive meanwhile form the next group):
  1. fetch; start a speculative branch at `origin/main`; rebase the entries onto it **in arrival order**. Overlapping files simply rebase in order (an earlier entry wins). An entry that conflicts
     is ejected with `conflict` and its files named in its result; the others are unaffected. Generated files regenerate as in slice 1.
  2. ONE Tier 1 on the combination, F3 and gate-diff as above.
  3. Pass: fast-forward push the whole group (each commit its own, linear), write each result (`landed`, its sha). The post-Tier-1 "main moved" rule is unchanged: fetch, rebase, rerun (3 tries).
  4. Fail: rerun once only if `scripts/red-check`'s known-flaky rule says the failing test is listed. Otherwise **bisect**: binary search for the smallest failing PREFIX of the group (`ceil(log2 n)` Tier 1
     runs), eject its last commit as the culprit (its result: `tier1`, the log path, "fails with the entries before it"), and rerun the remaining group; repeat until a group passes, then land it. A pair of
     commits that fail only together ejects the later one: the worker rebases onto the new main and resubmits. Worst case for c culprits: c * (ceil(log2 n) + 1) extra runs.
- **Measures** (`scripts/land-direct --stats` over the metrics log): commits merged per hour, p90 commit-to-main time (target under 3 minutes: it is about the residual of the running cycle plus one
  cycle, so the lever is Tier 1 time and `LUNG_SELECT=1`, not the queue), mean group size, bisect rate (cycles with a bisect / cycles).
- **Specified first.** The decisions of the cycle (order, which prefix to test next, what to eject, what may land) are policy, not I/O: they go in `spec/LungSpec/Lander.lean` as a proved batch step
  (lands only a prefix a Tier 1 passed; an ejected commit never lands; arrival order preserved; termination within the bound above), as an unwired spec PR first, then a wiring PR. Slice 1 is
  plumbing of the same kind `scripts/land` is (git, flock, the gates): it decides nothing the spec does not already say about main, and its decisions are not yet replayed through the spec.

## Slices and retirement
1. single-commit mode, its test (`scripts/test_land_direct.sh`), this document, the brief (done here); workers use it from the next brief on.
2. spec: the batch step (unwired). 3. spool, cycle, bisect, `--stats`, certificate for direct commits (`scripts/certify.py`: a `Base-Certificate:` for a commit whose delta cannot touch it).
4. contract: retire the PR path (`scripts/land`, `scripts/deliver-pr`, the landing Action, `docs/ci/`) once nothing references it (delete only at zero references; a decision of its own).

## Consequences
After a landing the worker's branch still holds its pre-rebase commits (main has the rebased copies): start the next task from a fresh worktree off `origin/main`.
No GitHub-side review or PR event exists any more; the gates are the whole review. Main is protected only by the gates, the hold marker, red-check and the freeze/revert watchdog.
