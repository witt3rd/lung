# Worktree discipline (Worktrunk)

Every lung change, by a person or an agent, is made in its own git worktree, created and landed with
[Worktrunk](https://worktrunk.dev) (`wt`). The primary clone (`~/src/witt3rd/lung`) stays on `main` and is never
edited by hand; it only moves when a worktree lands. `wt` is installed on every host by fleet-ops (pacman `worktrunk` on Arch, mise on the gb10 twins, with its fish integration), not pinned here; `scripts/wt` runs it with lung's
layout, so worktrees live in `~/src/witt3rd/lung.wt/<branch>` (fleet-git's house rule).

## The loop
```
scripts/wt switch -c agent/<task>   # new branch + worktree; the post-start hook copies the .lake build cache
cd ~/src/witt3rd/lung.wt/agent-<task>
...edit, build, commit small...
scripts/land-direct                 # commits land direct to main through the one coordinator (docs/decisions/0012-land-direct.md); no branch is pushed, no PR is opened
scripts/wt list                     # every worktree with its status
scripts/wt remove                   # abandon one (never destructive without consent)
```
`.config/wt.toml` holds the hooks, `.worktreeinclude` the cache to copy.

| Hook | What lung runs | Why |
|---|---|---|
| `post-start` | `wt step copy-ignored` | `.lake/` is copied (reflinked where the filesystem allows): a new worktree builds in seconds, not minutes |
| `pre-merge` | `scripts/tier1.sh` | nothing reaches main without Tier 1; a failure aborts the merge |
| `post-merge` | `scripts/tier2.sh` (background, on main) | the slow independent re-check; a failure on main means revert (`scripts/tier2-revert.sh <sha>` runs tier2 on that commit in a scratch worktree and, only if it fails, pushes `revert/tier2-<sha>` and opens a revert PR; `--dry-run` stops before the push; a failure also halts merging by pushing the ref `halt/tier2`: whatever merges must first pass `scripts/tier2-revert.sh --halted` (exit 1 = halted), and a person clears it with `--clear` once main is green; runs are serial (lock) and a later commit is not judged while halted; it is not a gate: halting is opt-in, `TIER2_HALT=1`), then fix in a worktree; in CI the `watchdog` job (`scripts/tier2-watchdog.sh`) does this on its own when Tier 2 fails on a push to main |

## Landing direct: `scripts/land-direct [--dry-run] [<rev>]`
The workers' path (decision 0012: no pull requests). With no lock (any number of landers run at once, each in its own run directory; `scripts/land` still takes `<git-dir>/land.lock` among PR landers until it is retired): `scripts/red-check`, fetch, rebase the local commits onto `origin/main` in this run's own scratch worktree (`<git-dir>/lung-land-direct/run.<pid>.<random>/wt`, removed at exit; a run leaves only its logs after a failure), regenerate, F3 and (protected set touched) `scripts/gate-diff-improving.sh`, Tier 1 on the rebased combination, then a plain fast-forward `git push origin <sha>:main` (never forced; main moved during Tier 1 or under the push = rebase and validate again, at most `LAND_ATTEMPTS` (30) attempts within `LAND_DEADLINE` (900 s), each on its own pinned base commit `LAND_BASE_REF`). Exit codes `0` landed, `1` stopped, `2` bad input, `10` red, `11` conflict (resolve it yourself), `12` gate-diff, `13` Tier 1 fails (nothing lands), `14` held, `16` standing grant refused, `17` main moved faster than the lander could validate (nothing landed: run it again); the last stdout line is JSON; every run appends to `<git-dir>/land-direct.metrics.jsonl`. Self-test: `scripts/test_land_direct.sh`.

## The retiring PR lander: `scripts/land <pr-number|branch>`
The single landing step (trunk-based development: PRs do not wait). Under a mutex (one lander at a time; a second waits): print the protected-set result (touching it is allowed when every gate passes), fetch, rebase the PR branch onto `origin/main` in a scratch worktree (`<git-dir>/lung-land/wt`, warm `.lake`).
A rebase conflict only in `scripts/generated-paths.txt` (the committed baselines and `docs/proof-ledger.md`, which every PR rewrites) takes main's version and regenerates it with the gates' own `--write` (`scripts/regen-baselines.sh`: improvements only; a gate that is worse than main's baseline stops the landing, because a worsening is a re-base with a recorded target made by the PR's author). Any other conflict stops and names the files.
Then `scripts/tier1.sh` (the script CI runs), `git push --force-with-lease`, then it waits until GitHub's PR head IS the pushed sha (`gh pr view --json headRefOid`, every `LAND_SYNC_INTERVAL`=5 s up to `LAND_SYNC_TIMEOUT`=180 s; GitHub's own Tier 1 on the new head is not a landing condition, only the head's arrival is) and only then `gh pr merge --squash --match-head-commit`; a head that never syncs (the stale-head stall) closes the PR and recreates it from the same branch automatically, then lands that one. Then one line: PR, sha, Tier 1 seconds, handler mass vs target, merged. Tier 2 is not a gate for the next merge: it runs on main afterwards, and when it fails the CI `watchdog` job (`scripts/tier2-watchdog.sh`) re-runs the failing Tier 2 step (parsed from the run log; `scripts/tier2.sh --only <step>`) on main's tip: if it passes there a later commit fixed it and nothing is reverted (the `fix: <sha>` issue is closed "fixed by <sha>"); if not, the first bad commit since the last green main is bisected and reverted (not necessarily the failing commit, not main's tip), the revert PR merged and the issue `fix: <sha>` opened with the label `tier2-freeze`. That label (and the file `lung-tier2-freeze` in the git common dir, written by `scripts/tier2-revert.sh`) FREEZES landing: `scripts/land` refuses every PR that is not the fix or the revert (`fix:`/`revert:` title, `revert/tier2-*` branch, `LAND_FIX_FOR_RED=1`) until a commit reverting it is on main or Tier 2 is green on main (`scripts/tier2-revert.sh --frozen` lifts it by itself; the CI `thaw` job and `--thaw` do too). Re-runs reuse an existing revert branch and issue. Self-tests: `scripts/test_land.sh` (the lander, `scripts/red-check` and the engine contract below), `scripts/test_tier2_watchdog.sh`.

**The lander is an engine** for a non-interactive caller (the landing Action, `docs/ci/`) as well as a person. Exit codes: `0` landed, `1` stopped (merge refused, main kept moving), `2` bad input, `10` blocked: main is red (or unknowable), `11` conflict only the author can resolve, `12` gate-diff fails (a baseline is worse than main's), `13` Tier 1 fails, `14` held (main frozen: Tier 2 failed), `15` lander busy. The **last line of stdout is JSON**: `{"pr","sha","tier1_seconds","handler_mass","specified_share","result","exit"}` (`null` where not yet known; `result` is `landed|blocked-red|conflict|gate-diff|tier1|held|busy|error`). `LAND_NONINTERACTIVE=1` never waits for the mutex forever: at most `LAND_LOCK_WAIT_MINUTES` (default 10), then exit 15 "lander busy".
**`scripts/red-check [--pr N] [--title T]`** is the one definition of a red main, called by `scripts/land` and by the Action: the tier1 job of main's *latest* push run failed (exit 10), read even while that run is still in progress (Tier 2 keeps it open ~8 min after Tier 1 is done): tier1 success is green, whatever tier2 is doing; a tier1 not finished yet (or absent) is polled for `RED_TIER1_WAIT`=60 s (every `RED_TIER1_POLL`=10 s) and then proceeds, never blocking (the lander's own Tier 1 is the gate); an unreachable `gh` is 10; a tier2 failure of the latest *completed* push run sets the freeze marker (exit 14: only a fix/revert PR passes) and a green tier2 clears it; a fix is `LAND_FIX_FOR_RED=1` or a `fix(ci):`/`fix(tests):`/`revert` title.
**What is proved and what is trusted.** What land decides is `LungSpec.Lander.step` (`spec/LungSpec/Lander.lean`, agentic-delta-proofs section 8): one writer, never land onto a red main (only the declared fix, `is_fix` in the script, lands while main is red or frozen), every landing justified by a certificate or a passed delta check on the main it landed onto, a freeze ends only by a revert or a fix landing; all proved. That the script performs the action the spec returns is trusted, and checked: each decision is a JSON line (`{"event":..,"action":..}`) in `<git-dir>/land.decisions.jsonl` (`LAND_LOG`), and `lung-check --replay-land FILE` replays it through `step` (Tier 1 does, on the log `scripts/test_land.sh` makes the real script write; mutated logs must fail). The shell (git, gh, flock) stays thin and unverified: `docs/trust-ledger.md`.

## The owner's landing rule as a tool: `scripts/gate-diff-improving.sh <base> <head>`
A PR that touches the gate-defining set may be landed by the caretaker only if its gate-file diff is purely improving. The script decides from the merge base: numeric baselines may only move in their improving direction (table `RULES` in the script; an unknown key fails; a target may not rise or go), `scripts/tier1.sh` may only gain lines (no removed or changed line, no `|| true`/`exit 0`-style weakening), the lists and gate source fail on any change, generated files pass only when the ledger moved improving or was re-rendered from its changed source. One line per file, a final PASS/FAIL, exit 0/1. Self-test: `scripts/test_gate_diff_improving.sh`. It does not replace `scripts/protected-set.sh` (the wider set).

## A gate change is judged by attacks, not by the owner: `scripts/relabel-attacks.sh`
There is no human reviewer, and the gate review (G6) showed every gate can be satisfied by relabeling. A change that touches the gate-defining set (`scripts/gate-diff-improving.sh --touched <base> <head>` prints it: gate sources, lists, baselines, `tier1.sh`, the lander) is therefore judged by **mechanical** checks that `scripts/land-direct` (and `scripts/land`) runs before Tier 1: (a) `gate-diff-improving.sh --suite-judged` (tier1.sh may only gain plain steps: one command or a `[ test ] || { echo ..; exit 1; }` guard; a baseline only improves; the protected list only grows), (b) `scripts/baseline-monotone.py` (a list line or baseline raise needs an approval already on main), (c) the **relabel-attack suite**: each attack of the G6 review (`scripts/attacks/NN-name.sh`: a small patch and the gates that must refuse it) is applied, one at a time, to a scratch clone of the *proposed* tree and the *proposed* gates must refuse it; one that passes refuses the change (exit 12). The suite that judges is the lander's (main's) copy, so a proposal cannot weaken its own judge; an attack of the suite missing from the tree fails. Every attack has a CONTROL (the gate passes on the unattacked tree: a gate that fails for another reason is `BROKEN`, not "refused") and the suite has its own negative self-test (`scripts/test_relabel_attacks.sh`: with the gate an attack relies on replaced by a stub that always succeeds, the suite FAILS; the pre-F2 closure gate is let through by the hidden-names attack). Only a diff that touches the set pays the suite's seconds (`scripts/relabel-attacks.sh --no-lean` skips the attacks that need `lake`). To add an attack: a file `scripts/attacks/NN-name.sh` (see `lib.sh`); to rename or move a gate an attack names, expand-and-contract (keep the old name until main's attacks name the new one).

## A test that fails only in CI
Tier 1 runs the test scripts in parallel (`scripts/run-tests-parallel.sh`) on a 4-core runner with bash 5.2 (Ubuntu); a developer machine has more cores and
bash 5.3 (Arch). A test that passes alone and fails there is a bug in the test. Reproduce before fixing (a stress step in Tier 1 would be too slow):
```
mise exec -- taskset -c 0-3 scripts/run-tests-parallel.sh $(scripts/list-tests.sh)   # CI's cores and parallelism
for i in $(seq 30); do taskset -c 0-3 bash scripts/test_core_chief.sh || break; done                                                   # one script, 30 times
```
Read the FAILING ASSERTION in the CI log first (`gh run view ID --log-failed`; an old attempt: `gh api repos/OWNER/REPO/actions/runs/ID/attempts/1/logs`): a wall-clock timeout that a loaded runner exceeds (the lander's PR-head sync, `scripts/test_land.sh`)
reproduces at once with a slow shim, no load needed. The tests of the lander (`serial` in `scripts/tier1.sh`) run in the runner's SERIAL group, after the parallel batch. A flake that cannot be fixed at once goes on `scripts/known-flaky.txt` (owner, expiry
within 7 days, root-cause issue): `scripts/red-check` reruns main's failed Tier 1 once for a listed test; entries are debt, an expired one is a red.
Known causes: a fixed sleep instead of waiting on a readiness signal; a port or temp dir shared between scripts; and `kill $!` of a backgrounded *function*:
bash 5.3 execs its last command, so `$!` is the program; bash 5.2 does not, so `$!` is a wrapper subshell, the program lives on (holding its journal lock) and
the next step fails (the chief's orphan section, fixed by `CHIEF_EXEC=exec`). Start such a process with `exec` so that `$!` is the program itself.
Also: a wall-clock assertion on a parallelism or ordering claim (`SECONDS` has whole-second granularity, so a 1.1 s run reads as 2 s; and a fixed `sleep` before "the other
process is now running" is a guess): make the processes rendezvous on a file (`scripts/test_run_parallel.sh`), or wait until the mock model has *received* the request
(`MOCK_ARRIVE`, `mock_wait_arrivals` in `scripts/mock-serve.sh`).

## Why this discipline
- **Isolation**: parallel agents cannot step on each other's files, builds or half-edited proofs.
- **The gate is the merge**: Tier 1 is a `pre-merge` hook, so it cannot be skipped by forgetting.
- **Cheap to throw away**: a worktree is disposable; a failed attempt is `wt remove`, not a cleanup of main.
- **Agent safety**: the lung agent works in a throwaway worktree inside a jail; the harness, not the agent, commits
  and merges (see `scripts/task`), and `spec/` is mounted read-only to it.

## Agents: `scripts/task`
`scripts/task <id> "<prompt>" [--land]` runs lung's own agent on a task: it makes the worktree with `scripts/wt`, runs
the agent in the Python jail with the worktree as its workspace, and then the **harness** (not the agent) commits.
The governance surface (`spec/`, `substrate/`, `CODEOWNERS`, `AGENTS.md`, `scripts/`, `.config/`, `.github/`) is mounted read-only to the
agent (`LUNG_JAIL_PROTECT`), so it cannot edit a spec, weaken a gate or change a hook. It may not finish until the finish check
(`scripts/gate-finish.py --jail`: the checks the diff selects that the jail can judge, never Tier 1, which cannot go green there) passes and it
changed something (`LUNG_VERIFY`, `LUNG_REQUIRE_CHANGE`). After the finish the harness runs the same check outside the jail and says so: `scripts/task`
exits 0 only when it passed (1 failed, 3 could not be judged), and the commit is made either way (docs/decisions/0020-finish-check.md). Without `--land` the commit waits on its branch
for review; with it, `scripts/wt merge` runs Tier 1 again as the `pre-merge` hook and lands it.

## Rules
1. Never commit on `main` in the primary clone, and never check a feature branch out there.
2. One worktree per task; branch names `agent/<task>` (agents) or `feat/<topic>` (people).
3. Land only with `scripts/wt merge`, or `scripts/land` for a PR (not `git merge`/`git push origin main`).
4. A merge that touches `spec/` or `CODEOWNERS` goes through review (a PR), not `wt merge`, even with Tier 1 green. More generally, any change that touches the protected set (`scripts/protected-paths.txt`: the spec, substrate, gates and their baselines, hooks, workflows, `AGENTS.md`) waits for the owner; `scripts/protected-set.sh <base> <head>` lists what a change touches (exit 1 if any) and is how an auto-merger must decide.
5. A ratchet baseline may not move in the bad direction against `origin/main` (Tier 1 and `scripts/land` run `scripts/baseline-monotone.py` on the merge-base copy) unless `scripts/baseline-approvals.txt` **on main** already holds the exact line (`file | key | from | to | reason | date`): approval-before-use, so a PR cannot approve its own rise. Gate-defining files can still be edited by an owner-merged PR; that is the owner's word.

Each worktree is removed by `wt merge` after landing, or by `scripts/wt remove` when abandoned.
