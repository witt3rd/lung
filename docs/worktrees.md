# Worktree discipline (Worktrunk)

Every lung change, by a person or an agent, is made in its own git worktree, created and removed with
[Worktrunk](https://worktrunk.dev) (`wt`) and landed direct to `main` with `.land/land-direct` (decision 0012). The primary
clone (`~/src/witt3rd/lung`) stays on `main` and is never edited by hand; it only moves when a worktree lands. `wt` is
installed on every host by fleet-ops (pacman `worktrunk` on Arch, mise on the gb10 twins, with its fish integration), not
pinned here; `scripts/wt` runs it with lung's layout, so worktrees live in `~/src/witt3rd/lung.wt/<branch>` (fleet-git's
house rule).

## The loop
```
scripts/wt switch -c agent/<task>   # new branch + worktree; pre-start seeds traced build artifacts
cd ~/src/witt3rd/lung.wt/agent-<task>
...edit, build, commit small...
.land/land-direct --validate HEAD  # review the exact validated candidate before publication
.land/land-direct --expected-base BASE --push SHA
# After confirming the recipient, check the originating worktree(s) from the primary clone:
scripts/wt list
scripts/wt remove --foreground --no-hooks --no-delete-branch agent/<task>  # only the verified clean copy
```
Landing retires the lander's scratch checkout, **not the author's worktree**. The creator owns retirement, including any separate build-host copy. Check the exact commit on the recipient, local changes (including ignored material), earlier unlanded heads, current users and claims. Keep ambiguous or unlanded work. Confirm the directory and registration are gone; a clean status alone does not establish delivery. Do not use `wt merge` or the historical PR workflow below.

For ordinary worker runs with a recorded checkout and base, `lung-work` verifies absence on disk and in Git after removal. If it cannot confirm retirement it retains scratch and the run record. Resolve the cause before reaping again; check recipient state independently before considering a retry. A missing checkout record cannot prove a checkout never existed.

`.config/wt.toml` runs the existing `.land/land.d/prepare` hook synchronously. A second call by the worker skips populated directories. A missing warm snapshot leaves a cold build; Lake still validates dependencies.

| Hook | What lung runs | Why |
|---|---|---|
| `pre-start` | `.land/land.d/prepare` | Seed root and vendored build directories from one host snapshot. Never race a background copy of the primary checkout or copy its path-dependent Lake configuration. |
| `pre-merge` | `scripts/tier1.sh` | on the `scripts/wt merge` path nothing reaches main without Tier 1; a failure aborts the merge (`scripts/land-direct` runs Tier 1 itself) |
| `post-merge` | `scripts/tier2.sh` (background, on main) | the slow independent re-check; a failure on main means revert, then fix in a worktree: `scripts/tier2-revert.sh <sha>` re-runs the failing step on that commit in a scratch worktree, then on main's tip (a later commit fixed it: nothing is reverted), bisects the first bad commit and, only for a commit that is still the cause, pushes `revert/tier2-<sha>` and opens a revert pull request that a person (or the CI `watchdog` job, `scripts/tier2-watchdog.sh`) merges on GitHub: no lung lander takes part, and no work lands through it (`--dry-run` stops before the push); runs are serial (one at a time: overlapping runs hide which merge broke main) and a later commit is not judged while the halt ref is set. The halt is opt-in and is not a gate: with `TIER2_HALT=1` a failure also pushes the ref `halt/tier2`, `scripts/tier2-revert.sh --halted` reports it (exit 1 = halted) and `--clear` deletes it once main is green. The halt ref and the watchdog's `tier2-freeze` marker are read by no lander (decision 0020: the owner's `--hold` is the only stop) |

## Landing direct: `scripts/land-direct [--dry-run] [--check] [<rev>]`
The workers' path (decision 0012: no pull requests; decision 0020: no lock either, any number of landers run at once, each
in its own run directory, and git's refusal of a push that is not a fast-forward is the arbiter): fetch, rebase the local
commits onto `origin/main` in this run's own scratch worktree (`<git-dir>/lung-land-direct/run.<pid>.<random>/wt`, removed at
exit; a run leaves only its logs after a failure), regenerate, F3 (`scripts/baseline-monotone.py`) and (protected set
touched) `scripts/gate-diff-improving.sh`, the relabel-attack suite when a gate-defining file is touched, Tier 1 on the
rebased combination, then a plain fast-forward `git push origin <sha>:main` (never forced; main moved during Tier 1 or under
the push = rebase and validate again, at most `LAND_ATTEMPTS` (30) attempts within `LAND_DEADLINE` (900 s), each on its own
pinned base commit `LAND_BASE_REF`). Exit codes `0` landed, `1` stopped, `2` bad input, `11` conflict (resolve it yourself),
`12` gate-diff, `13` Tier 1 fails (nothing lands), `14` held, `16` standing grant refused, `17` main moved faster than the
lander could validate (nothing landed: run it again); the last stdout line is JSON; every run appends to
`<git-dir>/land-direct.metrics.jsonl`. Self-test: `scripts/test_land_direct.sh`.

## The PR lander `scripts/land` is RETIRED
Lung has no pull requests (decision 0012): `scripts/land`, the landing Action (`scripts/action-lander`,
`.github/workflows/delta-evaluator.yml`) and their self-tests' cases are deleted (decision 0020), and the `land.lock` the PR
lander took went with it: no lander takes a lock any more (the lease, the queue `scripts/land-queue` and `--group` are
deleted too). The test scripts `test_land.sh`, `test_action_lander.sh`, `test_delta_workflow.sh` stay as tombstones that
guard the deletion. `LungSpec.Lander` (the proved decision logic of the PR lander) stays as an unwired spec module, replayed
by `lung-check --replay-land`. `scripts/deliver-pr` (the steward's delivery step, named by `LungSpec.StewardPlan`) is NOT
retired here: it is part of the spec'd steward.

**Red main (decision 0020).** `scripts/red-check` and the known-flaky rerun are deleted: `scripts/land-direct` reads no CI
and a red main does not stop landing. A Tier 1 that fails only with failures the bare base also has (the runner's
`FAIL scripts/test_X.sh` lines, `LAND_FAIL_PATTERN`; one extra whole-suite run on the base, only then) lands, flagged
`inherited_red` in the metrics line; a new failure, or one that prints no such line (a gate), stops it (13). Landing stops
only for the owner's `--hold` (a named owner and an expiry). The Tier 2 watchdog still reverts
(`scripts/tier2-watchdog.sh`); its freeze marker and label are no longer read by any lander.
**What is proved and what is trusted.** The decision logic of the retired PR lander is `LungSpec.Lander.step`
(`spec/LungSpec/Lander.lean`, agentic-delta-proofs section 8): one writer, never land onto a red main (only the declared fix,
`is_fix`, lands while main is red or frozen), every landing justified by a certificate or a passed delta check on the main
it landed onto, a freeze ends only by a revert or a fix landing; all proved. It is an unwired spec module now:
`scripts/land-direct` makes the same decisions in shell (git and the gates; it reads no CI, opens no PR and holds no lock of its own) and its run log is not
replayed through `step` any more (`lung-check --replay-land FILE` still replays any log handed to it). What the script
decides is checked by its self-test (`scripts/test_land_direct.sh`) and the soak and acceptance scripts, not by the spec:
the shell stays thin and unverified (`docs/trust-ledger.md`).

## The owner's landing rule as a tool: `scripts/gate-diff-improving.sh <base> <head>`
A change that touches the gate-defining set lands only if its gate-file diff is purely improving. The script decides from the merge base: numeric baselines may only move in their improving direction (table `RULES` in the script; an unknown key fails; a target may not rise or go), `scripts/tier1.sh` may only gain lines (no removed or changed line, no `|| true`/`exit 0`-style weakening), the lists and gate source fail on any change, generated files pass only when the ledger moved improving or was re-rendered from its changed source. One line per file, a final PASS/FAIL, exit 0/1. Self-test: `scripts/test_gate_diff_improving.sh`. It does not replace `scripts/protected-set.sh` (the wider set); `scripts/land-direct` runs it with `--suite-judged` when the protected set is touched.

## A gate change is judged by attacks, not by the owner: `scripts/relabel-attacks.sh`
There is no human reviewer, and the gate review (G6) showed every gate can be satisfied by relabeling. A change that touches the gate-defining set (`scripts/gate-diff-improving.sh --touched <base> <head>` prints it: gate sources, lists, baselines, `tier1.sh`, the lander) is therefore judged by **mechanical** checks that `scripts/land-direct` runs before Tier 1: (a) `gate-diff-improving.sh --suite-judged` (tier1.sh may only gain plain steps: one command or a `[ test ] || { echo ..; exit 1; }` guard; a baseline only improves; the protected list only grows), (b) `scripts/baseline-monotone.py` (a list line or baseline raise needs an approval already on main), (c) the **relabel-attack suite**: each attack of the G6 review (`scripts/attacks/NN-name.sh`: a small patch and the gates that must refuse it) is applied, one at a time, to a scratch clone of the *proposed* tree and the *proposed* gates must refuse it; one that passes refuses the change (exit 12). The suite that judges is the lander's (main's) copy, so a proposal cannot weaken its own judge; an attack of the suite missing from the tree fails. Every attack has a CONTROL (the gate passes on the unattacked tree: a gate that fails for another reason is `BROKEN`, not "refused") and the suite has its own negative self-test (`scripts/test_relabel_attacks.sh`: with the gate an attack relies on replaced by a stub that always succeeds, the suite FAILS; the pre-F2 closure gate is let through by the hidden-names attack). Only a diff that touches the set pays the suite's seconds (`scripts/relabel-attacks.sh --no-lean` skips the attacks that need `lake`). To add an attack: a file `scripts/attacks/NN-name.sh` (see `lib.sh`); to rename or move a gate an attack names, expand-and-contract (keep the old name until main's attacks name the new one).

## A test that fails only in CI
Tier 1 runs the test scripts in parallel (`.land/tool/bin/run-tests-parallel`) on a 4-core runner with bash 5.2 (Ubuntu); a developer machine has more cores and
bash 5.3 (Arch). A test that passes alone and fails there is a bug in the test. Reproduce before fixing (a stress step in Tier 1 would be too slow):
```
mise exec -- taskset -c 0-3 .land/tool/bin/run-tests-parallel $(scripts/list-tests.sh)   # CI's cores and parallelism
for i in $(seq 30); do taskset -c 0-3 bash scripts/test_core_chief.sh || break; done                                                   # one script, 30 times
```
Read the FAILING ASSERTION in the CI log first (`gh run view ID --log-failed`; an old attempt: `gh api repos/OWNER/REPO/actions/runs/ID/attempts/1/logs`): a wall-clock timeout that a loaded runner exceeds
reproduces at once with a slow shim, no load needed. The `serial` group of `scripts/tier1.sh` (the Tier 2 scripts and the two tombstones that guard the retired lander and the retired red check) runs after the parallel batch. A flake that cannot be fixed at once goes on `scripts/known-flaky.txt` (owner, expiry
within 7 days, root-cause issue), and `scripts/lint-known-flaky.sh` (Tier 1) keeps the list well-formed; entries are debt. Nothing reruns a listed test any more: the rerun went with `scripts/red-check` (decision 0020), and the list is empty.
Known causes: a fixed sleep instead of waiting on a readiness signal; a port or temp dir shared between scripts; and `kill $!` of a backgrounded *function*:
bash 5.3 execs its last command, so `$!` is the program; bash 5.2 does not, so `$!` is a wrapper subshell, the program lives on (holding its journal lock) and
the next step fails (the chief's orphan section, fixed by `CHIEF_EXEC=exec`). Start such a process with `exec` so that `$!` is the program itself.
Also: a wall-clock assertion on a parallelism or ordering claim (`SECONDS` has whole-second granularity, so a 1.1 s run reads as 2 s; and a fixed `sleep` before "the other
process is now running" is a guess): make the processes rendezvous on a file (`scripts/test_run_parallel.sh`), or wait until the mock model has *received* the request
(`MOCK_ARRIVE`, `mock_wait_arrivals` in `scripts/mock-serve.sh`).

## Why this discipline
- **Isolation**: parallel agents cannot step on each other's files, builds or half-edited proofs.
- **The gate is the merge**: Tier 1 is a `pre-merge` hook on the `wt merge` path and the lander runs it again on the rebased combination, so it cannot be skipped by forgetting.
- **Cheap to throw away**: a worktree is disposable; a failed attempt is `wt remove`, not a cleanup of main.
- **Agent safety**: the lung agent works in a throwaway worktree inside a jail; the harness, not the agent, commits
  and merges (see `scripts/task`), and only the lander's own files are mounted read-only to it.

## Agents: `scripts/task`
`scripts/task <id> "<prompt>" [--land]` runs lung's own agent on a task: it makes the worktree with `scripts/wt`, runs
the agent in the Python jail with the worktree as its workspace, and then the **harness** (not the agent) commits.
Only the lander's own files and the signing keys (`scripts/protected-paths.txt`, read by `scripts/task`) are mounted read-only to the
agent (`LUNG_JAIL_PROTECT`); it edits the spec, impl, scripts, docs and `AGENTS.md` like any other change. It may not finish until the finish check
(`scripts/gate-finish.py --jail`: the checks the diff selects that the jail can judge, never Tier 1, which cannot go green there) passes and it
changed something (`LUNG_VERIFY`, `LUNG_REQUIRE_CHANGE`). After the finish the harness runs the same check outside the jail and says so: `scripts/task`
exits 0 only when it passed (1 failed, 3 could not be judged), and the commit is made either way (docs/decisions/0020-finish-check.md). Without `--land` the commit waits on its branch
for review; with it, `scripts/task` runs `scripts/wt merge` (Tier 1 again as the `pre-merge` hook, then the hook's own push of `main`): the harness's own path, not the workers' (`scripts/land-direct`).

## Rules
1. Never commit on `main` in the primary clone, and never check a feature branch out there.
2. One worktree per task; branch names `agent/<task>` (agents) or `feat/<topic>` (people).
3. Land only with `scripts/land-direct` (not `git merge`/`git push origin main`). Never merge anything yourself, never `scripts/wt merge`, never push `main`.
4. A change that touches the protected set (`scripts/protected-paths.txt`: the spec, substrate, gates and their baselines, hooks, workflows, `AGENTS.md`) waits for the owner: with no pull requests (decision 0012) that is the owner's one-time approval of that exact diff, already on `main` in `scripts/protected-approvals.txt` (`scripts/protected-approvals.sh`, decision 0019), or the owner landing it. `scripts/protected-set.sh <base> <head>` lists what a change touches (exit 1 if any) and is how the lander decides.
5. A ratchet baseline may not move in the bad direction against `origin/main` (Tier 1 and `scripts/land-direct` run `scripts/baseline-monotone.py` on the merge-base copy) unless `scripts/baseline-approvals.txt` **on main** already holds the exact line (`file | key | from | to | reason | date`): approval-before-use, so a change cannot approve its own rise. Gate-defining files are judged by the relabel-attack suite (above), not by an owner's review.

Each worktree is removed with `scripts/wt remove` once its commits have landed: `scripts/land-direct` lands commits, it does not remove worktrees.
