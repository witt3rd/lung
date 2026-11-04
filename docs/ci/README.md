# The event-driven lander (GitHub Action)

**Status: OBSERVE.** Merged, it computes and comments decisions and merges nothing, until it has agreed with the agent lander's real result on 10 consecutive PRs and the owner sets `LUNG_LANDER=action`.

`.github/workflows/delta-evaluator.yml` wires GitHub events to `scripts/action-lander`; every decision is in that script (and tested offline by `scripts/test_action_lander.sh`),
none in YAML. Design source: `~/donald-azkg/agentic-delta-proofs-action.md` and `agentic-delta-proofs.md`, with the review's fixes to the sketch.
It exists because the agent lander stalls repeatedly: a lander that is an event-driven job on GitHub's own infrastructure cannot be forgotten, wedged in a pane or out of context.

## The switch (repo variable `LUNG_LANDER`) and observe mode

| `LUNG_LANDER` | The Action | `scripts/land` run by hand |
|---|---|---|
| unset, or anything but `action` (**the default: OBSERVE**) | computes the decision the engine would reach (`scripts/land --dry-run`: every check, the rebase on a scratch worktree, Tier 1 on the speculative combination; one JSON line, nothing pushed, nothing merged) and **comments it** on the PR (once per head + main) and in the run summary. It merges nothing, pushes nothing, dispatches nothing, changes no label | lands as ever (the agent lander is the lander) |
| `action` (**ACTIVE**) | the lander: merges, dispatches CI, takes `ready` off a refused PR | **refuses** unless `--fallback` (the Action is down); `--dry-run` is never refused; `LAND_NONINTERACTIVE=1` is the Action's own call |

Two landers merging would be worse than none, so **no merge is reachable in observe mode**: the only call of the engine without `--dry-run` sits behind `[ $active = 1 ]` in `scripts/action-lander`;
`scripts/test_action_lander.sh` is the negative self-test (with a stub engine that records every call, and again with the real `scripts/land` against a gh shim: no `gh pr merge`, `gh pr edit`,
`gh workflow run`, no push, branch and main unchanged, the engine only ever with `--dry-run`; and a mutation that lets the guard through is caught).
The env var `LUNG_LANDER` overrides the repo variable for `scripts/land` (an unreadable variable counts as observe, with a warning: the lander must not stall on a missing scope).

### The flip: 10 agreements, then the owner sets `LUNG_LANDER=action`
When the agent lander merges a PR, the Action's next run (the cheap `plan` step, no toolchain) compares **the Action's decision for that PR's merged head** (its last decision comment, marker
`<!-- lung-action-decision head=<sha> main=<sha> decision=land|stop -->`) with the real result (merged) and appends one comment to the issue **"Action lander agreement log"** (created on first use):
`PR #N: Action decision land vs land result merged: agree` (or `disagree` when it would have stopped). A merge the Action never decided is not counted either way. The run summary shows the
streak ("agreement streak: k consecutive agreements") and says `READY TO FLIP` at 10 (`ACTION_FLIP_AFTER`); a disagreement resets it. Then: `gh variable set LUNG_LANDER --body action`.
The agent lander retires after the flip; `scripts/land --fallback N` remains for an Action outage. Back out with `gh variable delete LUNG_LANDER`.

## Events

| Event | Does |
|---|---|
| `pull_request_target` opened / synchronize / labeled `ready` | `plan pr N`, then `action-lander pr N` with `HEAD_SHA` = the head the event named (a newer push supersedes it). `pull_request_target`, not `pull_request`: the workflow definition and the scripts come from **main**, the checkout is `ref: main`, never the PR's merge ref. The PR's own code runs only inside `scripts/land`'s Tier 1, on a branch of this repository carrying `ready` (forks are skipped) |
| `workflow_run` (`ci` completed on main) | `plan drain`, then `drain` |
| `schedule` `*/5 * * * *` | `drain`: decides (observe) / lands (active) the **oldest** PR labeled `ready` whose `tier1` check on its head is green. A concurrency group keeps one *pending* run, so some events are dropped while the lander is busy: the clock is what loses none. (`workflow_run` fires when the whole `ci` run, Tier 2 included, completes; a landing does not wait for it: only a red Tier 1 or a Tier 2 freeze stops the next one) |
| `workflow_dispatch` (`pr` input) | `pr N`, or `drain` when empty |

Every run starts with the cheap **plan** step (checkout, `bash`/`gh`/`jq` only): it records agreements and says `work=yes|no`; the toolchain steps (mise, cache, bubblewrap, Tier 1) run only when there is a decision to compute (observe: a ready PR with none yet for its head on this main) or a landing to make (active).

## What it decides, in order (the nine fixes; observe reports the same decision, active acts on it)

1. **Single writer.** `concurrency: group: delta-lander, cancel-in-progress: false`; plus `scripts/land`'s own mutex. A queued run is never cancelled (it could die between merge and CI dispatch).
2. **Tier 2 must run on main** although a `GITHUB_TOKEN` push triggers no workflow: no PAT. When active, the Action merges through the API (`gh pr merge --squash --match-head-commit`, via `scripts/land`) with `GITHUB_TOKEN`, then **dispatches `ci.yml` on main** (`workflow_dispatch` is exempt from the no-recursion rule). Every Action run also dispatches CI if main's HEAD has no CI run (a lost dispatch heals). `ci.yml` gains `workflow_dispatch`; a dispatched run is judged like a push (tier2, watchdog, a per-commit concurrency group that is not cancelled); the watchdog re-dispatches CI after it merges its revert.
3. **Freeze-on-red** by `scripts/red-check`, the one definition (shared with `scripts/land`): *red* = the `tier1` job of main's latest completed `ci.yml` run failed; *frozen* = its `tier2` job failed (marker; a green Tier 2 clears it); a `fix(ci):` / `fix(tests):` / `revert` PR passes both; gh unreachable = stop. Jobs are read by name, no recursive filter. `red-check` lists runs of **both** events (`push` and `workflow_dispatch`: the active Action's merge triggers no push run, its dispatched CI is the run that counts). `RED_CHECK` (a command) replaces it in the self-test only.
4. **Interaction step = Tier 1 on the speculative combination**: the determinism lints run at once on `main ⊕ head` (fail fast), then `scripts/land` rebases onto main HEAD and runs `scripts/tier1.sh` on it. `LUNG_SELECT=1` (repo variable) is passed on only when `scripts/select-tests.sh` exists, so the full Tier 1 runs until the import-graph selection lands.
5. **Squash, linear history**: `scripts/land` (the same code the agent lander runs), called with `LAND_NONINTERACTIVE=1`.
6. **The certificate is self-asserted.** `Certificate-Status: PASS` is read as a claim and skips nothing. `diff_hash` is recomputed (sha256 of `git diff --binary --no-ext-diff --no-renames --full-index <merge-base> <head>`, the bytes of `scripts/certify.py`); a claimed `Certificate-Diff-Hash` that differs, a `Certificate-Base` that is not an ancestor, or a claimed non-PASS is refused; Tier 1 on the combination is the verdict.
7. **The PR head sha is explicit** (the event's `head.sha`, never the merge ref), checked against the branch, and handed to the engine as `LAND_EXPECT_HEAD` (the engine stops if the branch moved); `fetch-depth: 0` (a shallow clone cannot rebase or push).
8. **Gate-defining PRs** (`scripts/protected-set.sh` touched): `scripts/gate-diff-improving.sh` must PASS; the relabel-attack suite (`scripts/test_relabel_attack.sh`) runs on the combination when it exists; a protected file that no gate judges (`spec/`, `.github/workflows/`, ...) lands only with an APPROVED review by the repository **owner** on that exact head, else the PR waits (label kept).
9. **Triggers**: as in the table.

In ACTIVE mode a PR refused for its own fault gets a comment and loses `ready` (so the queue never retries it every five minutes); re-add `ready` after fixing, or land it with `scripts/land --fallback N`.
A transient stop (red main, lock, gh down, `main moved three times`) keeps the label: the next drain retries. In OBSERVE mode a refusal is only a `stop` decision comment; no label is touched.

## Installing / what it needs

No secret. The job declares `permissions: contents: write, pull-requests: write, issues: write (the agreement log), actions: write, checks: read`; the repository must allow Actions to run and `main` must stay unprotected
(or let the Actions identity merge): checked on 2026-11-04, `gh api repos/witt3rd/lung/branches/main/protection` is 404. Repo variables: `LUNG_LANDER` (the switch; leave unset to observe), optional `LUNG_SELECT=1`.
Pushes of `.github/workflows` files need the workflow scope: the lander (a `GITHUB_TOKEN`) can never push a PR that changes a workflow file, which is in the protected set anyway: those are the owner's.

## Honest limits

* **Not run on a runner.** The workflow has `actionlint` clean and its decision logic runs end to end offline (the real `scripts/land` and real `jq` filters against a gh shim), but no GitHub runner has executed it: the observe period (it needs no setting) is its field test. `MISE_TRUSTED_CONFIG_PATHS` (the scratch worktree under `.git/`) and the `.lake` cache hand-over to it are the two parts most likely to need a tweak.
* Tier 1 of a PR runs that PR's code with `GH_TOKEN` in the environment (as the agent lander ran it with the agent's token). Mitigations: same-repo branches only, `ready` needs write access, the workflow and engine come from main. A hostile collaborator with write access is outside the model.
* Concurrency keeps one pending run: bursts rely on the 5-minute drain.
* Tier 2 of a landing is dispatched, not awaited: a Tier 2 red freezes main and the watchdog reverts, as before.
