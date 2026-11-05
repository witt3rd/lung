# 0017 The steward's standing grant: bounded, a data record, frozen by a revert or a red

Status: proposed, awaiting main's judgment (the grant record, its checker and its test are protected paths). Ruling that asks for it: MAIN, "STANDING GRANT: YES, bounded" (lane S).
Sources: `docs/decisions/0012-land-direct.md`, `docs/queue.md` (Landing), `spec/LungSpec/Delegation.lean` (tokens), `scripts/land-direct`, `scripts/chief-run`.

## Decision
Today a steward lands only with a per-ask token (`lung-agent grant PROJECT ASK merge`, the principal's channel). The standing grant lets lung's steward land changes to lung main through its own lander
(`scripts/land-direct`) **without a per-ask grant** when all five conditions hold. It changes nothing in `spec/`: the spec still asks for a token; the grant is the principal's *standing instruction to mint those tokens*,
checked again at landing time.

## The five conditions, and what enforces each
1. **No protected path.** The landing's whole diff (rebased onto main and regenerated, so the lander's own chore commit counts) touches nothing in `scripts/protected-paths.txt` as of main (`scripts/protected-set.sh`), nor in the checker's own
   **floor** (`FLOOR` in `scripts/standing-grant`: the grant, the checker and its test, the landers, red-check, the protected list and its judge, baselines and their approvals, the gate sources and lints, tier scripts, `spec/`, `substrate/`,
   `AGENTS.md`, `CODEOWNERS`, workflows, the trust ledger, chief-run, task and validate). The floor holds even if the list is loosened. Refused with exit 16; the principal's own judgment decides these changes, with the attack list.
2. **Full pipeline.** Nothing is skipped: the steward's validator, `scripts/land-direct` (red-check, rebase, regeneration, F3, Tier 1 on the rebased combination, fast-forward push), then `verify_ask` on main and CI read by the chief.
   The grant only supplies the authority token; it removes no step.
3. **No net allocation or handler-mass increase.** The gates enforce it, and the only way to move their baselines is a protected path (condition 1): a baseline rise is refused by the grant (a touched baseline) and by
   `scripts/baseline-monotone.py` / the closure gate in Tier 1. The grant adds no check of its own here.
4. **Caps stay.** The record states ceilings (`max_items`, `calls_per_hour`, `daily_calls`); the checker has its own hard ceilings in code (2, 300, 2400), so a wider record is invalid even if approved. At mint (chief-run's tick) the run's
   `LUNG_MAX_ITEMS` and `LUNG_CALLS_PER_HOUR` must be within the record, and the model calls logged in the last 24 h (`$LUNG_HOME/calls.log`, the breaker's log) under `daily_calls`; the same daily check runs at landing time. The breaker itself
   (300/hour, machine-wide) is unchanged. `scripts/weekly-line` reports the week's `landed by lung:` commit shas (commits whose `Agent-Run:` is a crew's task journal).
5. **A revert or a red freezes it.** `scripts/standing-grant sweep` (run by every mint and every landing) looks at the commits on main since the record landed (or since the principal last cleared a freeze) whose `Task-ID` is `<ask>-t<n>`
   (a steward's): a later commit that says `This reverts commit <sha>`, or a main CI run for such a sha whose `tier1` job failed, **freezes** it: the marker `$LUNG_HOME/authority/standing.frozen` is written and the tokens the grant minted
   are withdrawn (a per-ask token of the principal's stays). Frozen = nothing mints and no steward landing is accepted. An unreadable CI is "cannot tell" (exit 6): not a pass, not a freeze. Only `scripts/standing-grant unfreeze` clears it,
   and it refuses inside an agent (`LUNG_DEPTH`, `LUNG_ROLE`, `LUNG_FLEET_DIR`); the marker lives in `$LUNG_HOME/authority`, a directory no agent's jail can see. After an unfreeze only later events count.

## The record: `grants/standing.json`
One JSON object, canonical (sorted keys, two-space indent, one final newline), exactly these keys, nothing else:
`version` 1, `kind` "standing-grant", `grantee` "steward", `scope` "lung/main", `actions` exactly `["merge"]`, `max_items` (1..2), `calls_per_hour` (1..300), `daily_calls` (1..2400), `approved_by` "main".
Any other shape (an extra key such as a path exemption, another action, a larger number, a duplicate key, a non-canonical rendering) is **invalid**; the checker never reads the working tree, only the file as landed on `origin/main`.
The shipped values are `max_items 2`, `calls_per_hour 300`, `daily_calls 1500` (main's to change). `grants/`, `scripts/standing-grant` and `scripts/test_standing_grant.sh` are in `scripts/protected-paths.txt`.

## Who may change it, and the approval path
- **In the repo:** only a landing that touches the protected set, i.e. main's judgment with the attack list below. Never a steward's own landing (condition 1; the grant files are in the floor).
- **On a box:** the record is *inert* until the principal runs `scripts/standing-grant approve --digest <sha256 of the record>` on that box (writes `$LUNG_HOME/authority/standing.approved`; refuses inside an agent, and refuses a digest that is not the
  valid record's). A record whose digest differs from the approved one (an edit that did not go through this path) is *forged*: verify exits 5, nothing mints, every landing is refused. Enabling on chef is a separate order (fleet-ops); nothing here enables anything.

## Mechanism
- `scripts/chief-run`: when `standing.approved` exists, after the pre-check and before starting the chief, `scripts/standing-grant mint --project P ASK...` for exactly the asks the run works (new, up to the item cap, plus in flight),
  through `lung-agent grant P ASK merge` (the principal's channel; a token that already exists is never touched). Refused or failing = nothing minted, the steward holds the ask for the principal as before.
- `scripts/land-direct` (exit **16** `standing-refused`): for a landing by a fleet member (`LUNG_DEPTH` is set only for the steward's members: `PlanCtx.member`), runs `scripts/standing-grant gate origin/main HEAD` on the rebased, regenerated tree before Tier 1.
  A landing for an ask that holds a per-ask token this grant did not mint is outside the standing rules (by the worker's branch `agent/<ask>-t<n>`); anything unclear is inside them. Lanes and the principal are not judged by it.

## Attacks (negative self-tests, `scripts/test_standing_grant.sh`, in Tier 1)
Widen: another action, an empty action list, every ceiling over (including by one), wrong types, a new key, a missing key, wrong fixed fields, non-canonical and duplicate-key records: invalid even with the principal's approval of that exact text.
Forge: the record edited within the ceilings with no approval, a forged approval absent, the working-tree file edited: refused by verify, mint and gate. Grant a protected path: every floor path, a path of the list the floor does not name, dropping it from the list in the same commit,
a list that protects nothing: refused. Freeze: a revert, a red tier1, an unreadable CI; the marker survives a green CI and re-approval, an agent cannot clear it. Caps: calls/hour, items, daily. A per-ask token of the principal's is never overwritten or withdrawn.
Mutation checks run when this was built: removing each check in the checker (ceilings, actions, approval compare, floor, protected-set, revert, red, unreadable CI, agent guard, token withdrawal, cleared base, daily cap) makes the test fail.

## Limits, said plainly
- Conditions 2 and 3 are enforced by existing machinery (the lander, Tier 1, the baselines), not by this checker.
- The agent guard on `approve`/`unfreeze` is an environment check plus the unreachable authority directory; the root of trust is that no agent runs as the principal's own shell.
- A crew that renames its branch to an ask holding a per-ask token borrows that ask's exemption; the exemption exists only where the principal granted that ask per-ask anyway.
- Revert detection reads `This reverts commit <sha>` (what `git revert` and `scripts/tier2-revert.sh` write); a hand-written revert without it is a red, not a revert, once CI sees it.
