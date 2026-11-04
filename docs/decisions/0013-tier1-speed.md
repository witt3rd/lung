# 0013 Tier 1 speed: measure first, then select tests, then batch (`scripts/land-direct`)

Status: step 1 (this table) measured; steps 2 and 3 below are the plan, each landed as its own commit. Sources: `docs/decisions/0011-delta-selection.md`, `docs/decisions/0012-land-direct.md`.
Goal (the owner, via main): dozens to hundreds of merged changes per hour. A serial Tier 1 per commit (~2.5 min) caps that at ~24/h; the target is Tier 1 under 60 s for a typical delta.

## Step 1: where the 153 seconds go
Method: `PS4='+T ${EPOCHREALTIME} ${LINENO}: ' bash -x scripts/tier1.sh`, one step's time = the gap to the next traced line; `.lake` warm (the lander's scratch worktree is a warm copy),
roger, 30 cores, load average 6-8 from other workers (not quiet: the machine is never quiet while the fleet works; numbers are what a lander sees). Full Tier 1 run: **153 s** wall.

| step (tier1.sh) | seconds | note |
|---|---:|---|
| lints (pipefail, determinism, git-hermetic, hermetic, known-flaky), baseline-monotone, gen-aggregates, select-tests `--check-map` | ~2 | |
| `lake build` (no source change) | 0.3 | a delta costs its rebuild: +7 s for a new `def` in a leaf spec module, +10 s in `LungSpec.Basic` (imported by all) |
| LedgerGate `--selftest` | 3.0 | |
| symbol gate, generated-C gate (`cgate.py` x10 incl. its negative self-tests), fbip | ~2 | |
| footprint gate `fgate.sh --selftest` | 3.2 | |
| **ClosureGate `--selftest`** | **14.0** | one Lean process: measure + gate + negative self-tests |
| trust-ledger check | 5.8 | |
| **`lung-check`** (ports' conformance suites) | **14.3** | |
| `lung-sim` x4, depth guards | ~1 | |
| **gates subtotal** | **~44** | serial, independent of one another, none skippable |
| test scripts, parallel batch (45 scripts, `run-tests-parallel.sh`) | ~75 | wall = the longest script, `test_action_lander.sh` |
| test scripts, serial group (4 lander tests) | ~33 | run after the batch, one at a time |
| **tests subtotal** | **~108** | sum of all test seconds 304 (parallel, so contended) |

Tests that take over 10 s (seconds in the full run / alone on the same machine): `test_action_lander` 75 / 76, `test_relabel_attacks` 41 / 38, `test_deliver_pr` 29 / 24, `test_land` 25 / 26,
`test_heartbeat` 21 / 20, `test_ledger_reach` 19 / 14, `test_core_steward` 13 / 14. The other 38 test scripts take 0 to 8 s each (`test_land_direct` 8 / 7).
**The attack suite** (`scripts/relabel-attacks.sh`, 35 attacks, run by `land-direct` only when a gate-defining file is touched): **36 s** alone (Tier 1 itself runs it again as `test_relabel_attacks`, ~40 s: the real run plus the sabotage runs, in parallel).
`land-direct` itself (lock, fetch, rebase, regenerate, F3, gate-diff, push) adds ~9 s around Tier 1 (measured: `land-direct --dry-run` of a one-file docs commit, 163 s total, Tier 1 154 s).

What the table says:
1. 70% of the wall time is the test batch and 30% the gates. The batch is one script (`test_action_lander`, the PR lander's, 75 s) plus the serial group (33 s): neither is parallel with the other.
2. The gates are 44 s of serial work with no dependency between the five big ones (Ledger, fgate, Closure, trust-ledger, lung-check = 40 s). They never skip and `scripts/tier1.sh` "may only gain lines"
   (`scripts/gate-diff-improving.sh`): running them concurrently means rewriting those lines, which is the owner's gate decision, not a speed patch. **So 44 s is the floor of one Tier 1** until then, and a "typical delta under 60 s" can only be met
   by a delta whose selected tests finish in about 10 s (a docs/scripts change), or by not running Tier 1 once per commit.
3. The lever for the dozens-to-hundreds goal is therefore (a) selection, which removes the test batch for a delta that cannot affect it, and (b) the batch cycle (step 3), which pays one Tier 1 for 20-50 commits.

## Step 2: delta selection ON in `scripts/land-direct` (`LUNG_SELECT=1`; `LUNG_SELECT=0` = every test)
`land-direct` exports `LUNG_SELECT=1` and `LUNG_SELECT_BASE=<remote>/<base>` to Tier 1 unless the caller set `LUNG_SELECT`. `scripts/tier1.sh` defaults to 0, so **Tier 2 (which runs `scripts/tier1.sh` after the merge) runs the full suite**; a self-test
(`scripts/test_land_direct.sh`) fails if `tier2.sh` or the workflow ever sets it. Negative self-tests (`scripts/test_select_tests.sh`, on the real tree and map): a delta touching X selects X's test (a Lean module, a script, a baseline, the gate scripts);
an unmapped path (`AGENTS.md`, `lakefile.toml`) selects every test; an oracle (every `scripts/` file a test names in code must select that test) fails when the map loses a dependency.

**The oracle found a hole in the selector as landed**: a path built from a variable (`"$root/scripts/baseline-monotone.py"`, how most real tests name what they run) tokenized as `root/scripts/...` and matched nothing, so a change to
`scripts/baseline-monotone.py`, `gate-diff-improving.sh`, `gen-aggregates.sh` or `list-tests.sh` did not select the test of that very script. Fixed (every suffix after a `/` is a candidate path; conservative). Also fixed: `--files` swallowed the
`--tests` list; the scan is memoized (the selector went from 0.4 s to 0.1 s, the new oracle from 95 s to 2 s); the action-lander test inherited `LUNG_SELECT` from the environment Tier 1 now sets.

Measured, `LUNG_SELECT=1 scripts/tier1.sh` against the base, warm `.lake`, same machine and load as step 1:

| delta | tests run | Tier 1 seconds |
|---|---:|---:|
| docs only (a file nobody reads) | 1 of 45 | **53** |
| one script a test runs (`scripts/cli_golden.sh`) | 2 of 45 | **57** |
| a `def` in a leaf spec module (`spec/LungSpec/Say.lean`) | 40 of 45 | 159 (no gain) |
| baseline for comparison: full run | 45 of 45 | 153 |

**Honest result: the 60-second target holds for a delta no executable depends on, and fails for a spec/handler delta.** Why, and what it would take:
1. A Lean change reaches 40 of 45 tests: every `lung-agent` test (honestly affected, 0-21 s) and the five lander-family tests (`test_action_lander` 77 s, `test_relabel_attacks` 44 s, `test_deliver_pr` 31 s, `test_land` 27 s, `test_land_direct`).
   The lander tests stub Tier 1 and the regenerators (`TIER1_CMD`, `REGEN_CMD`, ...), but the selector reads the default text in `scripts/land` and follows it to every gate script, so they are "affected by any Lean change". A sound precision fix needs
   the stubbing to be checked, not declared (a traced run of the test, Tier 2 side); it is not done here. Without those five a Lean delta would run in ~44 s of gates + ~7 s of rebuild + the longest `lung-agent` test (22 s) = **~75 s**.
2. The floor under any delta is the **44 s of serial gates** (step 1). Running the five big ones concurrently (40 s -> 14 s) would make a Lean delta ~35 s, but `scripts/tier1.sh` may only gain lines (`scripts/gate-diff-improving.sh`), so that is the owner's
   gate decision; it is recorded here, not worked around.
3. Therefore the lever that does not depend on either is step 3: one Tier 1 for a whole batch.
