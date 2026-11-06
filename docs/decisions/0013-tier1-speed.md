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
   the stubbing to be checked, not declared; it is done for four of the five in 0014, slice 3 (`scripts/sealed-tests.txt`: a poisoned tree and tripwires). Without those five a Lean delta would run in ~44 s of gates + ~7 s of rebuild + the longest `lung-agent` test (22 s) = **~75 s**.
2. The floor under any delta is the **44 s of serial gates** (step 1). Running the five big ones concurrently (40 s -> 14 s) would make a Lean delta ~35 s, but `scripts/tier1.sh` may only gain lines (`scripts/gate-diff-improving.sh`), so that is the owner's
   gate decision; it is recorded here, not worked around.
3. Therefore the lever that does not depend on either is step 3: one Tier 1 for a whole batch.

## Step 3: the batch cycle (`scripts/land-queue`)
**Deleted by `0020-lander-without-lock.md`** (the queue spooled behind the lock; with no lock there is nothing to spool behind): `scripts/land-queue`, `scripts/test_land_queue.sh`, `--group`, `LAND_LOCK_HELD`. The text is kept as the measurement record.
Built as a slice of decision 0012's design. Workers `land-queue enqueue` (admission per entry: `land-direct --check`; the entry is a spool directory `<git common dir>/land-queue/<id>/`, ids sort in arrival order); one cycle, run by whoever holds `land.lock` (no daemon), cherry-picks up to 50 entries
in arrival order onto `origin/main` (a conflicting entry is ejected, `conflict`, the file named), then calls the **real** `land-direct --group` once on the chain (same F3, gate-diff, relabel-attack suite, Tier 1 with selection, plain fast-forward push). On a gate-diff or Tier 1 failure it bisects for the
smallest failing prefix with `land-direct --group --dry-run` (ceil(log2 n) runs), ejects that prefix's last entry (`tier1`/`gate-diff`, its log kept in the entry's directory) and tries the rest as the landing. A pair that fails only together ejects the later one. No verdict from the lander (main kept moving, push refused) leaves entries pending for the next cycle.
`land-direct` gained `--check`, `--group` (waives only the size budget: the queue enforces it per entry) and `LAND_LOCK_HELD=1` (the queue holds the lock and does not pass the word on to Tier 1: a first real run showed `test_land_direct` failing inside every cycle that selected it because it inherited the word; fixed with a test).
Self-test `scripts/test_land_queue.sh` (local bare remote, gh shim, stand-in Tier 1, the real `land-direct`): five entries land in order behind one Tier 1, linear, each with its own sha, only `main` updated; a conflict is ejected naming the file; one bad entry in eight is bisected out within the bound c*(ceil(log2 n)+1)+1 and the seven land in order;
a failing pair ejects the later; three 60-line entries (180 lines) land together while one 160-line entry is refused at enqueue; hold, red main (a `fix(ci):` entry passes), dry run, no verdict stays pending, two waiting workers race and both land, `--stats`. Mutations of the script (culprit off by one, reversed order, no `--group`) each fail it.

**Measured (all numbers LOCAL: the real `land-queue` + `land-direct` + Tier 1 with selection on roger, in a scratch clone with a local bare remote, so nothing touched GitHub; load average 6-8 from other workers):**

| stream | cycles | mean group | wall | commits merged per hour | p90 commit-to-main |
|---|---:|---:|---:|---:|---:|
| 24 docs-only commits, one arriving every 6 s (600/h) | 4 | 6.0 | 187 s | **462 (local)** | **89 s (local)** |
| 10 new spec-module commits (full-suite Tier 1), one every 8 s (450/h) | 2 | 5.0 | 268 s | **134 (local)**, a short run: the drain of the last cycle is in it | **252 s (local)** |
| for comparison: serial `land-direct`, one commit per Tier 1 | | 1 | | **~22 (local)**: 163 s per commit | 163 s + the queue |

A docs cycle costs about 55 s of Tier 1 + 9 s of lander overhead whatever the group, so the merge rate of a stream is set by its arrival rate until a cycle's group reaches 50 (~2,800/h for docs-only); a full-suite cycle is ~130 s (the same for 5 or 50 entries), i.e. ~1,300/h at a group of 50. The p90 is "about the residual of the running
cycle plus one cycle", as decision 0012 predicted: under 90 s for deltas selection can skip, ~4 min for a spec delta (above the 3-minute target; the lever is again the 44 s of serial gates and the five lander-family tests, step 2).
Not measured: a real bisect (the stand-in test proves its logic and its bound; a real one costs c*(ceil(log2 n)+1) extra Tier 1 runs); a cycle of 50.

**Scope of the numbers above: LOCAL only** (roger, scratch clone, local bare remote). The CI p90 commit-to-main comes from the first real batch on main and is not measured yet.

**Landed CI (read after the direct landings, `CI`):** the Tier 1 job of every push run is green (CI) for the landings of steps 1-3; the Tier 2 job of main has been red since before this work (CI): step `e2e` of `scripts/tier2.sh` failed on the parent commits `6fc4ea6`-era pushes (runs 41882779058, 41879006491, "a member's journal is missing") and on
the step 1-2 landing (run 41893952461, "No space left on device" on the runner during the nested Tier 1 runs of the acceptance leg). The watchdog is off, so nothing froze.

## What stays open (recorded, not done)
1. The cycle's decisions (order, the prefix to test next, what to eject) are policy and belong in `spec/LungSpec/Lander.lean` as a proved batch step (decision 0012, "Specified first"); this slice is plumbing that implements them, unwired to any spec.
2. A flaky failure is bisected like any other (the known-flaky rerun rule is not replayed in the cycle); a generated baseline that conflicts between two entries keeps main's.
3. Gate concurrency inside `tier1.sh` (44 s -> ~15 s) and a checked precision fix for the lander-family tests (step 2) are what stand between a spec delta and the 60-second target.
