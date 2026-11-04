# Delta selection: measurements and soundness evidence (docs/decisions/0011-delta-selection.md)

Method and raw data: `scripts/select-tests.sh` (flag `LUNG_SELECT=1`, default off). Machine: 30 cores; "4-core" = a longest-processing-time schedule of the measured
per-test seconds onto 4 workers (what a CI runner would see). Per-test seconds were measured one test at a time (total 132 s for 34 scripts; longest:
test_heartbeat 20.6 s, test_deliver_pr 16.2 s, test_core_steward 13.6 s, test_ledger_reach 12.7 s, test_protected_set 11.2 s).

## 1. Saving on the last 40 merged PRs (first-parent commits of main; the selector run on each tree against its parent)
Sum of test seconds selected / all: **3477 / 5037 = 69 %**; 4-core makespan **930 / 1262 s = 74 %**.
14 of 40 PRs select ALL tests (a `tier1.sh` line was edited, the runner, or an unmapped file), 2 select none, the rest a strict subset.

| PR commit | files | selected/all | test s selected / all | 4-core s selected / all | why ALL |
|---|---|---|---|---|---|
| fd5ed2d | 9 | 10/36 | 59 / 134 | 16 / 34 |  |
| 7bffc1c | 9 | 36/36 | 134 / 134 | 34 / 34 | .gitattributes |
| b308f06 | 14 | 30/35 | 124 / 132 | 31 / 33 |  |
| b2334c8 | 1 | 1/35 | 11 / 132 | 11 / 33 |  |
| 427a8d5 | 11 | 35/35 | 132 / 132 | 33 / 33 | impl/Lung/CallsCheck.lean |
| e0fcec8 | 19 | 35/35 | 132 / 132 | 33 / 33 | scripts/tier1.sh |
| 256c68d | 2 | 7/34 | 51 / 131 | 16 / 33 |  |
| d03d722 | 1 | 2/34 | 13 / 131 | 11 / 33 |  |
| 8275cb9 | 11 | 30/34 | 124 / 131 | 31 / 33 |  |
| 82b73e1 | 2 | 7/34 | 51 / 131 | 16 / 33 |  |
| 3b08f6f | 1 | 2/34 | 13 / 131 | 11 / 33 |  |
| 97f75f0 | 14 | 34/34 | 131 / 131 | 33 / 33 | scripts/run-tests-parallel.sh |
| 9b92b33 | 9 | 34/34 | 131 / 131 | 33 / 33 | scripts/tier1.sh |
| 97d7d69 | 5 | 5/33 | 19 / 129 | 11 / 32 |  |
| b955568 | 15 | 28/32 | 120 / 126 | 30 / 32 |  |
| 4ba843f | 8 | 28/32 | 120 / 126 | 30 / 32 |  |
| 6f3a661 | 8 | 23/32 | 89 / 126 | 22 / 32 |  |
| 4d5ff39 | 7 | 28/32 | 120 / 126 | 30 / 32 |  |
| 5c0e612 | 9 | 28/32 | 120 / 126 | 30 / 32 |  |
| ec0de33 | 6 | 28/32 | 120 / 126 | 30 / 32 |  |
| de84aff | 12 | 28/32 | 120 / 126 | 30 / 32 |  |
| fa04caf | 14 | 27/31 | 116 / 122 | 29 / 31 |  |
| 2f47363 | 9 | 27/31 | 116 / 122 | 29 / 31 |  |
| c736174 | 1 | 31/31 | 122 / 122 | 31 / 31 | scripts/tier1.sh |
| 5e3d502 | 1 | 0/31 | 0 / 122 | 0 / 31 |  |
| 5804d76 | 16 | 31/31 | 122 / 122 | 31 / 31 | scripts/tier1.sh |
| 59e11d5 | 10 | 31/31 | 122 / 122 | 31 / 31 | scripts/tier1.sh |
| aff45f7 | 10 | 31/31 | 122 / 122 | 31 / 31 | AGENTS.md |
| b15e87f | 4 | 7/30 | 63 / 122 | 18 / 30 |  |
| 3a4929a | 8 | 30/30 | 122 / 122 | 30 / 30 | scripts/tier1.sh |
| 1abe4f3 | 1 | 0/30 | 0 / 122 | 0 / 30 |  |
| 6abdd16 | 4 | 3/30 | 19 / 122 | 11 / 30 |  |
| 99d1e28 | 1 | 1/30 | 11 / 122 | 11 / 30 |  |
| 407be58 | 3 | 30/30 | 122 / 122 | 30 / 30 | scripts/run-tests-parallel.sh |
| 7683138 | 5 | 30/30 | 122 / 122 | 30 / 30 | scripts/tier1.sh |
| 465f066 | 19 | 30/30 | 122 / 122 | 30 / 30 | scripts/tier1.sh |
| cffea43 | 6 | 26/30 | 116 / 122 | 29 / 30 |  |
| 3f5d77f | 12 | 1/30 | 1 / 122 | 1 / 30 |  |
| d1aa556 | 20 | 29/29 | 121 / 121 | 30 / 30 | scripts/run-tests-parallel.sh |
| 2675a49 | 1 | 1/28 | 4 / 120 | 4 / 30 |  |

What the saving is NOT: every test but a few runs `lung-agent`, whose import closure contains nearly every `impl/` and `spec/` module, so a change to a core module selects
~31 of 35 tests. The saving is in diffs that touch docs, scripts, tests, CI metadata, or modules outside `lung-agent` (`Sim`, `*Check`, `Skeleton`). Tier 1's wall time is
also ~45 s of build and gates that selection never skips, so the end-to-end saving on this 30-core box is small (below); it grows on fewer cores.

Measured end to end (`LUNG_SELECT_BASE=HEAD`, an uncommitted one-line change, whole `scripts/tier1.sh`, flag 0 vs 1, same box, both green):

| change | tests run | LUNG_SELECT=0 | LUNG_SELECT=1 |
|---|---|---|---|
| a line in a decision doc | 1 of 35 (the selector's own test) | 52.4 s | 32.6 s |
| a comment in `impl/Lung/Sim.lean` | 11 of 35 | 52.7 s | 46.6 s |
| a comment in `scripts/mock_llm.py` | 22 of 35 | 52.8 s | 51.9 s |
| a comment in `impl/Lung/Limits.lean` | 31 of 35 | 52.2 s | 52.0 s |

Cost of the selector itself: `--check-map` 0.08 s (serial, every Tier 1 run), `test_select_tests.sh` 1.3 s (parallel with the others), selection 0.1 s.

## 2. Soundness: deliberate breakages (a working-tree change on a green tree; ALL tests run; the selector asked for the diff against HEAD)
| broken file | selected | failing under ALL | missed by the selection | selected-only run |
|---|---|---|---|---|
| impl/Lung/Limits.lean (a printed label) | 31/35 | test_limits, test_cli_golden | none | red |
| impl/Lung/Sign.lean (an error text) | 31/35 | test_journal_sig | none | red |
| impl/Lung/ModelCall.lean (a message) | 31/35 | test_stream | none | red |
| impl/Lung/Chief.lean (a message) | 31/35 | test_core_chief | none | red |
| scripts/chief-run (a message) | 3/35 | test_chief_run | none | red |
| docs/queue-seed/asks/1.json (corrupt JSON) | 1/35 | test_seed_queue | none | red |
| scripts/mock_llm.py (a model-list value) | 21/35 | test_limits, test_cli_golden | none | red |
| substrate/journal.c (open flags) | 32/35 | test_substrate | none | red |
| impl/Lung/Sim.lean (the flag the inline `lung-sim --swarm` step passes: that step then exits 2) | 11/35 | none of the scripts (the inline `lung-sim` step of Tier 1 catches it; it never skips) | none | green |

(Rows 4, 7, 8, 9 ran with the selector before its last, behaviour-preserving refactor; rows 1, 2, 3, 5 and the docs row were re-run with the final one: same result.)
Tier 1 wiring: with a map that lost `bin:lung-agent` and a change to `Limits.lean`, `LUNG_SELECT=1 scripts/tier1.sh` stops with `select-tests: UNSOUND: affected tests not
selected: scripts/test_breaker.sh scripts/test_cli.sh` and exit 1 (the check runs before any subset is run).

## 3. Soundness: ten merged PRs, full Tier 1 and the selected subset
Each PR C (ec0de33, 5c0e612, 4d5ff39, 6f3a661, 4ba843f, b955568, 97d7d69, 9b92b33, 97f75f0, 82b73e1) in a scratch clone with `origin/main` set to C^: the full `scripts/tier1.sh` as
merged, then only the tests the selector picks for C^..C. Eight of the ten merged before 97f75f0, which fixed a locale-dependent golden: on this box (`LC_ALL=C`) those eight fail
`test_cli_golden` on the base itself, and three also failed `test_githook` until the scratch clone got `core.hooksPath` (an artifact of the clone, set from the fourth PR on).
Selected-only failures = full failures minus tests the diff cannot affect, always: ec0de33, 5c0e612, 4d5ff39: full {githook, cli_golden}, selected {cli_golden}; 6f3a661, 4ba843f, b955568,
9b92b33: {cli_golden} both; 97d7d69 (scripts only, 5 of 33 tests): full {cli_golden} (a base failure), selected {} green; 97f75f0, 82b73e1: both green (82b73e1: 7 of 34 tests, 15 s vs 21 s).
No test that failed because of a PR was left out; the omitted failures fail identically on C^.

Because those PRs are (nearly) green, I also put ONE changed file back to its C^ version in each PR's tree (a natural breakage: the PR's tests and code no longer agree) and ran
ALL tests: 23 partial trees (scripts, one Lean module per PR, data), then compared the failing set with the selection. Failures NEW relative to the unmodified C: test_limits,
test_core_recover, test_core_steer (after reverting mock-serve.sh or mock_llm.py), test_protected_set, test_task (protected-paths.txt), test_ledger_reach (ledger-baseline.txt),
test_land (scripts/land), test_cli_golden (golden/cli.txt); every one was selected. The only failures the selection omitted were tests that already fail on the unmodified C
(five trees: `test_githook` in the clone without `core.hooksPath`, and `test_cli_golden` once, in the tree where `protected-paths.txt` was reverted: the base-failing golden) => **new
failures missed: none in 23**. The rest of the partial reverts broke nothing a test sees (the gates catch them). The raw logs are in the task data directory, not in the repo.

## 4. What is not proved
The selection is an over-approximation derived by reading test scripts, not a theorem. It is unsound for a test that reaches a file through a name it builds at run time (`"$d/$x"`), a
test that reads a file by a path no script names (the agent reads `AGENTS.md` from the working directory: that file is therefore unmapped, i.e. ALL), and anything the tests read from
outside the repository. The empirical evidence above is 9 breakages and 23 partial-PR trees with no miss. Where unsound risk is real the rule is ALL; the owner's decision is
whether the saving (roughly a quarter of test seconds, 20 s on a docs-only diff here) is worth enabling the flag in `scripts/land`; the Lean-verified selector (agentic-delta-proofs §8)
is the way to turn the over-approximation into a theorem.
