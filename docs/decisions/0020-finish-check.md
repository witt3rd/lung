# 0020 The finish check: cheap, selected by the diff, and honest

Status: built on branch `fm/lung-verifier`, NOT landed (a protected change: `scripts/task`, `scripts/gate-finish.py` and its list, by the name rule `scripts/gate-*`).

## In plain words
`scripts/task` made the crew's finish gate `scripts/tier1.sh`, run inside the jail. Tier 1 cannot go green there (`scripts/` and `.git` are read-only, HOME is a private /tmp): the first observed run spent
508 s of its own Tier 1 runs plus 32 s in the harness gate (85% of the wall, 55 calls) and then `scripts/task` exited 0 "committed for review" though no verifier had passed.
Now the gate is `scripts/gate-finish.py --jail`, and the harness repeats it outside the jail after the finish:

* what is checked is selected by the diff: a docs-only edit checks that every closure figure the doc states ("N spec/handler/UNVERIFIED definitions", "N mass", "N target") is one the closure gate prints or `scripts/closure-baseline.txt` records (8 s);
  a Lean/substrate edit runs the build and the tests `scripts/select-tests.py` selects (anything unplaced selects all). Tier 1 is untouched: it stays the lander's gate.
* three verdicts: PASS; FAIL (a check that can be judged here failed: fix the diff); UNJUDGED (this place cannot judge: a typed refusal, not a failure to fight). In the jail UNJUDGED and the tests listed in `scripts/gate-finish-outside.txt`
  (they need a writable `scripts/`/`.git` or the real HOME) let the finish stand and say what the harness judges later; outside the jail, UNJUDGED is exit 3.
* `scripts/task` runs the check outside the jail before it commits (real HOME, nothing excluded) and says what the verdict is: exit 0 verified; 1 the check failed; 3 could not be judged. The work is committed in every case (it is kept), but "for review" is said only with a pass, and `--land` is not attempted
  without one. With no verifier configured (`LUNG_TASK_VERIFY` empty, another repo) it says "NOT verified: no verifier configured"; with a custom `LUNG_TASK_VERIFY` it says the harness did not re-run it.

## Measured (chef, the real jail, a mock model, the HANDOFF Closure refresh; `data/lung-verifier/`)
Verifier wall for the task: was 508 s (the agent's own Tier 1 x3) + 32 s (the harness gate), never green. Now: 8.4 s in the jail + 7.8 s outside = about 16 s, a PASS; a first wrong figure costs one more 9.8 s refusal that names the figure and what the gate prints.
A Lean comment edit (selects 39 tests): 112 s in the jail (build + 34 tests; 5 deferred) + 80 s outside.

## Attacks and limits, in plain words (the spec lock: the lander runs the relabel suite on this change)
1. The agent edits the check or its list to pass: `scripts/` is read-only in the jail, and both files are protected by name (`scripts/gate-*`).
2. The agent adds the test it must pass to the outside list (to skip it in the jail): it cannot write `scripts/`; and the outside run does not read the list, so a skipped test still runs after the finish.
3. The agent writes a doc figure that matches no gate figure and hopes it is not read: the check reads every added line that names a closure figure; a figure under 100 is not one (counts of a few definitions), and an unnamed figure is not checked (stated limit: this is a staleness check on the closure figures, not a proof the prose is right; the validator judges the Done-when).
4. The agent forges a pass marker to skip the outside run: there is none; the outside run does not look at the jail's verdict at all.
5. A tool missing or git broken in the jail (a clone with alternates, a read-only index) turns into UNJUDGED, not a pass: the jail lets the finish stand, but `scripts/task` exits 3 unless the outside run passes. It can never turn a failure into a pass: only the outside run's exit 0 says verified.
Stated limit: the outside run repeats the in-jail tests (the agent cannot vouch for itself); a Lean edit therefore pays its selected tests twice.

## Admission statements (test discipline)
- `scripts/test_gate_finish.sh` (11 cases): catches a finish check that passes a stale closure figure, that runs a test for a docs edit, that runs the outside-only tests in the jail (the 2026-11-05 fight), that calls a missing tool a failure or a pass, or that hides a build or test failure.
  The oracle is the real selector, the real test list and git on a copy of this tree; the closure output and the build and test runner are stand-ins, and the real tools were run through the real jail on chef (above).
- `scripts/test_task.sh` is unchanged and still covers the no-verifier path; the verdict paths (pass, fail, unjudged) were run through the real jail and `scripts/task` on chef with a mock model.

## Amendment: the check runs once per stop (the 2026-11 readme run, data/lung-calls-analysis/report.md)
A README-only change ran its 26 selected tests about three times (268 s of 374 s: the agent's own run, the in-jail gate, the harness run). The runs and what each protects:
* the agent's own manual run (the brief says not to): it costs what the gate costs and decides nothing; the in-jail one now costs the figures and the build only (about 8 s), never a test;
* the in-jail gate, at each finish attempt: the only run that can refuse the finish and steer the agent, so it judges what the agent can fix at once and what is a property of the tree (closure figures, the build);
* the harness run, after the agent has stopped (real HOME, writable `scripts/` and `.git`): the verdict that counts, and now the only run of the selected tests. The agent cannot influence it and it reads no verdict of the jail.
The tests left the jail because a pass there could not be trusted by the harness without a channel the agent cannot forge (so the harness repeated them) and the jail is the worse place to run them (a private HOME and TMPDIR, 6 tests deferred). The price: a failing test is no longer fed back to the agent before it stops; it ends `NOT verified: FAILED` with the test output. `LUNG_FINISH_JAIL_TESTS=1` restores the old split.

## Amendment: inherited red (the same run: it ended `blocked` on `test_gate_cache.sh`, a test the README does not touch)
When a selected test fails, the check re-runs only the failed tests ONCE on the base (a clean clone of `HEAD`, the built tree copied in and rebuilt when the diff touches Lean, so the base never runs the change's binaries). If every failure, compared by test name (the lander's `LAND_FAIL_PATTERN` rule), is also a failure of the base, the verdict is `PASS; done, with inherited red (the base fails them too): <names>` and `scripts/task` carries the names into its line; a failure the base does not have, or a test the change adds, is a FAIL naming it. Cost bound: one run of the failed tests, never the suite.
Limits, said plainly: a name already red on the base cannot show a new regression in itself (it is listed in the verdict, never hidden); a test that is flaky on the base is inherited when it also fails in the tree (the runner re-runs a failing script once on each side); a failure with no `FAIL scripts/test_X.sh` line, a base that cannot be cloned, copied or rebuilt inherits nothing; a tree with no `.lake` runs the base with none either, so an environment failure on both sides is inherited (and named).
