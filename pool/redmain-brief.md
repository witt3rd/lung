main of @REPO@ is red at commit @SHA@. Repair it.

Failing tests, as the watchdog saw them:
@TESTS@

Log tail, full text as recorded (reproduce before you trust it):
@LOG@

Do this, in order:
1. Reproduce: from the worktree run the failing test file(s), e.g. `cd server && node --import ./tests/helpers/keep-event-loop-open.mjs --import ../scripts/dev/test-tmp-sandbox.mjs --experimental-strip-types --test <file>` (node_modules are installed; there is no network; PG-lane tests need a Postgres that is not in your jail: the harness runs them after you finish).
2. Make the SMALLEST change that makes the failing tests pass: fix the cause; never delete, skip or weaken a test; no refactor, no new feature, nothing the red does not need.
3. Verify with the venue's fast command: `scripts/land-spire/checks.sh origin/main` (the finish check runs it on your change, committed or not).
4. Do not run git add, git commit, or land: the harness commits, and lands with scripts/land-spire/land only when the fast check passed.
If the red is not a code defect of this tree (infrastructure, a flake, already fixed on origin/main), change nothing and finish with a message that starts `blocked:` and says why.
