# 0011 Delta selection: run the tests a diff can affect (`LUNG_SELECT=1`, default off)

Status: accepted; the flag is OFF in `scripts/tier1.sh` (and so in Tier 2: the full suite runs after every merge) and ON in `scripts/land-direct` (decision 0013). Source: `~/donald-azkg/agentic-delta-proofs.md` (T(sub), the delta evaluator).

## Rule
`scripts/select-tests.sh` selects T(sub) ⊆ the Tier 1 `par` test scripts for a diff against a base (default `origin/main`; the base is green by freeze-on-red):

- a changed Lean module (`impl/`, `spec/`) selects every test that uses an executable whose import closure contains it (closure from the `import` lines; the exes from
  `lakefile.lean`); `substrate/` is linked into every exe; a test that builds or loads our modules itself (`lake env`, `.olean`) depends on any Lean change;
- a changed file a test names (transitively through the scripts it runs; comments and prose do not count) selects it; `docs/`, `scripts/`, `.github/`, `README.md`,
  `CODEOWNERS` map only to the tests that name them (so a docs-only diff selects nothing a test reads);
- **ANY file it cannot place means ALL tests**: unmapped paths (`AGENTS.md`, `.config/`, `impl/**/*.py`, ...), a deleted or renamed file, the gate definitions
  (`scripts/tier1.sh`, `run-tests-parallel.sh`, the selector, its map, `lakefile.lean`, `lean-toolchain`, ...), an import the graph cannot resolve, no merge base.
  A `tier1.sh` diff that only adds `par scripts/test_X.sh` lines or comments is not a gate change (the new test is selected as a new file).
- the gates (build, zero warnings, spec lock, closure, cgate, fbip, ledger, protected set, determinism and pipefail lints, `lung-check`, `lung-sim`, depth guards) are not
  tests: they never skip. `scripts/test_select_tests.sh` always runs.

## Map and soundness
`scripts/tests-map.txt` (test → its DIRECT dependencies: `bin:EXE`, files, `dir/`, `lean:*`) is DERIVED from the test scripts (`--write-map`); Tier 1 fails on drift (`--check-map`, always on). It changes only when a test script does (so a rebase cannot stale it); the transitive part (scripts a test runs, their scripts) is computed from the tree at selection time.
With `LUNG_SELECT=1`, `--check` re-derives the dependencies from the tree and fails ("UNSOUND") if the committed map selected less than the tree says is affected. Its negative
self-test (`scripts/test_select_tests.sh`: a stale map that lost a dependency, a changed module whose test is not selected) must fail. The derivation over-approximates; the
evidence that it is not too small is empirical (docs/studies/delta-selection.md), not a theorem: a Lean-verified selector (agentic-delta-proofs §8) is the follow-up.

## Not decided here
Enabling the flag in `scripts/land`; adding the selector to `scripts/protected-paths.txt` and the map to `scripts/generated-paths.txt` (+ `regen-baselines.sh`): both are
gate-list changes for the lander's owner. The map is rewritten only when a test script changes.
