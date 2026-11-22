# 0022 Strip to the minimum: bare metal, high velocity

Status: the captain's order (via main), built on branch `fm/strip` over origin/main; landed by main with ONE authorised bootstrap push (the removal of checks that the old rules would have refused). Supersedes the earlier "simplification" list (trailers instead of hashes): NOTHING asks any more.

## What stays (the product's own verification, the lander's own protection)
The build; zero warnings; the forbidden-construct scan (`sorry`, `admit`, new `axiom`, `unsafe`, `implemented_by`, `csimp`); the C substrate symbol gate; the trust-ledger derivation (a new boundary needs an entry: `scripts/trust-ledger-check.sh`); the pinned-library fetch and verify; the workflow YAML lint (a broken workflow starts zero jobs and CI stops silently); `lung-check`, `lung-sim`, the depth guards, and the whole suite of REAL tests (`scripts/test_*.sh`) with the ran-evidence discipline; Tier 2 (leanchecker, axiom gate, nanoda); the lander (`scripts/land-direct`: no lock, bounded retry, inherited red, the hold marker as the only manual stop); `scripts/land-revert` (the red-main watchdog); the lander's OWN files and the signing keys as the one protected set.

## What was deleted (one line each)
- **The approval mechanism and hash rules**: `scripts/protected-approvals.sh`, `scripts/protected-approvals.txt`, `scripts/baseline-approvals.txt`, `scripts/test_protected_approvals.sh`; and the "Protected:" trailer idea (never built: nothing asks).
- **The baseline ratchets as gates**: footprint, fault, generated-C counts, in-place update counts, the obligation-ledger counts are still measured and PRINTED on every Tier 1 run (`cgate`, `fgate`, `fbip`, `LedgerGate`; the closure gate's specified-share and handler-mass ratchets were removed 2026-11-22, they had gated nothing since d965c96), each followed by "reported, not gated" when it would have failed; no baseline can stop a landing.
- **The gate-diff judge and F3**: `scripts/gate-diff-improving.sh`, `scripts/baseline-monotone.py` and their tests, with the lander's gate-diff and F3 steps.
- **The relabel-attack suite**: `scripts/relabel-attacks.sh`, `scripts/attacks/` (88 attack files), `scripts/test_relabel_attacks.sh` and the lander's build-then-attack step.
- **The extra protected lists**: `scripts/protected-paths.txt` is now only the lander's own files and the signing keys (`scripts/land-direct`, `scripts/land-revert`, the list and `scripts/protected-set.sh`, `*.signers`, `*.pub`); `scripts/test_protected_set.sh` shrank with it.
- **The lints**: `lint-pipefail`, `lint-determinism` (the readdir-order lint), `lint-git-hermetic`, `lint-hermetic`, `lint-known-flaky` (and `known-flaky.txt`, its test), `check-scoped-runners.sh`; the Tier 1 steps for crash records, `/tmp` leaks, the map-drift check, the aggregate-drift check and `list-tests --since`.
- **Land-time rules**: the Conventional-subject rule, the Task-ID, Agent-Run and Diff-Budget rules: the lander prints the production-line count and refuses nothing about a message or a size.
- **Dead Topology A leftovers**: the tombstone tests (`test_land`, `test_land_queue`, `test_action_lander`, `test_delta_workflow`, `test_known_flaky`), `scripts/certify.py` and `test_certify.sh` (PR certificates), `scripts/regen-baselines.sh`; `scripts/test_agents_md.sh` (a check that a document names real paths).
- **Delta selection by the lander**: the lander runs the WHOLE Tier 1 (the selection machinery stays for the steward's finish gate, which uses `scripts/select-tests.py`).
- **By-hand scripts about approvals**: `scripts/acceptance-land-direct.sh`; the approval race of `scripts/soak-land-direct.sh`.
- Tests that read the machine: `test_ci_test_jobs.sh` no longer asserts the live cpu count; `test_mise_home.sh` is a text check of the private-HOME links; the steward/lander classification oracle (case D of `test_feasibility.sh`) is gone with the lander's long list.

## One rule that is new, and why
`scripts/land-direct` refuses (exit 12) a landing whose rebased diff touches the lander's own files or a signing key: the owner lands those by hand. It reads the list from the base, so a change cannot loosen the list it is judged by. It is the one thing that cannot be left open: an agent that can rewrite the lander rewrites every other rule.

## Residual risk, said plainly
A change to a gate (`scripts/cgate.py`, `scripts/ClosureGate.lean`, `tier1.sh`, ...) is no longer judged by anything but the real tests and the Lean guards that remain; a ratchet can drift silently (it prints "reported, not gated"). The captain accepted this: velocity first.
