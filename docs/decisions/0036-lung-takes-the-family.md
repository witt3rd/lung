# 0036: lung takes the vbm family's tools and libraries (the one way); what it dropped

Status: accepted 2026-11-12 (owner). Lung's side of 0035 and vbm-land docs/payload.md, docs/pin.md.

## What changed

- **Dependencies are vendored.** `vendor/vbm-simd`, `-json`, `-llm`, `-journal`, `-context` at signed releases (`v0.1.1`, `v0.1.0` ...), locked in `.land/pins.lock` (tag, commit, tree hash), required by path in `lakefile.lean`. Nothing is fetched at build time; `land-pin verify` is a Tier 1 step (also refuses two different copies of one library in the closure: vbm-llm carries its own vbm-json, identical to ours). The five are listed flat so the closure gate sees every Lean module root; `scripts/pin-roots.txt` maps each locked name to its root (the lock is language-neutral).
- **The closure gate keeps all its logic** (a pinned library counts as specified only when its verdict is ok AND its modules were built from that very vendored tree) and takes its facts from `land-pin` (names, verdict). Verified: every library `ok`, specified share 77.92% (floor 76.05%).
- **The selector, the gate cache and the trust-ledger check** read `.land/pins.lock` and `scripts/pin-roots.txt` instead of the old lock and pin script.
- **Deleted, because the tool ships them:** `scripts/lib-ran.sh`, `ran-evidence.sh`, `run-tests-parallel.sh`, `run-scoped.sh`, `lib-reap.sh`, `lib-no-crash-record.sh`, `no-crash-record.sh`, `pinned-lib.py`, `pinned-libs.lock`; and the orphaned `pin-check.sh` (the fixture of pin tests that no longer exist). The hand-made symlink that Tier 1 made for vbm-json's old lakefile is gone.

## What the family runner does NOT do, and lung loses (deliberately)

Lung's own `run-tests-parallel.sh` was a superset of the family's. Each extra was checked before it was dropped:
- **Heavy-test semaphore** (`scripts/heavy-tests.txt`, weighted flock slots): the list was EMPTY. Dormant.
- **Flake rule** (re-run a failing script once, report FLAKY, still fail): `known-flaky.txt` did not exist; it is a diagnosis on top of a failure, against the runner's own rule (a flaky test is a bug in the test: find it, never retry it).
- **Serial group** (`--serial`): `serial=()` was EMPTY. Dormant.
- **Durable timing log** (`~/.lung/tier1-times.log` appended by the runner): nothing read it. (`tier1.sh` still writes its own stage times.)
- **Private `/tmp` per test with a leak check** (`tmp-leak-check.sh`, bubblewrap): the only live one. Its history is four commits, three of them fixes of the checker breaking things (a nested Tier 1 exiting 127, lost git alternates, a shared-host exemption); no commit shows it catching a defect, and no rule or decision requires it. The family runner already gives each script its own `TMPDIR`. Not worth a hook in a generic tool.

If any of these is ever needed again it is added to the TOOL (vbm-land), once, with its test, for everyone: never as a lung copy.

## Left for later

Stage 2 (lung's own lander `scripts/land-direct`, `protected-set.sh`, the old steward and chief tests) and the pool hosts' `prep` commands (now unnecessary; removed from each host's `host.json` after this lands).

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
