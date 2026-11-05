# 0014 The gate cache: a slow gate that passed on these exact inputs is not run again (`scripts/gate-cache.sh`)

Status: slice 1 landed (the closure gate and the trust-ledger check); the rest of the plan is below. Follows 0013 (Tier 1 speed). Captain's intent: Tier 1 under 60 s for a common slice.

## Where the time goes (LOCAL, et: i9-9900K, warm `.lake`, `LUNG_SELECT=1`, nothing selected; `PS4='+T ${EPOCHREALTIME} ${LINENO}: ' bash -x scripts/tier1.sh`)
Full run 91 s with no test selected (so almost all of it is gates), before this change:

| step | seconds |
|---|---:|
| lints, baseline-monotone, gen-aggregates, select-tests `--check-map`, `lake build` (no change) | ~4 |
| LedgerGate `--selftest` | 4.6 |
| fgate `--selftest` | 4.0 |
| **ClosureGate `--selftest`** (Lean startup 3.2 s; measure ~13 s; 41 negative self-tests) | **39.5** |
| **trust-ledger check** (it runs `ClosureGate --emit`: a second measurement, 13 s) | **14.4** |
| **`lung-check`** | **14.7** |
| select self-test, leak and crash-record checks | ~6 |

Selection (0011, on in `land-direct`) already removes the test batch; it cannot remove a gate, and 80% of a no-test run was the gates, which re-ran on every slice whatever it changed.

## Rule
A gate is cached only if it is a **pure function of declared inputs**. `scripts/gate-cache.sh key|inputs|lookup|store NAME`:
- the key is the sha256 of: the gate name, the toolchain (`lean --version`), the content of every input file, the date for a gate that reads the clock (the closure gate's debt windows), and for the closure gate the NAMES of the test scripts (it reads `list-tests.sh`);
- inputs are a conservative over-approximation, listed by `git ls-files -co --exclude-standard` (a NEW file under a scanned directory counts at once): closure = `spec/ impl/ substrate/`, the build pins, the gate source, `closure-*.txt`, `tier1.sh`, `list-tests.sh`, the suites the handler list names; trust ledger = those plus `scripts/` (it greps it for tool names), `.github/`, `docs/trust-ledger.md`;
- a **pass** is stored (the stdout, replayed byte for byte on a hit and announced on stderr); a failure never is; a hit is "the same gate passed on the same bytes";
- only the DEFAULT invocation is cached (`ClosureGate --selftest`, `--emit`, the trust check with no argument): a custom `--baseline`/`--debt-file`/ledger is never answered from the committed one's entry;
- one closure measurement serves both: a `--selftest` miss also stores the `--emit` answer (`--emit` now prints only its `emit` lines, the one reader is the trust check): a Lean slice pays one measurement, not two;
- the directory is the REAL home's `~/.cache/lung-gates` (Tier 1 swaps `HOME`; the account database does not move), shared by every worktree on the machine, kept across runs on the CI runner; `LUNG_GATE_CACHE=DIR` moves it, `LUNG_GATE_CACHE=off` disables it. Newest 30 entries per gate.
- **the full set is kept**: `scripts/tier2.sh` runs Tier 1 with `LUNG_GATE_CACHE=off` and the relabel-attack suite exports it (the judge never accepts a cached pass); a gate never skips silently: the hit line is printed.

## Soundness evidence
`scripts/test_gate_cache.sh` (in Tier 1, in a scratch copy): every input changes the key of the gate that reads it (module, substrate, pins, gate source, lists, tier1.sh, a NEW test script, ledger, workflows), a file nobody reads (AGENTS.md, a doc) changes none;
an ORACLE that every repo file a gate's code names (comments stripped) is among the key's inputs, run on a tree whose gate names an unknown file, where it must fail; `off` neither reads nor writes; a failing trust check stores nothing; Tier 2 and the attack suite switch the cache off.

## Measured (LOCAL, et, same conditions)
See the table in the landing commit message and `docs/decisions/0013-tier1-speed.md`'s method. Cache hit: closure gate 39.5 s -> 3.4 s (Lean startup), trust check 14.4 s -> 0.5 s.

## Plan (not done here)
1. `lung-check` (14.7 s) and LedgerGate/fgate (8 s): the same cache, hit check at the top of their `main`/script (`lung-check` exercises the python executor and mocks: its environment must join the key first).
2. The five lander-family tests (`test_action_lander` 75 s, `test_relabel_attacks` 41, `test_deliver_pr`, `test_land`, `test_land_direct`) are selected by any Lean change only because the selector reads the DEFAULT text of the landers (0013 step 2); a checked precision fix (a traced run of the stubbed test) would take them off the Lean slice.
3. Gate concurrency in `tier1.sh` stays the owner's gate decision (0013).
