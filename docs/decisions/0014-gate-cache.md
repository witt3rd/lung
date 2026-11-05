# 0014 The gate cache: a slow gate that passed on these exact inputs is not run again (`scripts/gate-cache.sh`)

Status: slice 1 landed (the closure gate and the trust-ledger check); slice 2 (`lung-check`, the ledger gate and the footprint gate) landed; slice 3 (the sealed lander-family tests) is below; plan item 3 stays open. Follows 0013 (Tier 1 speed). Captain's intent: Tier 1 under 60 s for a common slice.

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

## Slice 2: `lung-check`, the ledger gate and the footprint gate
Three more gates answer a pass on the same inputs (`scripts/gate-cache.sh` names `lung-check`, `ledger`, `fgate`; the hook is the top of the gate's own `main` or script, so `tier1.sh` is untouched):
- **`lung-check`** (`impl/Lung/Check.lean`, no argument only; a miss runs the suites in a `--no-cache` child of itself, replays its stdout, and stores it if it passed and no suite said SKIPPED): it RUNS a binary, so the key is the **bytes of `.lake/build/bin/lung-check`** (a clean build at another path gives the same bytes: measured),
  the files it reads (`scripts/golden/`), and its ENVIRONMENT, which is what the brief meant by "the environment joins the key first": the kernel, the CONTENT of `bwrap`, `python3`, `git`, `bash`, `sh` (resolved on the ambient PATH and on the jail's), whether a `bwrap` jail works here (the python-executor suite SKIPS without one, and a skip is never stored),
  the libraries the binary loads, and every `LUNG_*` variable except the cache and selection knobs. `HOME` and `TMPDIR` are Tier 1's private per-run directories and are not in the key (no verdict depends on their names). A suite that learns to read a new repo file is caught by an oracle over the string literals of `impl/`.
- **the ledger gate** (`scripts/LedgerGate.lean --selftest` only): inputs `spec/ impl/ substrate/`, its source, baseline, bridges and `docs/proof-ledger.md`, which the gate REWRITES: a store takes its key after the run, so a hit means the file already holds what the gate renders.
- **the footprint gate** (`scripts/fgate.sh --selftest` only): keyed on the bytes of `lung-agent` (+ its link line), `lung-footprint` and the counting shim, its source, baseline, `mock-serve.sh`/`mock_llm.py`, the toolchain, and the same host key (its page-fault number is a kernel and library fact).
  A binary the build did not change (a slice that touches no module these executables link) is a hit; one that did is a miss: the key follows the bytes, not a guess about the closure.
No artifact (not built) = no key = a miss, and a store without a key is a no-op. A cache that cannot be written is a miss and a no-op store, tried with every home read-only and an empty cache (`bwrap --ro-bind / /`): Tier 1 passes, nothing is stored.

**Measured (LOCAL, et, `LUNG_SELECT=1`, selection base HEAD, warm `.lake`, own cache directory; before = origin/main with slice 1, after = this change):**

| slice | before | after | where it goes |
|---|---:|---:|---|
| docs only (a new doc) | 44.8 s | **20.5 s** | ledger 4.5 -> 1.7 (the Lean start), fgate 4.6 -> 0.7, `lung-check` 15.1 -> 0.4; closure 3.5 and the selector test 4.6 are what is left |
| a `def` in a leaf spec module (`spec/LungSpec/Say.lean`) | 239.9 s | 219.0 s | `lung-check` and the footprint gate MISS (their binaries changed); item 1 only: the 43 selected tests are 132 s of it (plan item 2) |

## Slice 3: the lander-family tests are sealed (`scripts/sealed-tests.txt`)
Why a Lean slice selected them (0013, step 2): the selector scans `scripts/land` and follows it to every gate script its DEFAULT text names, but the lander tests stub those (`TIER1_CMD`, `REGEN_CMD`, ...). The claim "this test runs no Lean code" is now CHECKED, not declared, and the selector uses it:
- `scripts/sealed-tests.txt` lists the sealed tests, with the Lean code each may depend on (`exe=NAME`: the one executable it really runs; `mod:M` / `only:M`: modules). For a listed test `scripts/select-tests.py` drops every Lean dependency of the static scan (`lean:*`, `bin:*`, a Lean source or the substrate) and keeps the rest: the scripts it runs and the data it reads still select it. The list is gate-defining (a change to it selects every test).
- **`scripts/test_sealed_tests.sh`** runs each listed test whole in a copy of the tree where every Lean and C source holds a line of poison (a verdict that depends on what code says fails), `lake`/`lean`/`leanc` and every `.lake/build/bin` executable but the allowed one are tripwires, and it must pass with no tripwire fired. Negative controls: a stand-in that runs `lake`, one that runs an executable, one that reads a Lean source (each rejected) and a clean one (accepted); the world itself is checked first. It is itself sealed (it runs no Lean), so a Lean slice does not select it.
- **`scripts/test_sealed_reach.sh`** (`scripts/SealedReach.lean`, selected by every Lean change, ~3 s, one Lean process): `test_land.sh` runs `lung-check --replay-land`, real Lean, so its allowance is exactly the modules `Lung.LanderCheck.replayFile` REACHES (the closure gate's walk; theorems erased): `LungSpec.Lander` and `Lung.LanderCheck`, plus `Lung.Check` (the dispatch); the check fails if the walk leaves the declaration or reaches an `@[extern]` of ours; a narrower declaration is rejected.
- `scripts/test_select_tests.sh`: on the real tree a Lean slice (`Say.lean`, `Basic.lean`, `Breaker.lean`) selects none of the sealed tests, a change to `Lander.lean`, `LanderCheck.lean` or `Check.lean` selects `test_land` and the checker, a change to `scripts/land` selects all of them; on a scratch repo `mod:`, `only:`, an unlisted test and the gate-defining list.
**Four of the five, not five.** `test_action_lander`, `test_deliver_pr`, `test_land_direct` and `test_land` are sealed. **`test_relabel_attacks` is not**: the tripwire shows it runs real Lean (the closure gate on a scratch copy, four times: attacks 04 and 05 add a module to the tree and `lake build` it; their sabotage runs and the pre-F2 run do too); it stays selected by Lean changes. Splitting the Lean attacks into their own test script would shrink it, not remove it.

**Measured (LOCAL, et, `LUNG_SELECT=1`, selection base HEAD, warm `.lake`, own cache directory; both rows are main at df7054d, with and without this slice; the machine was busy with the other lanes):**

| slice | before (df7054d) | after | note |
|---|---:|---:|---|
| docs only (a new doc) | 22.0 s | 24.6 s | same (noise; 1 test of 52) |
| a `def` in a leaf spec module (`spec/LungSpec/Say.lean`) | 262.0 s | **183.8 s** | 43 -> 40 tests; the parallel batch 172 s -> 94 s (the three lander tests in it, 106 + 100 + 24 s under that load) and the serial `test_land` (32 s) leave; the checkers are not selected |
Both Lean numbers are cold-cache misses on every gate a Lean change reaches. What remains of a Lean slice (all LOCAL, same load): the closure gate 37 s (its inputs changed: a miss; the largest single item), `lung-check` 16 s and the footprint gate 5 s (their binaries changed), the ledger gate 5 s, `lake build` 12 s, and the batch 94 s = `test_relabel_attacks` 82 s (real Lean) alongside `test_ledger_reach` 38 s and `test_gate_cache` 33 s.
Gate concurrency in `tier1.sh` is untouched (0013: the owner's decision, after the 2026-11-18 window).

## Plan (not done here)
1. (done: slice 2 above.)
2. (done for four of the five: slice 3 above; `test_relabel_attacks` runs real Lean.)
3. Gate concurrency in `tier1.sh` stays the owner's gate decision (0013).
