# 0014 The gate cache: a slow gate that passed on these exact inputs is not run again (`scripts/gate-cache.sh`)

Status: slice 1 landed (the closure gate and the trust-ledger check); slice 2 (`lung-check`, the ledger gate and the footprint gate) landed; slice 3 (the sealed lander-family tests) landed; slice 4 (a profile of a Lean slice, the closure gate's measurement, eleven more sealed tests, the attack test split) and slice 5 (the next profile: `lung-check`, the closure gate's measurements in parallel, two tests, the attack suite's scratch copy; the batch is CPU-bound) are below; plan item 3 stays open. Follows 0013 (Tier 1 speed). Captain's intent: Tier 1 under 60 s for a common slice.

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

## Slice 4: what the 184 s of a Lean slice were, and the cuts
Profile (LOCAL, et, `LUNG_SELECT=1`, selection base HEAD, cold own gate cache, warm `.lake`, `PS4='+T ${EPOCHREALTIME} ${LINENO}: ' bash -x scripts/tier1.sh`; the probe is a theorem appended to `impl/Lung/Chief.lean`, which changes no executable byte: a `def` there adds ~21 page faults to the startup count and the footprint gate (rightly) refuses it, so a proof-only edit is the representative slice; load average 7-11 on 16 cores from the other lanes). 242 s, 40 of 52 tests selected:

| step | seconds | note |
|---|---:|---|
| lints, selector, aggregates | ~5 | |
| `lake build` (Chief and what imports it) | 7.5 | |
| ledger gate (miss) | 9.6 | |
| footprint gate | 6.8 | |
| **closure gate (miss)** | **56** | one Lean process: **four** measurements (the run, the two relabel self-tests, the fixture) |
| trust-ledger check | 5.8 | a hit (the closure miss stores its `--emit`) |
| `lung-check` (miss) | 17 | |
| **test batch (40 tests, parallel)** | **126** | `test_relabel_attacks` 112, `test_ledger_reach` 57, `test_gate_cache` 47, `test_land_queue` 29, `test_select_tests` 28, `test_protected_set` 26 |

Where the closure gate's time went (timers around the steps of `measureClosure`, scratch copy): the handler-list step 1-2 s (it runs `list-tests.sh`), the walk 0.3-1 s, the classification loop 0.8-1.3 s, the G2 verdicts 0.1-1 s, and **8-12 s, every measurement, in one `for` over `env.constants.map₁.toList`**: every constant of the environment (the toolchain's included, ~250 000), to find the theorems of the `LungSpec` modules. It is the whole of the gate's cost and has nothing to do with the reach. Four measurements per `--selftest`, three more in `test_ledger_reach`, up to six in `test_relabel_attacks`.
- **The cut:** read those theorems from the `LungSpec` modules' own data (`env.header.moduleData[i].constants` for the modules whose root is `LungSpec`): the same set (a constant belongs to exactly one module). Checked by output: the whole `--selftest` stdout and the `--emit` text are byte-identical before and after (`188 of 1004` spec definitions unmentioned, the same 147 lines, the same 2 934 emit lines). Closure `--selftest` 46 s -> 18 s alone; the miss in Tier 1 56 s -> 17 s.
- **Eleven more tests are sealed** (`scripts/sealed-tests.txt`): `test_agents_md`, `baseline_monotone`, `certify`, `delta_workflow`, `gate_diff_improving`, `gen_aggregates`, `known_flaky`, `land_queue`, `protected_set`, `tier2_revert`, `tier2_watchdog`. Found by a probe: each ran whole in the poisoned world with every Lean tool and executable a tripwire; those that passed are sealed, those that did not stay selected (`test_tmp_leak_check` passed the probe but not Tier 1: its fake scripts live in the tree, and a tree under `/tmp` is invisible inside the private `/tmp` of its inner run, so the probe's own place of work mattered: the probe must run where Tier 1 runs; `test_steer`, `test_task` run `lung-agent`; `test_ledger_reach`, `test_gate_cache`, `test_sealed_reach`, `test_relabel_attacks` run `lake env lean`; `test_select_tests` fails because it asserts what the real Lean tree selects). `scripts/test_sealed_tests.sh` also adds a NEW Lean, C and `scripts/*.lean` file to every poisoned world: a slice that adds a module changes the NAMES the tests may list, and a sealed test must not care (the four sealed in slice 3 pass it too).
  `scripts/test_select_tests.sh` now checks every entry of the list, not four names.
- **`test_relabel_attacks` runs its real suite in three parallel runs** (`--no-lean`, `--only 04-hidden-names`, `--only 05-deciding-as-handler`) instead of one serial run of 35 attacks, the longest of the script; it checks that together they REFUSE every attack exactly once (a split that lost one would pass all three). Same checks, same runs, 66 s -> 32 s of wall alone (the CPU is the same).

**Measured (LOCAL, et, same conditions; before = main at e8aec0a, after = this commit):**

| slice | before | after | where it goes |
|---|---:|---:|---|
| a proof edit in one module (`Chief.lean`) | 242 s (load 9-10; CPU 549 s) | **94.5 s** (load 4-7; CPU 346 s) | closure miss 56 -> 14 s (the step, 17 s of wall); 28 of 52 tests selected (29 once `test_tmp_leak_check` was unsealed: a 1 s test), not 40; the batch 126 -> 39 s, its longest `test_relabel_attacks` 112 -> 38 s |
| docs only (a new doc, every gate a hit) | 24.6 s | 26 s | unchanged by this slice (noise; 1 test of 52) |
The wall seconds were measured at different machine loads (the other lanes never stop): the CPU seconds (`time`: user + sys of the whole run) are the comparable number, **-37%**. A run of the Lean slice at load 9-10 after the closure and sealing cuts only (before the attack split): 132 s.

What a Lean slice still pays (after): `lake build` 7 s, the ledger gate 6 s, the footprint gate 7 s, the closure gate 17 s, `lung-check` 16 s (their binaries or inputs changed: misses), then the batch (`test_relabel_attacks` 32 s alone, `test_ledger_reach` 35 s and `test_gate_cache` 35 s under load: real Lean, and the key computation of the cache's own test).

## Slice 5: the 94.5 s of slice 4, profiled again (LOCAL, et)
Profile of the same probe (a theorem appended to `impl/Lung/Chief.lean`: no executable byte changes), cold gate cache (every gate a miss: the worst case a Lean slice with a real code change pays), `LUNG_SELECT=1`, warm `.lake`, `PS4` trace, load 3-5 on 8 cores (16 threads): **~82 s** wall, 29 of 53 tests, 317 CPU-seconds.

| step | seconds | what it was |
|---|---:|---|
| `lake build` of the probe and what imports it | 5-7 | the changed module's rebuild, then its dependents; the links are 1 s each: nothing to cut |
| ledger gate 4.3, footprint gate 4.9, trust-ledger check 3.3 | 12.5 | Lean start (imports 1.0-1.6 s, elaboration of the gate script 1.6-2.4 s) is most of each; not cuttable without moving the gate sources into a compiled module |
| closure gate | 12.9 | start 3.4, import 1.6, then four measurements of ~2.2 s each (+ ~0.7 s of each in the handler loop) |
| **`lung-check`** | **15.5** | **`Lung.Members` 10 s, `Lung.Py` 3.5 s, the other 52 suites 1 s together** (timers around each suite) |
| test batch | 31 | `test_relabel_attacks` 31, `test_gate_cache` 26, `test_ledger_reach` 22 (those three alone run 97, 35 and 21 CPU-seconds), `test_heartbeat` 22 (asleep, 1.5 CPU-s), `test_select_tests` 19 |
| the rest (lints, cgate x11 at 0.4 s, `no-crash-record end` = a 2 s `sleep`) | ~9 | |

Cuts, each checked by output or by a negative control:
- **`lung-check` 15.5 -> 9.4 s: the `Lung.Members` suite ran its conformance three times in series** (the real spawner, and two broken ones it must reject), and the broken spawner whose `kill` does nothing waits out a 4 s sleep, each run spawning 64 sleepers of 2 s. The three runs are now tasks side by side (each its own spawner), and a mutant, which only has to be REJECTED, returns at its first failed check (`ok` only ever falls: the first failure is already the verdict). The real run is unchanged check for check, the verdicts of both mutants too (`twice` is rejected at its first check, `nokill` at the prompt-kill check); 10.2 s -> 4 s.
- **Closure gate 13.5 -> 10.4 s (the same `--selftest` stdout and `--emit` text, byte for byte; the Lean `PANIC` lines of the fixture, which were there before, come out in another place on stderr):** two of the three extra measurements of the negative self-tests (the relabeling with an empty handler list, and the fixture) are tasks started BEFORE the main measurement, the third (every handler module declared `refined`, which needs the main one's module list) starts right after it and runs while the 41 self-tests run; each task captures its own output and it is printed where the result is read. And `String.contains` with a string needle (~3 ms per 10 KB, ~40 times per measurement on `tier1.sh`, 0.6 s of each ~2 s measurement) is `hasSub`, linear in the text.
- **`test_ledger_reach` 19.7 -> 10.9 s alone, `test_gate_cache` 18.3 -> 13.7 s alone:** their independent Lean runs (the closure gate's measure; the ledger gate on a bogus bridge, which FAILS and so writes nothing; the three seeded wiring checks and the custom-baseline run) run side by side; the runs that write `docs/proof-ledger.md` stay in order. A mutated wiring check still fails the test (checked by editing the expectation).
- **The attack suite copies the compiled modules of its tree, not the executables** (`scripts/relabel-attacks.sh`, `scripts/test_relabel_attacks.sh`): no attack gate runs a binary (every gate is a lander script or `lake env lean --run scripts/ClosureGate.lean`, and the sealed tests of the same scripts already pass with every executable a tripwire), and 594 of the 751 MB of `.lake` are the five executables, copied nine times in one Tier 1 into a `/tmp` that is tmpfs (no reflink). The test pins the assumption: an attack that names `.lake/build/bin` fails it. Effect: **the Tier 1 batch's peak memory 15.5 -> 11.1 GB**; at the 12 GB cap the brief names the unchanged tree was OOM-killed in the parallel batch (cgroup `memory.peak`, three times), the changed tree passes. System time -2 s of 35; wall unchanged.

**Measured (LOCAL, et; the same probe, cold gate cache, `LUNG_SELECT=1`, selection base = the parent of the change, load 3-5; `lake build` excluded because lake's own cache made the "before" build free):**

| | before (main at 2d6e60c) | after (this change) |
|---|---:|---:|
| wall, gates + batch | 81.2 s | **74.0-74.5 s** (two runs; -7 s, -9%) |
| `lung-check` | 15.5 s | 9.3-9.4 s |
| closure gate | 12.9 s | 10.3-10.4 s |
| the batch | 30.9 s | 31.5-32.1 s (CPU-bound, below) |
| CPU of the whole run | 317 s | 337-349 s (+6-10%: the parallel runs spend a little more in total) |
| peak memory of the run (cgroup `memory.peak`) | 14.1 GB | 15.5 GB before the attack-suite copy change, **11.1 GB** with it |

**What stands between this and 60 s, now measured: the batch is CPU-bound, not latency-bound.** The 29 selected tests are 184 CPU-seconds alone (`test_relabel_attacks` 97, `test_gate_cache` 35, `test_ledger_reach` 21, `test_select_tests` 8, the other 25 together 24); on 8 cores / 16 threads the batch cannot finish before ~25-30 s however its scripts are arranged, so running a test's steps side by side (above) saved its own wall time alone and not the batch's. The next cuts are CPU, not overlap: `test_relabel_attacks` runs the closure gate about ten times (a control and an attack in each of the real, sabotage and pre-F2 runs; ~5 CPU-s each), `test_gate_cache` computes 150 keys (`gate-cache.sh key`, 0.05-0.1 CPU-s each, more for the two that hash the 125 MB binaries), and the three Lean-running gates each pay a 3-4 s start. Gate concurrency in `tier1.sh` stays the owner's decision (it would put 5 of the 9 gate seconds beside the batch only if the CPU allowed it: the batch is what fills the cores). Not done here: `scripts/cgate.py` (0.4 s x 11 in `tier1.sh`: a parse cache would save ~3 s; it is a gate source), the 2 s `sleep` of `no-crash-record end`, `Lung.Py`'s 3 s runaway-strike wait.

### What gate concurrency in `tier1.sh` would save (the owner's decision, 2026-11-18; not done)
The five slow gates are independent: ledger, footprint, closure, trust ledger, `lung-check` (the trust check reads the closure gate's `--emit`: run apart it measures for itself, 8 s, in parallel with the rest). Measured with the real gate commands, cache OFF (every one a miss), one after the other and then all five at once, same machine, same minute (load average 5-7):

| | seconds |
|---|---:|
| ledger 5, footprint 7, closure 15, trust ledger 8, `lung-check` 14: one after the other | **49** |
| the same five concurrently (wall = the longest, the closure gate; sum of CPU unchanged) | **16** |
So concurrency would save about **33 s on a Lean slice** (every gate a miss), 49 -> 16. On a slice where every gate is a cache hit (docs only: ledger 1.7, footprint 0.7, closure 3.4, trust 0.5, `lung-check` 0.4 = ~7 s) it saves ~5 s. The CPU is the same, so on a 4-core runner the saving is smaller (the five together use ~38 CPU-seconds: ~10 s of the 33 would remain on four cores). What it costs: the `tier1.sh` lines move (`scripts/gate-diff-improving.sh` lets a gate only ADD lines, so it is a gate-defining change the owner approves), the output of five gates interleaves unless each is captured and replayed in order, and a failure must still fail the run (`wait` on each pid, never `|| true`). Not needed for a 60 s Lean slice by itself: after this slice the serial gates are ~50 s on a miss, the batch overlaps nothing, so the 60 s target for a Lean slice needs this AND a cheaper batch.

## Plan (not done here)
1. (done: slice 2 above.)
2. (done for four of the five: slice 3 above; `test_relabel_attacks` runs real Lean.)
3. Gate concurrency in `tier1.sh` stays the owner's gate decision (0013).
