# 0018: a delegation is checked for feasibility, and a write that cannot be ends the run

Status: slice 1 (the check and the stop). Source: the unproductive-calls report, root cause 2 and fix (c) (`/home/dt/.firstmate-homes/lung-et/data/unproductive-calls/report.md`); shape of the outcome: the `outcome-grading` report, section 3.

## Why
Task #91 asked a crew to edit four gate scripts. All four are in the crew jail's read-only `scripts/` (mounted so by `scripts/task`) and in the protected set, and the finish gate (tier1) was red on the base in the jail. Three crews ran 82 model calls and could not make one edit. Whether a task can be done is decidable from facts the harness has, **as early as the information exists**: at delegation when files are named, at the first write when they are not.

## What happens, by kind of request (`LungSpec.Feasibility`)
| the request | what the harness does | cost |
|---|---|---|
| **files named, all writable** | assigned, as before | none extra |
| **files named, some blocked** (a mixed set) | assigned; only the bad paths are excluded, and the reply names them: `Not included: blocked(readOnlyPath: scripts/x; protectedPath: ...)`. The crew stops at its first write there (below) | none extra |
| **files named, every one blocked** (the #91 shape) | refused at delegation, typed `blocked(readOnlyPath: ...)` (or `protectedPath`, `badPath`), no member started, no model call, in plain words with what to do | zero calls |
| **a directory named** | judged like a file: refused only if it lies *under* a read-only or protected entry; a directory that merely *holds* one is fine and is checked when a file under it is touched | none extra |
| **nothing named** (discover mode, the normal case) | assigned, not checked at delegation; checked at the crew's first write | none extra |
| **discover/mixed task writes a read-only path** | the jail refuses the write (`Read-only file system`); the harness reads the path from the tool result and ends the run with the typed report `blocked(readOnlyPath: <path>)` and makes no further model call | the calls up to that write, then none |
| **read_only autonomy** | never refused; changes nothing | none extra |
| **finish gate known red on the base** (any editing task) | refused, `blocked(redBase: <check>)`; probed once per base commit by the operator's `LUNG_BASE_PROBE`, unset by default | zero calls |

The refusal and the stop say, in plain words: no crew was started (or the run was stopped) and no model call was made; **what to do**: name the files the crew can write, split the task so each part names its own, or declare it `read_only` if it changes nothing.

## How
* `delegate` takes an optional fifth argument `files` (comma or newline separated). `Feasibility.judge` classifies each named path alone; `check` returns `allow excluded` or `refuse why`. `Steward.delegate_infeasible_starts_nothing` / `StewardPlan.plan_infeasible_plans_nothing`: a refused delegation starts no member, saves no record, sends nothing.
* The lists: the jail's read-only set is `scripts/task`'s `LUNG_JAIL_PROTECT` (default `spec substrate CODEOWNERS AGENTS.md scripts .config .github`, pinned equal to the script by `scripts/test_feasibility.sh`); the protected set is `scripts/protected-paths.txt`, matched as `scripts/protected-set.sh` matches.
* The first-write stop fires ONLY on a STRUCTURED failure, never on text. The python port hands every strike to `PyStrike.Reply.writeStop` (spec): it reads (1) the strike's uncaught exception (the guest's `error` field, last line `OSError: [Errno 30] Read-only file system: 'path'`: what the write tools and a bare `open` raise) and (2) the output of a command that exited non-zero (the `sh` helper's `[exit N]` header, N != 0) for the shell's refusal. The same words in a doc or log that was read and printed, in the output of a command that exited 0, or inside another exception are data and stop nothing (negative tests in `lung-check` and `scripts/test_write_stop.sh`). A `Some` report is kept in `Env.stop` and `Interp.drive` makes no further model call, so the run's report is the typed block. It is the harness-authored `blocked(kind, paths)` of the typed-outcome design, so the requester sees one shape whoever decided; no budget cut-off text.
* `lung-agent --recover` REFUSES to resume a run that ended with a blocked stop: the run writes its report to `<journal>.blocked`, and `--recover` finds it, prints the refusal naming the journal and carrying the report, and exits 1 without opening the journal or calling a model (`Refusal.recoverRefused`).
* The handlers only read and run (the base probe, the lists); every decision is in the spec (the closure gate's G2 passes with no new debt).

## Evidence (what kinds exist, and what each admits)
* **Proof** (the properties that hold for every input): `check_admit_sound`, `check_mixed_admits`, `check_refuses_all_blocked`, `check_refuses_red`, `check_discover_admits`, `check_readOnly_admits`, `task91_shapes`, `normalize_dodges`, `normalize_refuses`, `cached_toCache`, `writeBlock_readOnly`, `Steward.delegate_infeasible_starts_nothing`, `delegate_assigned_feasible`, `StewardPlan.plan_infeasible_plans_nothing`, `Calls.assigned_call_feasible`, `Refusal.writeStop_mentions`, `writeStop_some`, `recoverRefused_mentions`.
* **Boundary checks against the real thing** (the oracle is not our own assumption): `scripts/test_write_stop.sh` runs a real jailed `lung-agent` (real bubblewrap, real python, real `cp`, `sed -i`, `touch`) and asserts that the refusals THEY produce end the run with the typed block and no further model call, that a real `cat`/`grep`/`print`/`echo` that only quotes the words does not, and that `--recover` refuses the marker a real stop wrote. `scripts/test_feasibility.sh` runs a real steward process with a recording crew command: a refused delegation starts no crew and costs no model call; the probe runs once per base; the steward's protected set equals the lander's own (`scripts/protected-approvals.sh --touched`) over a corpus of paths; the jail set equals `scripts/task`'s.
* **Recorded case:** the #91 shape (`task91_shapes`, and the shell run that names only gate scripts).
* **Gate attacks / crash mutants:** none added (no gate changed except the approved cgate baseline rise, 7b5a460).
* **Admission statements.** `scripts/test_write_stop.sh` catches what no theorem can: that the real jail's and real tools' wording is what `candidatesOfLine` reads, and that quoted text is not a stop. `scripts/test_feasibility.sh` catches that the wiring really starts nothing (a process boundary) and that two independent implementations of the protected set agree. **No other new tests:** the earlier lung-check corpora and golden strings for these modules were deleted because their only oracle was the author's own assumption or a property a theorem proves (the dodge cases: `normalize_dodges`; the check corpus: `check_admit_sound` and friends; the cache: `cached_toCache`; the refused plan: `plan_infeasible_plans_nothing`). The existing differential suites (CallsCheck, PlanCheck, SayCheck, RefusalCheck) were only updated for the new constructor arguments and the schema's `files` argument.

## Accepted interim (main's independent judge, 2026-11-05)
* **(5) The run ends in the handler with a model call pending.** `Interp.drive` skips the next model call; the journal does not end in an `Outcome` record. Interim guard: the `.blocked` sidecar and the `--recover` refusal above. **Tracked: https://github.com/witt3rd/lung/issues/142** (the typed-outcome contract: an `Outcome` record ends every journal, `--recover` decides from it).
* **(3) A mixed task stops at its first bad write** with a typed blocked line; the good edits made before it stay (the harness commits the dirty tree as before) but the steward sees a partial result, not a clean done.
* **(4) Other tools wording the refusal differently still flail** (the jail refuses the write; only the python tool's exception and a failed shell command's `[exit N]` output are read).
* **(6)** The protected-but-writable set (e.g. `impl/Lung/Fleet.lean`) is checked only for named paths at delegation: the jail lets a crew write it, `validate_gate`/`land-direct` refuse it later.
* **(7)** `rework_task` and `steer_task` carry no file set: a steward can redirect an admitted crew at read-only or protected files by message; the stop catches the write, not the intent (backlog 2). `read_only` is the model's own word.
* **(8)** The base-red check is off by default (`LUNG_BASE_PROBE` unset); the probe blocks the steward up to 900 s; a red verdict is cached per base commit for the life of that steward process; the probe's exit codes are a contract with the operator's script.
* **(9)** The jail's read-only set in the spec is a copy of `scripts/task`'s default (pinned equal by `scripts/test_feasibility.sh`) or the steward's own `LUNG_JAIL_PROTECT`; it drifts if chief-run starts crews with another one. For another repository (`LUNG_TASK_REPO`) lung's lists do not apply, as in `scripts/task`. The tool schema changed (optional `files`): one cache break for stewards.

## Not here / backlog
1. The typed-outcome contract (above, issue 142).
2. The steward steer/rework redirect (7).
3. The in-jail tier1 base-red probe: a `LUNG_BASE_PROBE` that runs tier1 inside the crew jail (the red of #91), after the typed-outcome contract. Until then the base check is off by default.
Briefs, steers, the edit milestone, the reasoning log and the role profile are untouched.

## Ratchet
The generated-C gate counts the new reachable module (`LungSpec/Feasibility`) and a small rise in `LungSpec/Steward`: the six lines in `scripts/baseline-approvals.txt` (their own commit, first) carry a recorded target (the alloc total back to <= 336 by 2026-12-02).
