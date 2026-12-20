# The road to full VBM compliance

> Historical engineering study. Use the [Lung roadmap](../ROADMAP.md) for current priorities and completion criteria.

Where lung stands against the Verified Bare-Metal (VBM) architecture, measured, and what stands between here and full compliance, in order. Measured 2026-11-15 on `main` at `45d0b5c`. Re-run the commands in §8; do not trust this page after a week.

## 1. Why this document exists

For several days the reports said what had landed (a dispatcher, an orchestrator, a supervisor, specs for a jail set and a branch name). They did not say where lung stands against VBM's own yardstick. That left the owner unable to tell whether the work was closing the gap. The honest answer, measured below, is: **the decisions moved into proved Lean, which is the right direction, but the Lean code we wrote around them was never brought under the compliance gate, and a large part of it does not meet the standard yet.** This page says exactly how far, and what closes it.

## 2. The standard (VBM, from `~/donald-azkg/lean4c.md` §0)

The system is Lean specified and proved; what runs is the C the Lean compiler emits from it. Every executable definition is exactly one of:

- **Specified**: a Lean definition with theorems, or mechanically derived from one.
- **Boundary**: I/O or foreign code only, small, named, with a written contract, a conformance suite that can fail, and an entry in the **trust ledger**. **A boundary never decides**: if another correct implementation could change what the system does, it is deciding and belongs in the spec.

There is no third class. The measures (each is computed, none is a label):

| Measure | Meaning | Today's gate |
|---|---|---|
| **Specified share** | spec mass / executed mass of a binary (expression nodes) | reported only; the floor is the absolute unspecified mass (decision 0064) |
| **Deciding glue** | code outside the spec that parses domain data, branches on domain types or chooses actions (the gate's rules C/P/B/K, blind to labels) | reported, with a dated debt file, for `lung-agent` only |
| **Handler / boundary mass** | hand-written non-spec Lean; must shrink to named ports | `lung-agent` only |
| **Ledger entries** | everything we do not control, each with a contract and a plan | 50 entries (T01 to T45 and others) |
| **Outside the gate** | shell, Python and C that run but are not Lean | **not measured at all** |
| **Compiler trust** | that the emitted C agrees with the Lean | assumed (`docs/trusted-compiler.md`); four options, none built |

## 3. The scoreboard

Per shipped binary. The gate was run with `--module M --entry M.main` (it measures only the closure of one entry; before this page nobody had run it on anything but `lung-agent`).

| Binary | Specified share | Spec | Handler | Unverified | Deciding glue |
|---|---:|---:|---:|---:|---|
| `lung-agent` | **77.9 %** (floor 76.05) | 349,016 | 82,680 | 16,278 | 26 defs, 21,942 nodes (4.9 %) |
| `lung-orchestrate` | **70.4 %** (below the floor) | 59,462 | 2,866 | 22,183 | 13 defs, 8,386 (9.9 %) |
| `lung-dispatch` | **37.7 %** | 23,333 | 0 | 38,524 | 33 defs, 14,246 (23.0 %) |
| `lung-queue` | **0 %** | 0 | 0 | 12,029 | 7 defs, 7,811 (64.9 %) |
| `lung-protected` | **83.8 %** | 9,876 | 0 | 1,911 | 1 def, 979 (8.3 %) |

Reading it: only `lung-protected`, the newest and smallest, meets the standard. The vendored `vbm-*` libraries count as specified while their pin verifies, which is why the orchestrator's cores are in "Spec". The "Unverified" column is mostly **our own interpreter and adapter modules, which are not classified as handlers** (the gate's `scripts/closure-handlers.txt` lists 30 modules, none of the new ones): each needs a port, a conformance suite and a ledger entry before the gate treats it as a handler, and none has been through that.

**Where the deciding glue sits in the new binaries** (code that should be in `spec/`):

| Module | Deciding | What it is |
|---|---|---|
| `Lung.DispatchRunCli` | 3,675 (7 defs, 69 %) | decodes the run spec, composes the event |
| `Lung.DispatchTick` | 3,142 (4 defs, 52 %) | the tick's profile reading and exit-code choice |
| `Lung.PoolRows` | 3,037 (10 defs, 30 %) | reads store rows into the spec's types (parsing domain data) |
| `Lung.PoolQueue` | 2,798 (4 defs, 46 %); the `cli` and `claim` defs alone are 5,289 | argument parsing and claim handling |
| `Lung.DispatchHost` | 818 (6 defs, 33 %) | host readings |
| `Lung.DispatchRun`, `DispatchMain` | 451 and 325 | supervision loop, routing |

**Outside the gate, running today:** `pool/claim` (656 lines of bash that still decide branch names, environment, prompt and spec), `scripts/task` (164, the jail and the finish check), `pool/pool-fold` (64, Python), `pool/lung-q` + `lung-q-git` + `git/fold` + `loop` (260): about 1,200 lines that decide and have no spec. (`scripts/*.sh` is a further 4,876 lines, mostly Tier 1 tests and gates; those are development machinery by AGENTS.md and are not counted as debt.)

## 4. What the last days did, in these terms

Gained, real:
- **Decisions moved out of shell into proved Lean**: who may run (`vbm-dispatcher`: `Pool.guard/choose`, `Tick`, `Run`, 21 proved claims), how a run is supervised, the typed event (`LungSpec.PoolEvent`), the jail's protected set (`LungSpec.JailProtect`, shell deleted), the branch a retry gets (`LungSpec.WorkBranch`), the shell glob (`ShellGlob`), the choice differentially tested against the old Python (300 scenarios, which found one spec defect).
- **The old claim script is no longer deciding** on all five hosts: claiming, lease, finish and outcome are the Lean machines' now.
- Everything new is in the C-extracted regime and checked by suites that can fail.

Not gained, and not visible until now:
- The interpreters and adapters we wrote (table above) **are unclassified code with deciding glue in it**. The standard says they should be near-empty ports. They are not yet.
- The gate was never pointed at the new binaries, so no floor, ratchet or debt file protects them. They could have grown worse unobserved.
- The orchestrator binary is below the floor; the dispatcher and queue binaries are far below it.

So: the direction was right (decisions into the spec), the instrument was missing, and the interpreter layer is unfinished work rather than finished work.

## 5. The gaps, and what closes each

| # | Gap | Closed when |
|---|---|---|
| G1 | No measurement of the pipeline binaries | the scoreboard of §3 is generated by one command and printed at every landing; a per-binary floor equal to today's value ratchets (never falls); the stale debt entries are removed |
| G2 | Shell that decides (about 1,200 lines) | `pool/claim`, `pool-fold`, `lung-q*`, `loop`, `scripts/task`'s decisions are Lean; decision 0043 slices 2–5 and the jail/finish-check spec |
| G3 | Deciding glue in the new interpreters (about 30,000 nodes) | each of the modules above has 0 deciding defs: the decode and compose logic is `LungSpec` (with theorems and vectors), the Lean left is moving bytes |
| G4 | The interpreters are unclassified | each remaining non-spec module is a named handler: a port contract in the spec, a conformance suite, a ledger entry (psql, git, process spawn, clock, doppler) |
| G5 | Each interpreter's control flow is hand-written | one generic driver, proved once to refine its machine (a trace-refinement theorem); the three drive loops become instances |
| G6 | The legacy harness is the biggest unverified mass of `lung-agent` (Fleet and Chief 15,163, harness 20,728 nodes: about 44 % of its unverified mass) | the dispatcher and orchestrator replace what they cover, and the old code is deleted; the rest is extracted as `vbm-agent` |
| G7 | The compiler is trusted | at least the step functions are validated: differential run against the kernel-evaluated spec, `Lean.trustCompiler` removed from the permitted axioms, and translation validation piloted on the smallest function |

## 6. The order, with honest estimates

The order is chosen so the instrument comes first, and so each step makes the next measurable.

1. **Make it visible (G1)**. One day. Scoreboard, per-binary floors at today's values, classified debt with dated burn-down per AGENTS.md. After this, no change can lower a binary's share unseen, and every landing reports the delta.
2. **Finish 0043 (G2)**. About a week. The slices 2–5, each deleting shell, each landing with its numbers. Ends with `pool/claim` gone and the pipeline wholly Lean (plus `scripts/task`, TEMPORARY).
3. **Drive the deciding glue out of the new interpreters (G3, G4)**. One to two weeks. Module by module, starting with the largest (`DispatchRunCli`, `DispatchTick`, `PoolRows`, `PoolQueue`): move the decode and compose logic into `LungSpec` with theorems, leave byte-moving, classify what remains as a handler, ledger it. Each module ends at 0 deciding defs. The pool fleet does the spec work in parallel (this worked for `WorkBranch` and `JailProtect`); a person finishes the proofs it leaves.
4. **The generic proved driver (G5)**. One to two weeks, parallel to step 3. One theorem replaces three hand-written loops.
5. **Compiler trust, pilot (G7)**. Start in parallel; the cheap option (differential step-function tests, a one-line axiom permission change) first, then translation validation on one function.
6. **Legacy deletion and `vbm-agent` (G6)**. Weeks. This is the largest piece and is last: it depends on the new pipeline carrying the load.
7. **New components born compliant**: reviewers, capacity, observer start with the gate on from their first landing.

Estimates: **the pipeline (steps 1–4) is three to four weeks of work from here; full compliance including the agent (step 6) is several weeks beyond.** These are estimates, not promises; the first thing step 1 does is replace guesses with numbers.

### Worker and framework acceptance contract

This section is current supporting material for the [canonical roadmap](../ROADMAP.md#the-application-framework-and-the-factory). It does not inherit the historical estimates above. It specifies required evidence, not a release or deployment.

Lung owns runtime, authorization mechanisms and delivery assurance. Applications supply domain meanings, policy, application adapters and deployment configuration. For each slice check core/Std and the family registry first; start with `vbm-work`, `vbm-dispatcher`, `vbm-orchestrator`, `vbm-llm` and `vbm-journal` for work, scheduling, routing and records. Land unwired Lean contracts, invariants and reachable witnesses first, then wire the port and remove the old path together, without flags. Check each implementation at the process boundary.

**P0 Secure Worker Runtime — first milestone: one bounded job.** Specify an authenticated database login → authorized scope → host profile relation. A logical worker name is not authentication. Require a dedicated non-admin login, no inherited elevation, no identity administration and no unrelated application or customer data. Derive profile scope from the authenticated session even through privileged routines; reject missing or ambiguous bindings. Keep provisioning credentials outside workers. Inventory every operation of the complete job before granting narrowly scoped access.

Run the actual signed binaries against isolated fixtures with that login. Record the effective principal, release digest, job and lease identifiers, typed outcomes and independently observed effects:

- Submit one job under a spend breaker, resolve profile, allowance and model route, exercise steward planning, claim, renew, execute, report and verify the expected terminal result and recipient effect. Neither HTTP health, an empty queue nor queue-only probes count.
- Race claims at capacity, drain without new admissions, finish existing work, expire a lease and demonstrate recovery through retry exhaustion. Reject stale completion and reconcile uncertain effects before retry.
- Attempt cross-scope reads and writes, forged profile selection and identity changes; require denial or scoped invisibility and independently verify unchanged state. Pair each denial with a positive control so an outage cannot pass.

**P0 Portable Cloud Runtime — required for adoption.** Build twice from signed source and pinned public inputs, compare image digests and verify signature and provenance before deployment. No private ancestor or temporary patch. Provider adapters implement the same deploy, drain, upgrade, observe and rollback contract. Repeat the worker canaries on each target.

Publish signed tag, commit, binary and image digests, ordered migration IDs and prerequisites, old/new binary–schema compatibility results, canary records and residual trust assumptions together. Expand scope bindings and grants before rollout; verify the prior restricted binary on the expanded schema before contracting. On failure drain, reconcile leases and effects, restore the last compatible signed restricted image and bindings and rerun canaries. If none exists stay drained; never restore administrator access. Defer destructive contraction until rollback dependencies retire.

**P1 Verified Identity & Consent.** Bind scoped mappings and confirmations to account generation, evidence version and validity interval. Enforce exclusivity atomically at commit; race otherwise valid overlapping approvals and reject stale generations.

**P1 Evidence & Correspondence.** Apply [Correspondence](https://github.com/witt3rd/correspondence/blob/5bb45019868d681e9eb9f4d8e328d906aa2fcf73/DISCIPLINE.md): trace each actionable conclusion to immutable source versions, provenance, qualifications and freshness. Ask what omitted distinction could change this decision. Require renewed review on material premise changes; a proof of the encoded rule does not validate its translation.

**P1 Verified Delivery & Acceptance.** Record implementation, deployment, observed behavior and business acceptance as distinct claims with independent evidence and explicit unknowns. Link the original requirement to the theorem, deployed digest, recipient observation and authorized downstream acceptance; no earlier stage implies a later one.

**Assumptions to challenge:** database authentication and effective grants match the intended scope, deployment adapters preserve the identity boundary, signing and provenance bind the executed artifact, and downstream authorities faithfully express the business requirement. Name the independent observations for each, shared failure modes and any unresolved assumptions. Do not retain credentials or customer data as evidence.

## 7. Rules from here

- No Lean module lands unclassified: a new binary appears on the scoreboard in the landing that creates it, at a floor equal to its first measurement.
- Each landing says what moved on the scoreboard (specified share, deciding defs, shell lines removed).
- A handler that decides is a defect, not a classification.
- A report to the owner leads with the scoreboard, then what changed.

## 8. How to re-measure

```
# per binary (on a built tree): the closure of one entry
lake env lean --run scripts/ClosureGate.lean --module Lung.OrchestrateMain --entry Lung.OrchestrateMain.main
# the agent, with its handler and deciding detail
lake env lean --run scripts/ClosureGate.lean --handlers --top
# the shell outside the gate
wc -l pool/claim pool/pool-fold pool/lung-q pool/lung-q-git pool/loop pool/git/fold scripts/task
```

Numbers are expression nodes of the executed Lean closure (toolchain excluded); vendored `vbm-*` libraries count as specified only while `.land/pins.lock` verifies them.

## 9. Throughput, separate from compliance: what limits parallel landing

Measured 2026-11-15 (six disjoint one-line items queued at once; traces in `~/.lung/kept/*/trace.jsonl`; a Tier 1 timing on an idle 20-core host). VBM compliance is about what the system is; this is about how fast it lands work, and it was misdiagnosed for a week.

| Finding | Evidence |
|---|---|
| **Repeated validation is the main waste.** Landing is serial at the tip of `main`; every lander that loses the race revalidates the whole commit. | six items cost ten validations; one item (et) paid 910 s + 1306 s + 650 s for a one-line file; 5 of 14 traced items repeated, all in the concurrent batch, none in sequential runs |
| **Two concurrent Tier 1 runs barely slow each other on a quiet host.** CPU contention was the wrong explanation. | Tier 1 alone 196 s; two at once 222 s and 223 s (idle 20-core mcfeely, warm build, gate cache off) |
| **A pool validation costs 2-5 times a warm Tier 1.** | 419-1091 s in the pool against 196 s warm; landings on a quiet host report 283-452 s: the scratch worktree rebuilds cold |
| **A busy shared host is slow, and the admission rule cannot see why.** | `et` runs a third party's Chromium job (load 33); the claim guard reads the pool slice's pressure only |

Fixes, by payoff (each one is a change to validation, none to the worker):
1. **Validate a train, not a race.** Ready commits validated as one speculative combination and landed together; a failure drops that commit and revalidates only those behind it. Cost per N items goes from up to N runs each to about one. (The VBM rule, "everything runs once on the rebased combination", is what a train does.)
2. **Start the scratch worktree from a warm build.** On btrfs a reflink or subvolume snapshot of a built tree is instant; this removes the cold rebuild (about 100-250 s per validation).
3. **Admission reads whole-box load**, not only the slice's, so a host that someone else is using does not claim validation-heavy work.
4. **A remote validator is worth building only for 1:1 cloud sandboxes** (small agent sandboxes, validation packed on a few large hosts): the cost is a pushed branch and a typed result, and the orchestrator's `validate` port already carries `validated`, `unavailable` and `moved`. For the LAN fleet, five 16-core hosts already are the big iron; splitting adds transfer and removes nothing.

Open: the cause of the 2-5x gap is inferred (cold scratch build plus shared load), not yet broken down by phase; the first step of fix 2 is to time the lander's phases.
