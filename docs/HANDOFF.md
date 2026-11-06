# HANDOFF: lung, as of 2026-11-03

Read this first, then `AGENTS.md`, then `docs/decisions/0008-goal-and-yardstick.md`. It is written for an agent (or the captain) picking the work up cold. Everything
here was checked against the tree on the date above; numbers come from the gates, not from memory.

## 1. What lung is, and what it is for

**Lung** (`~/src/witt3rd/lung`, private repo `github.com/witt3rd/lung`) is a **verified bare-metal agent harness (VBMA)**: Lean 4 for specification and proof, C23
for the (small, trusted) substrate, successor to `~/src/witt3rd/rung`.

**The method** is `~/donald-azkg/lean4c.md` (and `lean4c-sdlc.md` for review/CI): *specify the entire system in Lean and generate C that is correct by construction,
fast, resource-efficient and safe.* Proofs live in the `Prop` universe and erase at compilation; the C that remains has no defensive branches the proofs made redundant.

**The system** (the blueprint) is what we learned from pi, codex, opencode, grok, deepseek, firstmate and rung: a harness (the agent loop, context management, parallel
tool calls, journals, recovery, quotas), a **fleet** (principal -> chief -> steward -> crew, with validators), the **beings** built on it (Cookie, Augur, Forge), swarms,
long-term memory (Prospecta), distribution across the fleet's machines, self-improvement. The rung-fleet proposition ledger (section 6) is **one input** to the
blueprint, not the blueprint.

**The yardstick** (decision 0008) is the distance between the *generated C* and the VBMA claims, not ledger counts and not "handler mass". Four things:
1. what runs is what was specified (the driver only performs I/O through ports);
2. guarantees about the C Lean emits (no panic path, no allocation on the hot path, in-place update, erased proofs leave no residual checks);
3. a verified boundary (the C substrate and every FFI contract);
4. bare metal (thread-per-core, arenas, ring mailboxes, no libc malloc).

If you are ever unsure what to work on: pick the item that most reduces the distance on those four.

## 2. The captain's invariants (decisions 0006, 0007; `AGENTS.md`)

1. **Lean and formal verification are at the core of everything.** Behaviour lands as a spec and proofs first; driver code is for I/O, not policy.
2. **One agent core.** There are no kinds of agent: every agent has the full capability set. A role (chief, steward, crew, validator, solo) is a **profile**, i.e. data,
   never a code path. *No new role-specific code in the driver.*
3. **Everything outside the core is a port**: a contract in the spec, at least one implementation, a conformance suite; theorems generic over every compliant
   implementation; the core names no concrete backend.

Also standing: no iteration cap, no invented `max_tokens`, nothing refused for size (excerpt head+tail, keep the whole text out of line); only *named, printed* safety limits
(`docs/limits.md`, `lung-agent limits`). Reports must be accurate: **"verified" is reserved for `proved` ledger entries**, never quote a definition count without its mass,
and never call a handler "verified" (it is "named and tested").

## 3. Where things are

```
spec/LungSpec/    the locked specification and its proofs (the governance surface). ~50 modules. Changes need the captain's approval (CODEOWNERS);
                  the mechanical approval gate is deferred ("wait until churn lowers"), so for now land them and flag them in the report.
impl/Lung/        Lean driver code: the interpreter, ports, handlers. Compiles to C with the spec.
substrate/        C23: http.c (HTTP/1.1 over TLS, the toolchain's static OpenSSL), journal.c (append + fsync), HMAC. Trusted, unverified.
scripts/          gates (tier1.sh, tier2.sh, ClosureGate.lean, LedgerGate.lean, AxiomGate.lean, cgate.py), tests (test_*.sh), mock_llm.py, wt.
docs/             decisions/0001..0008, studies/, trust-boundary.md, limits.md, plan.md (older roadmap), proof-ledger.md (generated), this file.
```

Spec modules by concern (read in this order to understand the machine):
- `System.lean`: the closed alphabets (`SEvent`, `SEffect`), `Profile`, `Core` (the machine as a record whose laws are fields), `Reach`, the system invariants.
- `AgentCore.lean`, `Agent.lean`, `Handoff.lean`, `Context.lean`, `Admission.lean`: the agent state machine (budget, reserve, retries, elision, compaction/handoff, steers).
- `Turn.lean`: the tool turn (held reply, per-call checks, parallel batch, ordered results) and `turnCore`; `Tools.lean`: registry, policy, the doom-loop guard.
- `Verifier.lean`/`Gate.lean`: the finish gate.  `Persist.lean`: the journal as a port (`LogPort`), `journaled`, `replay`, `recover_eq`.
- `Host.lean`: `hostStep`, the pure loop step that returns the *actions* the interpreter must perform, in order (record first, ack after record, steers ahead of the queue).
- `InboxIntake.lean`: exactly-once intake, steers, stop requests as cancels.  `Codec.lean`: the journal's JSON codec with round-trip theorems.
- `Steward.lean`, `Chief.lean`, `Delegation.lean`, `Fleetwork.lean`, `Away.lean`: the fleet as pure steps (cap, complete brief, validator != author, landing needs authority, holds).
- `Policy.lean`: call breaker, cost, derived limits, window/model precedence, redaction.  `Laws.lean`, `Liveness.lean`, `Fence.lean`: system laws, termination, one writer.
- `Ledger.lean`: the obligation ledger (data).

Implementation modules (`impl/Lung`): `CoreMain` (the `lung-agent` entry), `Interp` (`drive` performs `hostStep`'s actions), `Roles` (solo/steward/chief profiles via `LUNG_ROLE`),
`Env`, `Store` (out-of-line content, one redaction door), `ModelCall`/`Llm`/`Native`/`Http`/`Copilot`/`CopilotNet` (model access), `Ports`, `Jnl` (chained, signed, fenced journal),
`InboxPort`/`Inbox`, `Verifier`, `Members` (process spawner), `Fleet`/`Chief` (steward/chief verb glue), `Ledger` (file/GitHub ask ledger), `Instances` (instance index), `Limits`,
`Models`, `Breaker`, `Instructions`, `Sim` (`lung-sim`), `Check` (`lung-check`). `Runtime.lean`, `JournalIO.lean`, `Durable.lean`, `Skeleton.lean` are older code (see section 9).

## 4. Working rules (non-negotiable; the tooling enforces most of them)

- **Every change is made in a Worktrunk worktree**, through `scripts/wt`: `scripts/wt switch -c <branch> --yes` creates `~/src/witt3rd/lung.wt/<branch-with-dashes>`. Land with
  `scripts/wt merge --yes` (rebase, Tier 1 as the pre-merge gate, merge, push, then Tier 2 in the background on main). A `pre-commit` hook (installed by `scripts/wt`) refuses commits on
  `main`. The primary clone stays on `main` and is never edited. `mise.toml` must not pin `wt`.
- **Toolchain:** Lean 4.35.0 via mise. Run everything as `mise exec -- ...`. Build: `mise exec -- lake build lung-agent lung-check lung-sim` (and `LungSpec`).
- **Never** `sorry`, `admit` (the grep reads comments too, so avoid the word), `axiom`, `unsafe`, `implemented_by`, `csimp` (`-- tier1-allow` exempts a line). A hard proof means decompose
  the task, never weaken the statement.
- **Live model calls cost money.** Anything that starts agents (stewards, crews, schedulers) is never tested against a paid model without hard caps and a watcher: `LUNG_MAX_TASKS`, the
  depth guard, the call breaker (`LUNG_CALLS_PER_HOUR`, default 300, machine-wide), a short `timeout`. Test orchestration with caps of 1-3 first. Check a build with `&&`, not `;`, and
  read the first minute of output. The origin of all this: a recursion incident (584 worktrees, 585+ paid calls).
- **Tests use the mock model** (`scripts/mock_llm.py`, offline). Tests that start mock servers must kill them (a leaked server holding a port once hung a test for 10 minutes). Do **not** use
  `pkill -f` patterns (the session guard refuses them); use exact pids.
- **Gates must be able to fail** (`docs/studies/check-failure-modes.md`, five ways a check cannot fail): every gate has a negative self-test; counts come with mass; "spec" in a name is not "proved".
- Conventional Commits with trailers (`Task-ID:`, `Agent-Run:`, `Feature-Flag:`). No secrets in the repo (doppler holds them). The Mac Studio is read-only by convention; fleet-ops is handled by its
  own agent; system updates only via `omarchy update` (see `~/AGENTS.md`).
- Models: Copilot `claude-sonnet-5.5` is preferred (`LUNG_PROVIDER=github-copilot`); OpenRouter `deepseek/deepseek-v4.1-flash-1017` otherwise. Per role: `LUNG_MODEL_<CHIEF|STEWARD|CREW|VALIDATOR>` >
  `LUNG_MODEL` > the house default. Run with `doppler run -p fleet -c dev_work --`.

## 5. The gates

- **Tier 1** (`mise exec -- scripts/tier1.sh`, pre-merge, about 2.5 minutes): forbidden constructs, build with zero warnings, spec-lock and axiom scan, **every quick ratchet** (the C substrate symbol gate, the generated-C gate, the closure gate incl. handler mass, the ledger gate; each with a negative self-test), the conformance suites (`lung-check`:
  journal, inbox, verifier, classification, python, stream folding, members, ledger, instructions, model call, ports, copilot, store, instances), the proof-ledger gate, and the end-to-end tests
  (`test_core*.sh`, `test_host.sh`, `test_steer.sh`, `test_cli.sh`, `test_limits.sh`, `test_breaker.sh`, `test_overflow.sh`, `test_stream.sh`, `test_journal_sig.sh`, `test_githook.sh`, ...).
- **Tier 2** (post-merge, on main, background; log under `.git/wt/logs/*/project/post-merge/tier2.log`): everything in Tier 1 (so the ratchets), then the slow checks: `leanchecker --fresh`
  over `LungSpec` and `Lung`, the axiom gate (only `propext`, `Classical.choice`, `Quot.sound`), and the nanoda external checker over the exported proofs (about 73k declarations).
  A Tier 2 failure on main means: fix it in a worktree.
- **The closure gate** (`scripts/ClosureGate.lean`; `--top`, `--show CLASS`, `--handlers`, `--write`): every definition `lung-agent` reaches, classed as spec / refined / handler / boundary / toolchain /
  UNVERIFIED, with *mass* (expression nodes). A **handler** is a module with a named, recorded conformance suite that Tier 1 runs (`scripts/closure-handlers.txt`) *and* exercises every verb it must (`needs=`).
  "Handler" means **named and tested, not verified**. Handler mass is ratcheted (it may only fall unless re-based on purpose with `--write --target N`); a re-base records its target (`handler_mass_target`) and every gate run prints `handler mass is N above target` while the mass exceeds it; the **specified share** (spec mass / all executed mass of ours: spec+refined+handler+boundary+UNVERIFIED, toolchain excluded; 25.28% = 42,943/169,863 on 2026-11-03 before the F2 measurement correction, which stopped hiding private and compiler-aux definitions: 27.02% = 55,494/205,324 now; 9.14% with the toolchain then) is printed on every run and ratcheted by the baseline line `specified_share S T`: it may only rise, a fall fails, `--write` refuses to lower it, and a relabel between non-spec classes cannot move it (negative self-tests; `scripts/land` and `scripts/deliver-pr` report it).
- **The trust ledger** (`docs/trust-ledger.md`, gate `scripts/trust-ledger-check.sh`, in Tier 1): one entry per thing outside our control that lung executes or depends on (C substrate, OpenSSL, libc, the Python guest and its jail, processes, the Lean toolchain, the OS, tools, model APIs, and the handler modules). The required set is derived from the tree and the closure (`ClosureGate.lean --emit`), so a new boundary with no entry fails and relabeling cannot shrink it; it prints `trust ledger: N entries`, quoted by `scripts/land` and PR bodies.
- **The ledger gate** (`scripts/LedgerGate.lean --write` regenerates `docs/proof-ledger.md`): `proved` may only rise; new open claims are allowed.
- **The generated-C gate** (`scripts/cgate.py`; `--top`, `--write`): follows the calls in the C Lean emits, from the machine's entry points (host step, inbox decision, fleet verbs, recovery), and counts allocation
  sites, indirect calls (`lean_apply`), panics (must be 0), in-place reuse checks and refcount ops over the reachable functions. Alloc/apply/rc may only fall. It is a ratchet toward zero, **not a proof of zero allocation**. `scripts/fbip.py` (Tier 1) splits the allocation sites of the named state updates into reuse fallbacks and fresh ones.
  Counting whole C modules (as the first version did) overstated the machine badly: most of it is proof scaffolding the compiler emits and never calls.

## 6. State of the work (numbers from the gates, 2026-11-03)

**Deciding-code windows (2026-11-05): WINDOW ONE PASSED.** Run 42001483788 was green on Tier 1, Tier 2 and e2e on the runner; specified share about 70% against the 58.3% target; the Chief and Fleet debt entries are gone before the 2026-11-19 cliff. Next: window 2 (2026-12-02) and window 3 (2026-12-16) (`scripts/closure-deciding-debt.txt`).

**Correction (2026-11-05, roadmap v3 scout; re-measured on et at `6d306a9`): the share figures 73.0% and 85.3% are not gates.** The ENFORCED targets are zero deciding definitions past their due dates (2026-12-02 and 2026-12-16; 11,547 mass in 11 defs today, 0 past due), plus the ratchets (the share floor is 67.87%; the measured share is 67.91% = 156,460 spec / 230,381 executed), plus the pure-handler burn-down to zero by 2027-01-31. 58.3/73.0/85.3% were burn-down-plan projections: no `73.0` or `85.3` appears in `ClosureGate.lean`, the baseline or the debt file. Clearing all 11,547 deciding mass gives about 71.5-73.1% at the 2026-12-16 gate (71.2% at the conversion measured since the plan); 85.3% is not reached on that path, it needs about 39k handler mass replaced by proved spec.

**The road beyond the 12-16 gate.** What moves the share past ~73% is the pure handler mass, 71,153 today (named and tested, not verified), held mostly by `Lung.CoreMain` 6,865, `Fleet` 5,288, `Interp` 4,692, `Roles` 4,587, `Instances` 4,258, `Python` 3,431, `ModelCall` 3,380 and `Jnl` 3,380 (about 36k of it; then `Members` 2,399, `Limits` 2,331, `Instructions` 2,306, `Copilot` 1,845, `Ledger` 1,775; per-definition masses: `data/vbm-roadmap3/scratch/handler-defs.out`, 330 defs). It is converted by moving each decision into a plan record plus a proved spec function that the driver only executes, bottom-up as `vbm-*` components (`vbm-llm`, `vbm-jail`, `vbm-tools`, then the agent trio `vbm-agent-fleet`, `vbm-agent-harness`, `vbm-agent-core`), never by relabeling an I/O interpreter as spec (a pin needs a boundary-module list first). Effort in slices (roadmap v3 estimates): `vbm-jail` 6-9, `vbm-tools` 12-18, trio 30-46 (fleet 10-14; harness and core await seam slices); the target is zero pure handler mass by 2027-01-31.

**The system works.** `lung-agent` is the interpreter over the proved machine (`Lung.CoreMain`). It has run live (three chief runs: chief -> steward -> crew -> validator PASS -> chief's validator PASS) against a file
ledger; bugs found live were fixed with Tier 1 tests. The grant -> steward-land -> chief-close chain has **not** been run live. Nothing is left running; no merge authority has ever been granted.

**Proof ledger** (`docs/proof-ledger.md`, generated; the slugs are rung-fleet propositions): **31 proved, 26 partial, 8 open, 8 limit, of 73** (re-based from 34 on 2026-11-03: "proved" means proved about code `lung-agent` runs, and the ledger now has a generated "reached by lung-agent" column; `three-roles`, `duplicate-delivery-is-idempotent` and `an-observer-cannot-prompt` cite only model theorems and are partial). Proved include: the call budget and spend cap (which bound ISSUED CALLS, cap = budget + 1, not real spend: `docs/limits.md`), the channel rule (of the machine, not live until intake stamps channels and senders), every effect
permitted by the profile, every commission ends (a well-founded measure), replay reproduces state (codec round trips included), the ladder moves only along declared edges, the tree of depth three (the binary's guard is `LungSpec.RoleGuard.refusal`, proved by `admit_iff_depth_rule` and `no_fourth_level`; the env value read is `parseNat`, fail-open on garbage, pinned by `lung-check`), list/read never write,
irreversible actions need authority, the durable record is the delivery. Open: host layer for chief/steward, crew isolation, chiefs not sharing context, fleet-verbs-as-registry, external-reference-is-not-state, model downgrade
needs authority, bounded memory/allocation. Read the ledger for the partials: each states exactly what is still open.

**Closure** (what `lung-agent` executes): about 270 spec definitions (about 38k mass), about 390 handler definitions (about 125.3k mass, ratcheted; the 125.7k target is met, see closure-baseline.txt), 6 UNVERIFIED definitions (about 2.6k, all in `Lung.CopilotNet`: GitHub token
exchange and device login, which need live GitHub). Outside the counts and unverified: the C substrate (`substrate/*.c`), the Python guest (`impl/Lung/guest.py`), the Lean compiler/runtime, OpenSSL, the OS.

**Generated C of the machine** (cgate): 127 functions reachable from the entry points, **336 allocation sites, 6 indirect calls, 0 panics, 137 in-place reuse checks.** Handler mass: 71153 mass (`handler_mass` in `scripts/closure-baseline.txt`). The remaining indirect calls are profile data that is function-valued (tool
registry and rules, the `continues` predicate) and the generic `State.modify`. The allocation is concentrated in `Chief.verb` (79 sites), `agentStep` (45), `Steward.verb` (33), `turnStep` (30), `Task.step` (25): all `List`-shaped state.

**Features built** (all journal-first, all tested offline): the single agent core with solo/steward/chief profiles; context economy (out-of-line store, bounded admission, elision, handoff/compaction); native tool calling and a Python executor;
parallel tool batches with ordered results; the finish gate (`LUNG_VERIFY`, `LUNG_REQUIRE_PATTERN`, `LUNG_REQUIRE_CHANGE`); steers and exactly-once inbox intake; the chained, HMAC-signed, **fenced** journal (one live writer, `flock`); crash recovery
(`LUNG_CRASH_AFTER` for injection, `--recover`); the fleet (chief takes asks from a ledger, hands them to stewards, validators judge, landing needs the principal's grant, holds are keyed and resolved with `lung-agent resolve`); the
steward/chief **queue journals** (their task/ask tables are the records of `queue.journal`, a projection with last-wins); **reconcile** on restart (a fresh steward or chief is told of work left in flight); the instance index (`lung-agent ls|stop|watch|retire`; liveness by **heartbeat**, decision 0010: a sidecar writes `<journal>.beat`, `ls` shows alive/stalled/dead/unknown from a fresh beat AND the journal lock, and exits non-zero while any member is not alive and not retired; no beat = unknown = dead, never idle); **away state** (`lung-agent away on|off`, filters the chief's ledger notes); the call breaker; named limits; AGENTS.md/instructions discovery; Copilot OAuth.

**Recent decisions worth knowing:** decision 0006 (one core), 0007 (system proof architecture; its progress log in section 10 is the running history), 0008 (goal and yardstick). 0005 is the fleet model.

## 7. What is left, in the order the yardstick gives

1. **Take the verbs' item lists down** (the next step I would take). **Landed:** the flat `Out` record (`state`/`reply`/`acts`, `LungSpec.Chief` and `LungSpec.Steward`: the `State × Reply × List Act` nests allocated twice on every return, 403 -> 355 allocation sites); `State.modify`, `State.start` and `State.finish` edit through the structural-recursion helpers in `LungSpec.InPlace` (`modifyBy`, `snoc`, `keepIf`, each *defined* to equal `List.map`/`++`/`List.filter` by `modifyBy_eq`/`snoc_eq`/`keepIf_eq`, so every theorem about the library function holds of them; that an unshared list is then edited in place is the compiler's reset/reuse, trusted, not proved); and the steward's exits and member edits built once, capture-free (`Steward.verb` fresh 41 -> 11). What the gates print today: **159 functions, 364 allocation sites, 6 indirect calls, 0 panics, 147 in-place reuse checks, 1,250 refcount ops** (`python3 scripts/cgate.py`), against the recorded `alloc_target` (`alloc_target 323` in `scripts/cgate-baseline.txt`), so every run prints **41 above target** (the debt recorded in `scripts/cgate-baseline.txt`; Tier 1 reports it and does not refuse it, decision 0022); handler mass is **74,974** (`handler_mass` in `scripts/closure-baseline.txt`), 3,821 above the `handler_mass_target` (71,153) that baseline still records. **Left:** the concentration has not moved: `cgate --top` gives `Chief.verb` 79 sites, `agentStep` 45, `Steward.verb` 34, `turnStep` 30, `Task.step` 25, all `List`-shaped state (`ctx` and `pending` are still `List Block`; only `later` is a ring). Give the fleet state an in-place representation, or at least stop `State.modify` and `find` from allocating, and bring the allocation total back down to that recorded target (slice 2 of `docs/decisions/0009-bounded-queues.md` is the one meant to do it; the follow-up ring's 6 sites are already in the 364). Watch `cgate --top`.
2. **Bounded, in-place data structures in the spec** so allocation can reach 0: a ring mailbox and fixed arrays for the agent's queue, `pending`, `later`, `hist`, and `ctx`. The owner has ruled on the cap (separate bounds per queue, a batch limit, memory = items times `admitCap`, typed journaled refusals); the design and the ordered slice list are `docs/decisions/0009-bounded-queues.md`. **Landed: slice 1 only**, the follow-up ring (`cf9b62a`): `LungSpec.Ring` (`buf`/`head`/`len`, capacity fixed at `buf.size`, `push'` writing one slot by `Array.set` with room proved so the compiled step has no panic path and no residual check, `push`/`pop`/`clear`, the list model `toList` and the theorems `push'_toList`/`pop_toList`/`push_none_iff`/`len_le_cap`/`weight_le` against it), `Agent.follow` a `Ring Block` behind the `Agent.later` model, `Limits.followCap` (default 16, `LUNG_FOLLOW_CAP`, printed by `lung-agent limits` and stored as `follow_cap` in the journal's record 1), the typed, journaled `queueFull` refusal to the sender, and its bound theorems (`LungSpec.Mailbox`, `LungSpec.InboxIntake`). What the gates print today: **159 functions, 364 allocation sites, 6 indirect calls, 0 panics, 147 in-place reuse checks, 1,250 refcount ops** (`python3 scripts/cgate.py`), 41 above the recorded `alloc_target` (323 in `scripts/cgate-baseline.txt`), and handler mass **74,974** (`handler_mass` in `scripts/closure-baseline.txt`), 3,821 above its target (71,153); the ring's own allocation sites (and the follow-up effects it replaced) are already inside those totals, and the 147 reuse checks already count the in-place writes, so the rest of the slices are what would move them. **Left: slices 2-8.** `pending` (steers) is still `List Block` and `ctx` (context) and the turn's `hist` (doom-loop history) are still `List`s; the host event queue (`Host.queue`) and the held tool batch (`Turn.batch`) are still `List`s; so `steerCap`, `batchCap`, `histCap` and `ctxCap` are not in `Limits` and their refusals (`batchTooLarge`, `contextFull`) are not typed code; and `FollowOk` is not yet threaded through `agentInv`/`Turn.Inv`, so the "bounded memory" ledger claim (`system.memory-and-allocation-bounded`) is still a ratchet rather than a `Reach` theorem of the whole machine. Expect `Profile`/`Limits` constructors, `Limits.toJson`, `Policy` derived limits and tests to change as each slice lands.
3. **Move deciding glue into the spec.** Most of the glue this item was written against has moved: `Chief.call`/`open`/`resolutions`/`notify`/`argView`/`stewardCmd` (`279f403`), `settle` (reading a finished member's output: `LungSpec.ChiefSettle`, pinned byte for byte by `ChiefSettleCheck`), `renderRefusal` (`LungSpec.Refusal.chiefWording`, 125,539 -> 121,646 when it went), `Journal.open` and `Interp.drive` (`6994698`), `poll`/`runGate`/`runCall`/`rebuild`/`fileLog` (`db1f9a1`), the ledger backend (`af5fa0f`), `Sandbox.strike` (`d714442`), `callModel`/`storeCalls`/`Models.resolve`/`thisKind` (`d0959f8`), `resolveLimits`/`discoverWindow`/`Limits.ofJson` (`7af039c`), the ports, inbox, sign and http (`1f77e72`) and the device-flow login (`c92fe0a`) are now interpreters over a `LungSpec` definition with theorems over it. What the gates print today: **6 deciding definitions (0.76% of executed Lean), 0 past due, 0 stale** (`lake env lean --run scripts/ClosureGate.lean`, the label-blind G2 detector: a deciding definition absent from `scripts/closure-deciding-debt.txt` fails the gate), the specified share **76.17%** against a 76.05% floor, and the handler mass **74,974** (`handler_mass` in `scripts/closure-baseline.txt`), 3,821 above the `handler_mass_target` (71,153) that baseline still records: against the 125,539 this item was written with, 50,565 of that mass is gone. The allocation totals are untouched by this item and printed for the record: **160 functions, 364 allocation sites, 6 indirect calls, 0 panics, 147 in-place reuse checks, 1,251 refcount ops** (`python3 scripts/cgate.py`), 41 above the recorded `alloc_target` (323).
   **Left:** the six definitions that still decide, each named in `scripts/closure-deciding-debt.txt` with the captain as owner and a target date that fails the gate once passed (the verifier 2026-12-02, the rest 2026-12-16): `Lung.CopilotNet.login` 1,404 and `Lung.CopilotNet.mint` 348, `Lung.Native.msgPair` 154, `Lung.Verifier.observe` 289, `Lung.Store.excerpt` 147, `Lung.Breaker.nowMs` 119; the ceilings only ever lower (`--write-debt` never adds and never raises; an added line waits for the owner), so each leaves by moving its decision into `spec/`, not by relabeling. The provider-facing `Native` codec is not a round trip (it parses untrusted replies): it stays a handler until the spec parser lands. And the residue inside the spec is the larger debt: 367 of the 1,868 `LungSpec` definitions reachable from `main` are named in no theorem statement (`ClosureGate` prints them), and moving code without a theorem over it is relabeling, not verification.
4. **Verify the FFI boundary.** `substrate/journal.c` (about 5 KB: append + fsync) is the practical first target for RefinedC/VST; `http.c`/OpenSSL cannot be verified fully, so state its contract explicitly (what the machine assumes of it) and keep sanitizers until then.
   The Python guest and process spawning are outside the machine and must stay ports with contracts.
   *First slice done:* the contract of `journal.c` is stated (`LungSpec.Substrate`, proved over the file's bytes; `docs/trust-boundary.md` A1-A11), exercised with fault injection on the real C (`scripts/test_substrate.sh`, nine mutants must be caught, Tier 1) and through the real externs (`lung-check`). Not done: `http.c` has a stated contract but no Lean port; RefinedC/VST not installed (see the PR report).
5. **Validate the compiler, or stop trusting it silently.** Today the Lean-to-C translation is trusted, and nanoda's config permits `Lean.trustCompiler`. Options: translation validation of the emitted C against the spec for the step functions; at minimum
   check Lean's IR for `reset`/`reuse` on the state updates. **Partly done:** `scripts/fbip.py` (Tier 1) ratchets reset/reuse vs fresh allocation per state update; what is trusted and the options are in `docs/trusted-compiler.md`. Translation validation is not done.
6. **Bare metal.** Thread-per-core pinning, arenas, io_uring, a link without libc malloc. None of it exists; the process is a single-threaded Lean binary on libc.
7. **Not built yet** (the blueprint): long-term memory (Prospecta) as a port; the continuous host (event intake, ticks, supervision, profiles for Cookie, Augur and Forge); remote placement across the fleet; swarms; self-improvement and evals; a standing
   task queue (a charter issue) plus a council/validator between agent and merge, so that lung builds lung. (Lung authored only 4 of about 180 commits so far; "using lung to build lung" is minimal.)
8. **Ledger remainder**, as coverage: host-layer claims, stop authority (a stop request has no sender check; a signed request would not separate callers under one uid, so this wants a design), model downgrade needs authority (needs a model ranking that does not exist),
   a stall bound as a clock event, drift as a hard failure, the principal's channel as an actor, delivery between hosts, the ladder as an indexed family (`Task : Rung -> Type`, so a skipped transition does not compile; the property itself is proved).

## 8. Decisions waiting on the captain

- The **mailbox caps' default values** (`followCap` 16 is a proposal; `steerCap`, `batchCap`, `histCap`, `ctxCap` are still to be chosen, decision 0009). The ruling on what a full mailbox does is made: refuse, typed, journaled; never drop.
- **Stop authority**: who may stop whom, and how that is authenticated.
- **Model tiers**: whether models get a ranking so "a downgrade needs authority" can be stated.
- The **spec-change approval gate** (the mechanical CODEOWNERS check): deferred until churn lowers. A large amount of `spec/` landed under "move forward"; `System.lean` and the later specs should still get the captain's review.
- The captain's **second rung-coverage item** is "not ready yet"; revise decision 0007 when it arrives.
- GitHub branch protection, the OpenRouter key rotation (`~/.rung/auth.yaml`), the Copilot usage check, and the GitHub-ToS question for Copilot use are the captain's to do or decide.

## 9. Known gaps, debts and traps

- **Unclaimed code:** `impl/Lung/Runtime.lean`, `JournalIO.lean`, `Durable.lean`, `Skeleton.lean` are older (the first runtime and journal). `JournalIO` still holds the legacy `Action`/`Lung.Entry` codec used by `Sim`; the live journal is `Lung.Jnl`/`LungSpec.Entry`. Audit what still reaches `main` with `ClosureGate --show handler`.
- **`replay_refines`** and the array-runtime refinement proofs in `Runtime.lean` concern the old runtime.
- **Interpreter order is tested, not proved:** `hostStep` returns the actions in order (proved); that `drive` performs them in order is a test.
- **Real HTTP abort path** was dropped in the rebuild; **stream idle timeout** is not implemented.
- **Sender/channel role per inbox item:** everything from the inbox is treated as owner.
- **The journal head is HMAC-signed but not anchored off-machine.**
- **GitHub ledger** has only been exercised against a `gh` shim, never a real issue.
- **Redaction is a heuristic** (`Redact`); the "no credential in a committed file" claim is partial.
- **Possible flake:** mock-server random ports collided once; plan: bind port 0 and read it back. The chief test's second mock now uses `port + 500`.
- Fleet env knobs: `LUNG_ROLE=chief|steward`, `LUNG_DEPTH`, `LUNG_PROJECT`, `LUNG_REQUEST`, `LUNG_FLEET_DIR`, `LUNG_CHIEF_DIR`, `LUNG_LEDGER=file:DIR|gh:OWNER/REPO#CHARTER` (GitHub writes need `LUNG_LEDGER_WRITE=1`), `LUNG_MAX_TASKS`,
  `LUNG_MAX_ITEMS`, `LUNG_STEWARD_CMD`, `LUNG_CREW_CMD`, `LUNG_VALIDATE_CMD`, `LUNG_INBOX`, `LUNG_JOURNAL`, `LUNG_HOME`; jail: `LUNG_JAIL_RO/PROTECT/PATH/NET/WORK_RO`; other: `LUNG_WINDOW`, `LUNG_MAX_TOKENS`, `LUNG_BUDGET`, `LUNG_CALLS_PER_HOUR`,
  `LUNG_REQUIRE_SIG`. Depth: chief 0, steward 1, crew 2; the guards refuse a chief below the top and a steward at crew depth.
- Lean gotchas met repeatedly: `rec` is a reserved name (use another constructor name); `seal`, `show` are keywords; `String.Slice` needs `.toString`; `←` nested inside `fun`/`match` must be hoisted; a `partial def` body lives in `<name>._unsafe_rec`;
  a struct literal with a multi-line `← IO.mkRef (...)` needs the value hoisted into a `let`; `deriving DecidableEq` fails on a type that holds `SEvent`. Proofs over the JSON codec are mostly `rfl` once the case is concrete (`Json.mkObj` lookups reduce by evaluation).
- Do not commit generated or cache files (`__pycache__` was committed once by accident and removed).
- The `~/cloud/*` rclone mounts and `/mnt/nasty` are network mounts: never walk them (`~/AGENTS.md`).

## 10. A suggested first hour for whoever picks this up

1. `cd ~/src/witt3rd/lung && git pull` is not needed (local main is current; `git status -sb` should say `main...origin/main`). Read `docs/decisions/0008-goal-and-yardstick.md` and section 10 of `0007`.
2. `scripts/wt switch -c <your-branch> --yes`; in the worktree run `mise exec -- scripts/tier1.sh` once to see the baseline pass.
3. `mise exec -- lake build LungSpec lung-agent && python3 scripts/cgate.py --top` to see where the allocation is.
4. Pick from section 7 (or ask the captain about section 8), write the spec and proofs first, then the driver, then land with `scripts/wt merge --yes`, then watch the Tier 2 log.
5. Report only against the yardstick (section 1), with numbers from the gates, and say plainly what is tested and what is proved.
