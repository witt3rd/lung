# Memory integration: ordered slices

Companion to `README.md` (the findings and the gap table; gap ids G1 to G25 are there). Documents only: nothing here is built, and **no slice turns memory on**: every slice either is a proved module imported by nothing, or changes something that exists only when `LUNG_MEMORY=1` or the host profile's `memory` object is present (and with it absent the bytes are today's, which each slice must prove or test as its first check), or is a document. Memory stays off on every host until the owner takes the rungs at the end, one at a time.

Rules every slice follows (AGENTS.md): spec first as an unwired module, then a wiring change behind the existing switch; about 150 lines of production code; a theorem needs a non-vacuity witness; no number of ours (no age, no cap, no threshold); no text is read to decide anything; a new file in `scripts/` needs one deleted (none is proposed); a re-bank of `lung-agent`'s floors is the owner's standing allowance for a feature's own honest cost and is spent only on W1.

Ids: **S** = spec or document (unwired), **W** = wiring or rollout. Order of landing is the order of the list; dependencies are named.

## Do first, independent of the rest

### S0. Pin what a retain posts (G16, safety)
- Why: reading `MemoryRetain.intend` and `send`, the automatic retain stores the note's text (redacted by `Store.put`) but posts the original `n.text`; the tool path redacts first (`MemoryTools.retainCall`). If so, a secret-looking word in a brief or report is sent to the provider while the journal holds the redacted form.
- Step 1 (verify, no change): in a worktree, read `Lung.MemoryCheck` and `scripts/test_core_recover.sh` for a clause on it; if none, write the failing case first: a brief containing a credential-shaped word under `memory_write_bank`, assert the posted body equals the journal's stored text.
- Step 2 (spec): in `MemoryRetain`, state `postText n = Policy.redactText n.text` as the one text a note is posted with, and make `notesOf` build notes with the redacted text (so the intent, the stored text and the post are one text: theorem `intent_post_same_text`; witness with a secret-shaped word). `pendingNotes` already resends the stored text.
- Step 3 (wiring): none beyond the spec function (the handler already posts `n.text`).
- Check: the test above; `off_is_today` unchanged; the mutant list of `MemoryCheck` gains "posts the unredacted text".
- Note: redaction is a substring filter on words (`secretWord`), a heuristic by the repository's own rule; it is best effort, not a control to lean on. The needed control for secrets is "what the model is allowed to put in a brief"; out of scope.

## A. Telemetry (README section 1)

### S1. `MemoryObs`: the typed record of one provider call (G1, G2, G4, G25; spec, unwired)
- New `spec/LungSpec/MemoryObs.lean`: `structure Obs` with `op : Op` (`recall | search | retain`), `bank`, `outcome : Out` (`found | empty | unavailable | retained`), `reason : Option Reason.Kind`, `retention : Retention` (`attested | unattested | none`), `records`, `bytes`, `ms`, `costPico : Option String`; `kind := "memory.call"`; `toJson` / `ofJson` with a fail-closed decoder (unknown word, reason present with a non-`unavailable` outcome, a cost that is not a decimal: each a typed refusal, nothing defaulted); `obsOf` from the settled outcome and the raw reply: a pure function (`MemoryRun` outcome + `MemoryWire.RecallReply` + the measured `ms` and `bytes` as INPUTS).
- Theorems: `ofJson_toJson` round trip; `reason_iff_unavailable`; `obsOf_outcome` (the observation's outcome IS the settled outcome that lung acted on, never a different one); `records_found` (`records > 0` iff `found`); `cost_absent_not_zero`; `detail_not_copied` (the observation has no field a provider's prose can enter).
- Non-vacuity: one witness per `op` and per `outcome`, and each refusal.
- Depends on: nothing. Imports nothing but `MemoryWire`/`MemoryRun`.

### S2. `TelemetryEvent.Kind.memoryCall` (G1, G4, G23; spec)
- Add the eighteenth constructor and its closed words to `TelemetryEvent` (name, `fields`, `decodeKind`, `costOk`, `decodeKind_fields`, `samples`, the "17 kinds" count example becomes 18, the two reason/outcome words with `name`/`ofName` round trips) and extend every exhaustive match `lake build` reports. Keys: reuse the existing wire keys for the shared columns (`millis`, `scope` for the bank, `count` for records, `resultBytes` for bytes, `costPico`) and add `memOp`, `memOutcome`, `memReason`, `memRetention`.
- Theorems: `decode_encode` for the new kind (already generic: add its cases), `encode_injective` witness for two memory calls that differ only in `outcome`; `memoryCall_costOk` (cost absent or decimal).
- Witness: a call with a reason, one without, one with a cost, one without.
- Cost of the slice (README 1.3): spec change only; nothing emits it yet. Depends on: S1 for the words (or define them here and have S1 import them: pick one at the time; the rule of two says one place).

### S3. `JournalEvents`: read a `memory.call` record as the new event (G1, G4; spec, wired only by data)
- `classify` gains a `.memory obs` case for a record of kind `memory.call` that decodes; one that does not stays `.other "rec:memory.call"` (a counted loss). `step` maps it to `.memoryCall ...` carrying the record's own `ms`; `at` for it is the last known clock as for any other entry (until W1 adds a time to the record: see W1).
- Theorems: the existing ones keep holding unchanged (`seq_project`, `length_project`, `project_ok`, `project_prefix`, `costs_project`, `missingSeqs_project`); new: `memory_event_is_record` (the event's fields are the record's), `memory_not_cost` (`costsOf` ignores a memory call: its cost is NOT a `modelCall` cost and never enters `journalCosts`), `undecodable_is_loss`.
- Because `WorkMain` already calls `project` when the host's `telemetry` object is on, this slice changes the output of nothing until a journal holds a `memory.call` record (W1): state that as the check (a golden journal with no memory records projects to the same events as before, byte for byte).
- Depends on: S1, S2.

### W1. The handler writes `memory.call` (G1, G2, G4; wiring, behind `LUNG_MEMORY=1`; the one slice that may re-bank `lung-agent`)
- `Lung.Memory` reads a monotonic clock around each POST (a boundary reading, passed to the spec's `obsOf` as an input), builds the observation with `MemoryObs.obsOf`, and appends it to the journal (the run's own `journalNote`, as `memory.unavailable` is) AFTER the post and before the settlement record of a retain; a recall's observations (one per bank) are appended before the block is stored, so the journal order is: observations, the block, the event. Replay and `--recover` write none for a lookup they do not make (`replay_never_calls` still holds: add `recover_writes_no_obs`); a resent retain writes its own observation (it is a call).
- Also add the wall time (`at`, epoch ms, from the same clock as `usage.at`) to the record, so `JournalEvents.step` can stamp the event with it: a field in S1's record (add it there if S1 has not landed; else a small S1b).
- Tests: `Lung.MemoryCheck` gains clauses (observation count and fields against the fake provider's four mutants; a downed provider gives `unavailable transport` with `retention none` and `records 0`); `scripts/test_core_recover.sh` cases for the real binary: switch off gives today's journal (no `memory.call`), switch on gives one per bank, none on `--recover` replay.
- Re-bank: the owner's standing allowance for a feature's own cost; the numbers are reported to the captain first (decision 0073).

### W2. Apply migration 0002 to the telemetry store (G23; operations, before any worker emits)
- A file `docs/telemetry/0002-memory-call.sql` next to the first (idempotent, same parameters), extending the `kind` enum with `'memoryCall'`, adding the four `Enum8` columns and the `memOp` ephemeral keys, plus a view `telemetry_memory_hourly` (hourly counts by `(tenant, hour, mem_op, mem_outcome, mem_reason)`, `sum(millis)`, a latency histogram by fixed log2 buckets computed in SQL from `millis`, `sum(cost_pico)` with `countIf(NOT cost_known)`). The statements are checked in the throwaway database by `docs/telemetry/conformance.sh` (add a case: insert one event of the new kind, read it back, replay it, see it deduplicated). The hash of the file goes to the `schema_version` row; the plan is `TelemetryMigrate.plan` (pure, landed); the command that applies a plan is a later item, so until then it is applied by hand by the operator who applied 0001.
- Check before W3: a sink without 0002 refuses the kind as a permanent rejection (counted loss `sink:rejected`): do not skip the order.

### W3. Roll the shipper's decoder, then the agent (G23; rollout)
- Order, strictly: S2 landed and the shipper (`lung-telemetry`) binary rolled on every host that ships (a shipper that does not know the kind counts the line as `spool:corrupt`); W2 applied; then W1's binary rolled. With memory off nothing is emitted, so the order costs nothing; with it on, a wrong order costs counted losses, never a failed run.

## B. Accounting (README section 2)

### S6. Cost and score on the memory wire (G7, G19; spec in `MemoryWire`, then the service)
- `MemoryWire`: an OPTIONAL `cost_pico` decimal string in a recall, search and retain reply (absent: unreported; present and not a decimal: `malformed`, fail closed), carried into `RecallReply`/`RetainReply` as `Option Nat`; an OPTIONAL typed `score` (a natural number, higher is better) in each record, with `Hit.score` filled from it when every record of a reply has one and from the list position only when none has (a mixed reply is `malformed`: no guessing). Theorems: round trips (`decode_toJson` extended), `cost_absent_is_none_not_zero`, `score_present_wins`, `merge_by_provider_score` (the existing `ranked_sorted` over provider scores) and `positional_only_when_absent`; witnesses for each. `MemoryRun.lookupOf`'s docstring and `MemoryPlan`'s "NOT proved: that the wire carries a score" lines are updated to say what is now proved.
- Outside lung: the service must send both fields (decision 0073's service-side PRs). Lung accepts a reply with neither (today's service), so this slice ships before the service does.
- Depends on: nothing; S1's `costPico` takes it in W1.

### S7. Memory cost in the observation and the health report (G7, G8)
- `MemoryObs.obsOf` takes the reported cost from the reply (S6) into `costPico` (a theorem: `obsOf_cost` = the reply's, `none` when unreported). The memory section of S5 sums it with the unreported count beside (README section 3 item 6). No `Spend` change, no outcome-row change: the memory key is a separate allowance of the money unit (0071).
- Open for the owner: whether the daily health view shows the memory total beside `spentPico`.

## C. Health (README section 3)

### S5. `MemoryHealth` over events (G10, G11; spec, unwired)
- New `spec/LungSpec/MemoryHealth.lean` in the style of `HealthReport`: `report window events` with `window` as there (half open, time an input); counts partition (`calls = found + empty + unavailable + retained`), one row per reason and per bank (`groups_cover`, `groupOf_split` analogues), hit share and records-per-found-recall in integer millionths with `none` for no denominator, latency quantiles of `millis` through `Flow.quantile` (reuse `quantile_mem`, `quantile_share`), unattested share, retained per run distribution, cost sum with the unreported count, scope-refusal count; events with one `(run, seq)` counted once (`TelemetryEvent.resolve`). Theorems each with a witness (empty window; one run with zero memory calls; an unreported cost leaves the sum unchanged and adds one to the count).
- Later (not this slice): `MemoryHealthRun` reading events through a port, and printing the canonical JSON; and alert inputs (V7) on `scope` and `retention` refusals.
- Depends on: S2 (the event type). Can land before W1 (it is a function of a list of events).

## D. Provenance and configuration (README sections 4 and 6)

### S8. The run id is the item id (G6, G17; spec in `WorkPlan`, wiring in the pool, only with the `memory` object)
- `WorkPlan.memoryMembersOf` appends a third member `LUNG_RUN_ID=<item id>` ONLY when the profile has a `memory` object (so absent is today: `plan_env_off` re-proved over the three-member form); the id is the task id the plan already holds. The agent code is unchanged (`runIdOf` already reads it). In `Roles.buildEnv` and `CoreMain.retainWith`, draw the id once per process (a shared value), so a fresh id is never different within a process (`runIdOf_stable`).
- Theorems: `members_keys` extended (`LUNG_MEMORY`, `LUNG_MEMORY_PROFILE`, `LUNG_RUN_ID`; none a harness key); `run_id_is_item` (the member's value is the item id); non-vacuity on the documented profile.
- Effect: a retained key reads `lung:<item id>:<part>`, joinable with every telemetry event of the item.
- Not decided here: moving the outcome note to after the landing verdict (G17). It needs the pool to post, or the key to carry the item id so a later, final note supersedes the early one (needs L1). Record the owner's choice.

### S9. The run says it had memory (G1, coverage item of section 3)
- A typed `prepared`-time fact: either a `gateStep`-like marker or a new small kind; an extra field in the existing `prepared` event is not possible without changing its decoder, so follow S2's pattern: a `memoryAttached (banks : Nat) (write : Bool) (zdr : Bool)` kind emitted by `lung-work` from the plan's typed data (not read from the agent). Spec first (`TelemetryLifecycle` mark and items), then the DDL addition in the same migration 0002 (adjust W2), then the emit. Counts of banks only, never names.
- Depends on: S2. Optional for the first rung.

### S10. Split the host's `memory` object: per capability, per project (G14, G15, G20)
- `MemoryBanks.Rule` gains typed, optional keys with NO default turning anything on: `recall` (bool, required once the object exists: the owner states it), `retain_auto` (bool), `retain_tool` (bool), and a `projects` list (an allow list of project names; absent means the object applies to every project of the host: today's meaning, so the existing documented profile is unchanged) with an optional per-project `identity_bank` and `zdr` override. `attach` is extended to take the project's row. `profileJson` writes `memory_write_bank` only when `retain_auto` or `retain_tool` is true, and a new agent key `memory_tools` (list: `search`, `retain`) closes the tool set: with `retain_tool` false and `retain_auto` true the agent has the automatic retain and no `memory_retain` tool (`MemoryTools.toolsOf` gains the condition; `toolsOf_off` and `toolsOf_search_only` still hold).
- Theorems: absent keys give today's object and today's members byte for byte (`profile_legacy_unchanged` over the witness rule); `recall_only_has_no_write_bank`; `override_only_for_listed_project`; the existing disjointness and injectivity theorems still hold (witnesses re-run); a refusal that names the key for a wrong value.
- Wiring: the agent reads `memory_tools` and `memory_write_bank` as before (small change in `MemoryWiring.wiringOf`, proved `banks_profile_accepted` extended).
- This is what makes the ladder below possible.

### S11. Visibility and the ZDR rule per project (G5, G15)
- A typed `visibility` of a project (`public | private | confidential`; a host profile map project to word, absent is `private`: the safe side for retention) and a pure rule `attachOk rule project` in `MemoryBanks`: a `confidential` project attaches memory only under `zdr = true`, and attaches no bank that is not its own domain bank (no class bank, no identity bank) unless the rule names it for that project. Theorem `attach_confidential_zdr` and its non-vacuity witness (the rule holds for one confidential project and fails for another). The pool plan refuses an item with the typed reason, never silently runs it without memory.
- Also here: refuse (typed, naming `memory`) a host that has a `memory` object and no `telemetry` object (G5), as a refusal in `WorkPlan`, a theorem `memory_requires_telemetry`.
- Depends on: S10.

## E. Documents

### S12. Correct the statements that disagree with the code (G9, G19, G21, G22)
- Decision 0073 item 2 ("in parallel", "merged by the provider's score") and the docstrings in `MemoryTools` and `Lung.Memory` ("the call breaker applies"): say what the code does (sequential lookups, position-scored merge until S6, no breaker in the memory path; a model reply may batch several tool calls). Either fix the code (parallel lookups are a `Lung.Memory` change that must keep `askOutcome` pure: only the order of effects moves) or fix the words. Append a dated "Correction" paragraph to 0073 (never rewrite the page).
- Add `docs/limits.md`'s memory row: the per-POST deadline, that lookups are sequential, and the worst start delay.

### S13. Operations documents (G12, G13)
- `docs/fleet-operations.md` (when it lands): the memory section of README section 5, items 1 to 7. `docs/memory-operations.md`: the missing sections of README section 5 (note correction and removal, bank inventory and retirement, class bank curation, which hosts and projects, monitoring and who is told, version checks of the wire, capacity and spend reconciliation, data at rest and the backup's property, the egress statement per project class, the trial protocol).
- Changes nothing in `spec/`, `impl/`, `pool/`, `scripts/` or a profile.

## F. Later, needs the service's owners (G13, G18)

- **L1. A typed delete and supersede operation on the wire**: `delete_note` (bank, source key; only for a bank the caller has attached and may write) and `supersedes` on a retain. Spec in `MemoryWire` first (the alphabet and the scope rule: never a bank that is not attached; `permitted` extended; idempotent), the service next, the handler last. No lung code decides which notes to delete: that is L2.
- **L2. Review run**: a work item class whose profile asks the Judge port a typed question per note ("still true of the repository at this commit?") through the existing decision-model route, acting only on the typed answer, failing closed (an unreachable judge keeps the note). This is the staleness control; it uses no age number. Spec of the truth table first, in the style of `SpendQuestions`/`Spend.resolve`.
- **L3. An optional typed `expires` on a note** set by its author (the tool's argument); the service stops returning an expired note. Data, not a threshold.

## The ladder (the owner's order "one thing at a time"; these are decisions, not slices)

Each rung is held for a period the owner names and one health report (S5, after W1 to W3) before the next. Nothing is enabled until its rung; a rung is one profile edit on one host.

0. Preconditions landed: S0, S1, S2, S3, W2, W3, W1, S5, S8, S10, S12, S13. Telemetry on for the host. Memory off.
1. **The scratch trial** (decision 0073's "capped live trial", the owner sees it): one host, one scratch bank (`lung-scratch-<tag>`), `recall` true, retain false, one item at a time with `LUNG_MAX_TASKS=1`, a low `LUNG_CALLS_PER_HOUR` and a `timeout`, a watcher reading the `memory.call` records in the first minute. Delete the bank afterwards (`delete_bank`).
2. **Recall only**, one public project's real domain bank (which is empty until a retain: `unavailable scope`, read the counter), then retain off still.
3. **Automatic retain** (`retain_auto`) for that project; read the notes the provider holds for a week of runs.
4. **The tool `memory_search`** is part of the recall rung already (read-only); **`memory_retain`** last, after the per-run note counts are seen.
5. More projects, then the class bank (only after S11 and an owner for the bank), then a confidential project only under `zdr = true`, only after the egress statement of S13 is approved.
6. The identity banks (Cookie, Augur, Forge): last, and per decision 0073 only after the owner has seen a first live run.

The exit criterion of `LUNG_MEMORY` and of the host object (README section 4) is the end of this ladder.
