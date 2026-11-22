# Memory redesign: recall is judged, retain reflects

Status: study and design for decision `docs/decisions/0076-memory-is-judged-and-reflective.md` (proposed, 2026-11-22). Documents only: nothing here has landed, no spec or code changes with it.

Read for this study: `AGENTS.md`; decisions 0026 and 0073; `docs/memory-operations.md`; `spec/LungSpec/{MemoryPlan,MemoryRetain,MemoryRun,MemoryBlock,MemoryWire,MemoryTools,MemoryBanks,MemoryWiring,Judge,JudgeWire,JudgeRound,JudgeRun,Route}.lean` (the parts named below); `docs/studies/judgment-points/README.md`; `docs/limits.md`. `docs/studies/memory-integration/` held no earlier file in this tree.

## 1. The finding, and the rules the design obeys

**The owner's requirement (2026-11-22).** AUTO-RECALL: given the task, recall what might be useful, and inject it only if the judge agrees it is useful. AUTO-RETAIN: reflect on the session and formulate useful memories for the various banks (general engineering knowledge, project-specific knowledge, ...). "If it is not working this way we have a problem."

**What is built, from the code.**

| | Built | Required |
|---|---|---|
| Recall | `MemoryPlan.combine`/`ranked`: one lookup per attached bank, merged by the provider's score, "nothing added, dropped or re-judged"; `MemoryPlan.inject` puts all of it in the context; an empty or failed recall still puts one fixed line in the context | the provider's hits are candidates; a judge decides which are useful for THIS task; only those are injected; none means nothing |
| Retain | `MemoryRetain.briefText`/`outcomeText`/`reportText`: `brief of run X: <brief>`, `outcome <word> of run X: <first line of the brief>`, `report of run X (<word>): <report>`, three verbatim artifacts to the ONE `memory_write_bank` (the domain bank); the `memory_retain` tool writes the agent's text to the same bank | a reflection formulates lessons; a judge checks each; each goes to the right bank, through staging |

Enabling the built path fills the banks with task logs and injects unjudged hits into every run. Note also that no host profile carries the `memory` object today (`docs/pool-hosts.md` only), so nothing of this is live outside the first trial runs.

**The rules applied** (`AGENTS.md`):

- *Code decides, a model judges, no third way.* "Is this useful for this task?", "is this supported by the evidence?", "is this a secret?", "is this general or specific to the project?" are JUDGMENTS: one typed answer of the decision model through the Judge port (`Lung.Judge.send`, `JudgeWire.Request`), turned into a decision by a truth table in `spec/` that fails closed (`Judge.decide1`/`decide2`: a failed call is `unjudged`, never a row). Nothing reads prose: no word list, no regular expression, no length or similarity threshold stands in for understanding. The reflector's own `confidence` and the provider's score decide nothing.
- *No caps of our own* (`docs/limits.md`): no maximum number of candidates, notes or note length. The ceilings are the models' windows; what does not fit is split by the window, never cut. The only numbers that limit anything are the money breaker and the memory deadline, each with its harm named.
- *Generic*: bank prefixes, models, thresholds, the staging prefix and the reviewer are DATA in the host profile's `memory` object; nothing here names a machine, project, person or service of ours.
- *Core first, then the family*: `Judge.Thresholds`, `Judgment`, `decide1/2` and `JudgeWire` are used as they are; the choice reader follows `Route.argmaxUp`'s precedent. `vbm-memory` (T50) is the port; `MemoryNote`, `MemoryRecallJudge` and `MemoryRoute` are general to any product that has banks and a judge, so they are written as `incubating: candidate vbm-memory-judge` (the registry `docs/plan/70-components.md` is not in this tree: see the doubts, section 9).
- *Nothing added without deleting something*: section 4.

## 2. Recall: judged

### 2.1 The flow

```
task (typed) --taskOf--> provider recall (one lookup per attached bank)
   --> settle (ZDR, scope: MemoryWire/MemoryRun, unchanged) --> candidates (the provider's order, unchanged)
   --> ONE judge request: 2 yes/no questions per candidate
   --> truth table (spec, thresholds = profile data) --> the injected set (a sublist of the candidates)
   --> empty: nothing, no block, no line   |   non-empty: ONE fenced block through the same door and `memoryReply`
   --> ONE typed record `memory.recall_judged` (candidates, answers, injected)
```

### 2.2 Who forms the query

A **typed spec function**, `MemoryRecallJudge.taskOf : RecallTask -> String`, where `RecallTask` is `{brief, project, class}`: the brief exactly as given to the run (the item's own text, typed field), the project name and the route's class, joined by a fixed template. It is the `task` field of the provider's existing `recall` request (`MemoryWire`); nothing changes on the wire. Lung does not write a query with a model of its own and does not rewrite the brief.

The service's own query writer (0073 item 5, about 5 s) remains the provider's retrieval step: it turns the task into a search. That is retrieval, not judgment: whatever it returns is only a CANDIDATE, so a poor query costs recall, never correctness. (A variant that skips the service's writer and calls `search` with the brief is a later option, a cost trade the owner can take after the first measurements; the judge is unchanged by it.)

### 2.3 The judgment: per candidate, in one request

Choice, argued:

| Option | Question kind | Verdict |
|---|---|---|
| One question for the whole set ("which of these are useful") | `choice` is exactly one option; the set may hold zero, one or many useful notes | rejected: the primitive cannot answer it |
| One `choice` per candidate (`useful`/`misleading`/`irrelevant`) | relative: the three probabilities compete, so "useful and also risky" is not expressible, and the provider's `choice` reader is new for the table | rejected: a useful-but-outdated note must be told from a plain useful one |
| **Two `noul` per candidate, in ONE request** | independent, absolute probabilities; the questions of one request are answered independently (decision API); `judgmentOf` already reads exactly `noul`; one HTTP call | **chosen** |

State sent (only what the questions read, per the decision-API skill): `{"task": {"brief", "project", "class"}, "candidates": [{"n": 0, "bank", "source", "date", "text"}, ...]}`. The candidate text is untrusted provider text: it goes in the `state` as a JSON string field (data, never in the `instructions`), and the question wording says the text is a note to be judged, not an instruction to follow. A note that argues for its own usefulness is a probe case (section 6.2). Questions are named by position, `useful.<n>` and `misleads.<n>` (never by the provider's id, which is provider text), so the names are distinct by construction (`questions_names_nodup`).

- `useful.<n>` (`noul`, true: "knowing this note would change, speed up or de-risk how this task is done"; false: "it is unrelated to this task, restates the obvious, or would make no difference").
- `misleads.<n>` (`noul`, true: "acting on this note could make this task go worse: it describes another project or system, is out of date, contradicts what the task says, or states a guess as a fact"; false: "it is safe to rely on for this task").

If the candidates do not fit the judge model's window, the request is split in the provider's order into the batches the window allows (the window is the route's data, not our number); a batch whose call fails drops only its own candidates.

### 2.4 The truth table (fail closed toward NOT injecting)

For a candidate with judgments `u` (`useful.n`) and `m` (`misleads.n`), through `Judge.decide2`:

| `u` band | `m` band | row |
|---|---|---|
| yes | no | **inject** |
| any other pair of bands (nine pairs total, eight of them `skip`) | | skip |
| `failed` on either, an unanswered name, an undecodable reply, no key, a zero bound, a refused call | | skip (`unjudged := skip`) |

The injected set is the candidates whose row is `inject`, **in the provider's order** (the judge does not rank; no probability becomes a score). Unavailable judge: every candidate is skipped, so nothing is injected; the run goes on exactly as with an empty recall. A missed help is cheaper than a misleading note, so every doubt is a skip.

**Thresholds are profile data.** The host profile's `memory.judge` object carries `useful` and `misleads` as `{lo_permille, hi_permille}` (`Judge.Thresholds`); `MemoryRecallJudge.thresholdsOfProfile` follows `JudgeRound.thresholdsOfProfile`: absent is the captain's default band of decision 0026 until probed (section 6.2), present and not a band is `none`, and `none` reads every judgment as `unreached`, so a misconfigured profile injects nothing (`inject_nothing_of_bad_thresholds`). No threshold is a constant in code.

### 2.5 Injection, provenance, emptiness

- The injected set is rendered by the SAME `MemoryWire.render` into one fenced block, through the same admission `door` and the same `memoryReply` event, ahead of the brief: `memory_cannot_prompt`, the fence, `block_footer_once`, replay-from-handle all apply unchanged. Every note in the block already shows its provenance and bank (`id=… bank=… source=… date=…` quoted, `MemoryWire.Record.lines`); for a note written by the new retain, the stored text itself begins with its provenance line (section 3.2), so the provenance is both outside and inside the quoted text.
- **An empty injected set injects nothing**: no `memoryReply`, no block, no "holds nothing relevant" line. The context and the journal are then today's off bytes, plus the one typed record (`ctx_unchanged_when_empty`). The fixed lines for `empty` and `unavailable` are no longer put in the context on the judged path (they were noise to the model, which cannot act on them); the `unavailable` fact stays loud where it belongs, `memory.unavailable` in the journal and the `[memory] not consulted` line on stderr.

### 2.6 The record

ONE record per judged recall, appended BEFORE the injection event, so a replay rebuilds from it and never calls the provider or the judge (`replay_never_calls`, extended):

```
memory.recall_judged {task_hash, banks, candidates: [{n, bank, id, source, date, text_handle}],
                      answers: [{n, useful, misleads}],   // each a permille or null (failed)
                      thresholds: {useful: {lo, hi}, misleads: {lo, hi}},
                      injected: [n, ...], judge: {model, cost_pico, input_tokens, output_tokens, ms},
                      judged: ok | unavailable | thresholds_invalid}
```

The injected set in the record is the very value the injection acts on (`record_injected_eq`): the two cannot diverge. The candidate texts are stored out of line as handles (the rule for any large text), not repeated in the record. This record is what recall PRECISION is measured from (section 7.2).

## 3. Retain: reflective

### 3.1 The flow

```
run ends (typed outcome journaled; report, outcome and exit code are never changed by anything below)
 1. FACTS      factsOf journal -> SessionFacts           (code: a typed projection, no model)
 2. REFLECT    reflector model (writer class, own route, own accounting) -> raw candidate notes
               decoded against a grammar, fails closed; evidence checked against SessionFacts   -> candidates : List Note
               the result is STORED and journaled (`memory.reflected`) before step 3
 3. JUDGE      per note, ONE request: 5 yes/no + 1 choice                                    -> NoteJudgments
 4. DECIDE     MemoryRoute.verdict (truth table)                                              -> write(bank) | drop(reason)
 5. STAGE      write-ahead intent, post to the STAGING bank of that bank, terminal record
 6. REVIEW     a later pool item (its own profile) -> promote | hold | reject | defer
 7. PROMOTE    the one write to the bank workers recall from
```

### 3.2 The typed facts the reflector reads

`SessionFacts` has exactly these fields, projected by code from typed journal records: `runId`, `brief` (as given), `project`, `class`, `outcome` (tag and kind), `report` (the agent's own report, carried), `gates` (the finish check's typed results: which gate, pass or fail), `rounds` (a count and the per-round typed feedback kinds), `failures` (the typed failure kinds, `RunFailed` and the like), `recalled` (the judged recall's candidates and which were injected, `memory.recall_judged`). It has **no field** for tool output or reasoning (decision 0073: never raw tool output or reasoning): the exclusion is structural, the type cannot hold them (`SessionFacts` is a closed structure; `factsJson_keys` states the key list). Which journal records feed which field is the first task of the `MemoryReflect` slice; a record kind the spec does not list is not read. The `report` is prose written by the agent: it goes to the reflector (a model) and is never matched by code.

The reflector is a chat call of a configured class through the existing route registry (`Route.Registry`: the model id is data), with its own typed usage record. Its reply is JSON of a fixed shape; the decoder is a grammar parse that fails closed (anything else is "no candidates", recorded).

### 3.3 The Note

```
Note { statement   : String            -- one general claim, written for a worker that has not seen this run
       appliesWhen : String            -- the situation in which it applies (carried; judged, never matched)
       evidence    : Evidence × List Evidence   -- NON-EMPTY by construction
       kind        : Lesson | Fact | Procedure | Preference
       bank        : Class | Domain | Identity  -- the reflector's PROPOSAL; the stored bank is the judge's choice (3.5)
       confidence  : Nat                -- permille, the reflector's own; carried for calibration only, decides nothing
       decays      : Durable | Until Date | State }  -- State: "this is current state, must not be stored"
Evidence { runId : String, what : EvidenceRef }
EvidenceRef = Brief | Outcome | Report | Gate name | Round n | Failure kind | RecalledNote n
```

`what` is a typed pointer into `SessionFacts`; a note whose evidence does not resolve there is not built (`ofRaw_none_of_unresolved`), so **a note without provenance is unrepresentable**. `decays = State` is the reflector's own marker that the thing is state (a branch name, a count, today's red test); such a note is never storable (`state_not_storable`), and the judge's DURABLE question is a second, independent check on a reflector that mislabels. `preference` notes can only go to the identity bank; if the profile attaches no identity bank, or does not allow an automatic write to it (default: not allowed), they are dropped.

Stored text is the note's canonical rendering (`Note.render`), whose FIRST line is the provenance (`note of run <id>, kind <k>, bank <b>, evidence <e>, decays <d>`), then the statement and the situation; `Note.decode (render n) = some n` (round trip) and a text that is not a rendering decodes to `none` (a legacy or foreign record stays a candidate for recall, flagged `unstructured`, and is judged like the others). The provenance is therefore inside the text the recall quotes.

### 3.4 The judgment: per note, in one request

State: `{"note": {...the Note...}, "facts": {...the evidence it points at, resolved from SessionFacts...}, "task": {...}, "known": [{"bank", "text"}...], "banks": {"class": "<what the class bank is for>", "domain": "<what this project's bank is for>"}}`. `known` is what already exists on the topic: the candidates of the run's own judged recall AND the result of ONE `search` per note with its statement over the attached banks and the staging banks (the provider's `search`, 0.6 to 1.4 s). Each question of the one request is answered independently:

| Name | Kind | The question (wording sketch) | Fail-closed row |
|---|---|---|---|
| `durable` | `noul` | will this still be true and useful next month, or is it the state of the moment (a branch, a count, a transient failure)? | needs yes |
| `supported` | `noul` | do the cited facts actually establish the statement, or does it claim more than they show? | needs yes |
| `new` | `noul` | is it NOT already said, even in other words, by any note in `known`? | needs yes (no `known` was available at all: not asked, so dropped) |
| `secret` | `noul` | does it contain a credential, token, key, password, or other secret, in any form or encoding? | needs no |
| `private` | `noul` | does it state a fact that belongs only to this project or its owner and must not be read by work on other projects? | needs no for the class bank |
| `bank` | `choice` | `domain` (true of this project only), `class` (true for any project of this kind of work), `identity` (about who the work is for): which? | the chosen option must be confident |

Secret and private are judgments: never a pattern, never a list. The existing redaction of known secret values (`Redact`, applied at every door) stays as the first, deterministic layer; the judge catches what no list knows. A `kind = Preference` note is judged with the same questions; its only admissible bank is identity.

**Routing is the judge's typed choice.** `bank`'s options are offered in the order `domain`, `class`, `identity` (only the options the profile attaches; identity only when auto-write to it is allowed). The reader `MemoryRoute.routeOf` is new (the reader `judgmentOf` returns `failed` for a choice answer, correctly): it takes the decoded `Answer.choice k ps` and answers `some b` only if `k` is an offered option, `ps` has exactly one entry per option, and the chosen option's probability is `hi` or more under the route's thresholds (data), else `none`. Ties go to the NARROWER scope (`domain` before `class`): a note in the wrong class bank reaches every project, in the wrong domain bank one project (`tie_goes_narrower`). The reflector's proposal in `Note.bank` is an input to the question's state only; the table never reads it (`verdict_ignores_proposed_bank`).

### 3.5 The truth table (fail closed toward DROPPING)

`MemoryRoute.verdict : Thresholds-set -> Note -> NoteJudgments -> Verdict` with `Verdict = write b | drop reason`. It writes **iff all of**:

`decays` is `Durable` or an `Until` not yet past (code: a typed date compare) AND `durable` yes AND `supported` yes AND `new` yes AND `secret` no AND `routeOf` is `some b` AND (`b` is not `class` OR `private` no) AND (`kind = Preference` implies `b = identity`).

Anything else is `drop` with the FIRST failing clause in the fixed order above as the reason (typed, for telemetry and calibration). A failed, missing, unsettled or undecodable answer to any one question fails its clause. A secret or private "yes" never writes (`secret_yes_drops`). A lost lesson is cheap, a wrong memory steers many workers: so there is no "write anyway" row, no majority and no fallback to the reflector's bank.

### 3.6 Staging, review, promotion

**Staging banks.** An accepted note is retained into `<stage_prefix><target bank name>` (e.g. a prefix `lung-stage-` and the class bank `lung-class-<profile>`): one staging bank per target, so the review knows where a note is meant to go from the bank itself. `stage_prefix` is profile DATA, required not to be related (prefix of, or prefixed by) the class, domain and identity prefixes, exactly as `MemoryBanks.Rule.related` already requires of those three (`stage_disjoint`). The staging banks are NOT in the attached `banks` of any run and not in the recall's lookups (`staged_never_recalled`). The run's write scope is widened to a separate write-only set `stageBanks` (never read). The stage write uses the existing machinery unchanged: idempotent key `lung:<run id>:ref:<n>`, text stored out of line, write-ahead intent `memory.stage`, post, ONE terminal record; `--recover` resends only the intents with no terminal record (`MemoryRetain.pendingNotes`'s pattern, one more `Part`).

**Who reviews, and what the review checks.** A **reviewer** is an ordinary pool item under a reviewer profile (a role is a profile: decision 0006), queued at the end of the run that staged the notes with the typed handles of the staged notes (so no `list` operation is needed of the provider). It is not the run that wrote them and it uses a different judge route (data) from the writer's. Per staged note it checks, in code first and the judge second:

1. *Code*: the note decodes; its evidence's run id exists among the pool's outcome rows (`BlockDigest.Row`, `lung-queue blocks`) and the cited outcome tag equals the row's; `Until` has not passed; the staged key was written by a run of this pool.
2. *Judge* (same questions as 3.4 with `known` = a fresh `search` of the TARGET bank, re-asked on the other route): `supported`, `durable`, `secret`, `private`, `new` against the target, `routeAgrees` (does the choice repeat?), and `contradicts` (does it contradict a note the target holds?).
3. *Table* (`MemoryPromote.verdict`): promote only if every clause passes on this second look; `contradicts` yes or unsettled: **hold for the owner** (the machine never settles a contradiction between two memories); a failed judge: `defer` (stay staged, tried again at the next review; never promoted by default).

**Promotion** is one retain into the routed target bank (the only write workers' recall can see), key `lung:promote:<staged key>` (idempotent), text = the staged text unchanged plus a reviewer line (who and when, typed); a record `memory.promoted`. **During calibration the owner is the reviewer's authority**: the profile's `promote` is `owner` by default (the reviewer only recommends: `memory.reviewed` with the verdict, and the owner marks promote or reject); `auto` is the owner's switch, flipped only after the staged notes and the would-be verdicts have been read and found right (section 8). Rejected notes stay in staging (the provider has no delete outside scratch banks); the typed `memory.rejected` record is the truth, and a rejected key is never offered again.

**Revocation** (a later slice, 5.6): a promoted note later found wrong is added to a typed `revoked` list (data, by bank and id); `MemoryRecallJudge` drops a revoked candidate before judging (`revoked_not_candidate`). It is the only way to un-teach without a provider `delete`, and needs the owner's word to add an entry.

## 4. What stays, what is deleted

### 4.1 Stays (proved and good; nothing here changes)

- `MemoryWire`: the wire, the fail-closed decoder, `retention`, the scope check (`checkScope_found`), the quote fence and its single closing line (`block_footer_once`), the ZDR rule, the idempotent retain (`retain_idempotent`).
- `MemoryRun`: the settings and the 30000 ms deadline, `askPlan_foreign` (nothing sent to an unattached bank), `askOutcome_scope_safe`, errors become `unavailable`.
- `MemoryBlock`/`System`: `memory_cannot_prompt` (the injection event is the same one, so a recalled text still cannot start, steer or stop work), `remember_oversized`, `memory_replay_step`.
- `MemoryPlan`: `recallDue`, `roundActs`' placement ahead of the brief, `off_is_today`, `replay_never_calls`, `replay_resends_only_pending`, the key shape `lung:<run id>:<part>`.
- `MemoryBanks`: the three scopes and the disjoint-name rule; the stage prefix joins it as a fourth rule of the same kind.
- `MemoryWiring`: `LUNG_MEMORY`, `off_is_today`; the host profile's `memory` object (new optional keys `judge`, `reflect`, `stage_prefix`, `promote` only).
- The journal order law: intent, post, ONE terminal record; a recovery resends only what was intended and never settled.
- `memory_search` (the agent's own, deliberate read: ordinary tool output through the same scope, ZDR and fence; the agent asked for it, so it is not judged by us).

### 4.2 Deleted (each at zero references, after its replacement is wired and shadowed)

1. `MemoryRetain.briefText`, `outcomeText`, `reportText`, `firstLine`, `outcomeWord`'s use in note texts, the three-part `Part` (`brief`, `outcome`, `report`), and `notesOf` as the three-note builder; `Lung.CoreMain.retainFront`'s three-note path; the keys `lung:<run id>:<brief|outcome|report>` (the key shape stays for the new parts).
2. The unjudged injection of a whole recall (`MemoryPlan.inject` applied to `combine`'s output) and the `.empty`/`.unavailable` lines of `MemoryWire.renderOutcome` on the context path.
3. `MemoryPlan.Run.note`, `retainActs`, `noteOf`'s one-note lifecycle statement (already superseded by `MemoryRetain` and kept only as a statement).
4. The agent's `memory_retain` tool (`MemoryTools.retainOn`, `retainPort`, `retainCall`, `noteKey`'s `note:<n>` key, `memory.note`): a worker's lesson reaches memory through the report and the reflection, never by a direct write. (Owner's call: a `memory_propose` tool whose text the reflection reads as one more typed input is possible; it is not in v1.)
5. The single `memory_write_bank` of the profile as a direct write target (replaced by `stage_prefix` and the bank the judge chose; `MemoryBanks.attach_write` becomes "the stage banks of the attached banks").
6. In the docs: 0073's items 2 and 3 as to ranking and what is retained (superseded by 0076), the "State" section's retain description, and the "what leaves the host" sentence of `docs/memory-operations.md` (it must name the reflection and the judge calls and the staged notes).

Net effect on mass: the new modules are small and spec-first; the deletions remove `lung-agent`'s three-note and tool handler code. The owner's standing re-bank rule (0073 slice 9) covers a feature's honest cost; any re-bank beyond it needs the owner's word.

## 5. The new modules, with theorems and non-vacuity witnesses

Each is a pure `spec/` module, imported by no `impl/` until its wiring slice (branch by abstraction), behind flags defaulting OFF. Each theorem below is stated with what it RULES OUT. Every conditional theorem has a concrete witness (`decide`/`simp`/`rfl`) showing its hypothesis can hold.

### 5.1 `MemoryNote` (types and the stored form)

`Evidence`, `EvidenceRef`, `Kind`, `Decay`, `Target`, `Note`, `SessionFacts`-resolution (`Facts.has`), `Note.render`, `Note.decode`, `Note.ofRaw?`.
- `evidence_ne_nil`: every `Note` has at least one evidence entry (by the type). Rules out a note without provenance.
- `ofRaw_none_of_unresolved`, `ofRaw_some_resolves`: the smart constructor builds a note iff every evidence pointer resolves in the facts. Rules out a lesson that cites something that did not happen.
- `decode_render`: `Note.decode (Note.render n) = some n`. Rules out loss in the stored form. `decode_none_of_foreign`: a text without the provenance header decodes to `none`.
- `render_first_line`: the first line of `render n` carries the run id of the first evidence, the kind and the target bank. Rules out an injected note that does not show its source.
- `state_not_storable`: `Note.storable n = false` when `decays = State`. Rules out storing the state of the moment.
- Witness: a concrete note (a `Gate` evidence, `Durable`) is `storable`, round-trips, and its render starts with the run id; and the same note with `State` is not storable.

### 5.2 `MemoryRecallJudge` (the judged recall)

`RecallTask`, `taskOf`, `questionsOf` (the request), `Row`, `rowOf` (via `decide2`), `injectedSet`, `finalOutcome`, `recordJson`, `thresholdsOfProfile`.
- `questions_names_nodup`: the request's names are distinct (`Request.questions_get` then applies). Rules out two candidates sharing an answer.
- `rowOf_failed_left/right`: a failed judgment on either question is `skip` (from `decide2_failed_*`). Rules out an injection on a failed call.
- `inject_iff`: a candidate is injected iff its `useful` is in the `yes` band and its `misleads` in the `no` band. Rules out every other pair, including `useful` yes with `misleads` unsettled.
- `injected_sublist`, `injected_subset`, `injected_order`: the injected set is a sublist of the candidates in the provider's order. Rules out an added, invented or reordered note.
- `no_judge_no_injection`: judge unavailable (every judgment `failed`) gives `[]`. `injected_judged`: every injected candidate has both answers present. Rules out an injection with no judge answer.
- `injected_in_scope`: with `combine_scope_safe`, the injected set holds only records of attached banks.
- `inject_antitone_in_hi`: raising `useful.hi` or lowering `misleads.lo` never adds an injected candidate. Rules out a stricter profile injecting more.
- `inject_nothing_of_bad_thresholds`: a profile whose thresholds are not a band injects nothing.
- `empty_no_event`: `finalOutcome [] = none` (no `memoryReply`, no block); `ctx_unchanged_when_empty`: the context and journal equal today's off bytes plus the one record. Rules out an empty block.
- `record_injected_eq`: the record's `injected` list is the set injected; `record_candidates_complete`: every candidate is in the record. Rules out a record that disagrees with what happened.
- `revoked_not_candidate` (with 5.6).
- Witnesses: three candidates with answers `(900,50)`, `(900,500)`, `(100,50)` and the default thresholds inject exactly the first; the same with all `failed` injects none.

### 5.3 `MemoryReflect` (the reflection step)

`SessionFacts`, `factsOf` (from typed journal records), `factsJson`, `decodeCandidates`, `candidatesOf`, the journal facts `memory.reflected`, `memory.reflect_failed`.
- `factsJson_keys`: the keys of the facts the reflector reads are exactly the fixed list (section 3.2). Rules out raw tool output and reasoning reaching the reflector.
- `decodeCandidates_garbage`: a reply that does not decode gives `[]`. Rules out a partial or guessed parse.
- `candidates_resolve`: every candidate returned by `candidatesOf` resolves its evidence against the facts (from `ofRaw_some_resolves`).
- `reflect_after_outcome`: the reflection is due only when the run's typed outcome is journaled, and never for a clarification (as `notesOf_clarification`); `reflect_off`: switch off gives no reflection (`off_is_today`).
- `reflected_before_judged`, `replay_never_reflects`: the reflector's stored result is journaled before any judgment, and a recovery that finds it does not call the reflector again (a model call is neither idempotent nor free).
- Witnesses: a facts value with one failed gate and a raw note citing `Gate "tier1"` gives one candidate; the same raw note citing `Gate "x"` (absent) gives none.

### 5.4 `MemoryRoute` (the per-note truth table and the choice reader)

`NoteJudgments`, `routeOf`, `Verdict`, `verdict`, `reasonOf`.
- `verdict_write_iff`: `write b` exactly when the conjunction of 3.5 holds. This is the whole table in one statement.
- `drops_on_failed` (one theorem per question: `durable`, `supported`, `new`, `secret`, `private` when `b` is class, `route`): a failed judgment on the question drops. `unsettled_drops`: a band answer drops. Rules out a write without a judge answer.
- `secret_yes_drops`, `private_never_class`: a class write needs `private` no; a secret yes never writes to any bank.
- `bank_is_judges_choice`: `verdict … = write b` implies `routeOf … = some b`. `verdict_ignores_proposed_bank` and `verdict_ignores_confidence`: the verdict is unchanged when the note's proposed bank or confidence changes. Rules out the reflector choosing the bank or its self-confidence deciding.
- `routeOf_none_of_malformed`: a choice with an unoffered key, a wrong number of probabilities, or a chosen probability below `hi` is `none`. `tie_goes_narrower`.
- `write_target_attached`: the chosen bank is one the profile offered (hence attached).
- `preference_only_identity`.
- Witnesses: a note with `(durable, supported, new, secret, private) = (900, 900, 900, 50, 50)` and `bank = domain` at 900 writes `domain`; flipping each answer in turn drops (seven concrete `decide` lines, one per clause).

### 5.5 `MemoryStage` (the staging banks)

`stageBank`, `StageRule`, `stageKey`, the write program `stageActs` and its journal facts (`memory.stage`, `memory.staged`, `memory.unstaged`).
- `stageBank_wellFormed`, `stageBank_injective`: a staging bank is a well-formed name and two targets never share one.
- `stage_disjoint`: for a rule whose prefixes are unrelated, no staging bank equals a class, domain or identity bank. `staged_never_recalled`: `recallPlan` over the attached banks never names a staging bank. Rules out workers recalling an unreviewed note.
- `acts_post_iff_write`: `stageActs` holds a post for a note iff its verdict is `write`. Rules out a write without a judge answer and a drop that is written anyway.
- `stage_intent_before_post`, `stage_post_before_terminal`, `stage_replay_resends_only_pending`: the order law of `MemoryPlan`, one more `Part`.
- `stage_off`: switch off or no stage prefix: no write (`off_is_today`).
- Witness: a rule with class prefix `lung-class-`, domain `lung-domain-`, stage `lung-stage-` has staging banks disjoint from all attached banks of a concrete run (`decide`).

### 5.6 `MemoryPromote` (the review table, and revocation)

`Review` (typed code results and judgments), `verdict : Review -> Decision` with `Decision = promote b | hold | reject reason | defer`, `promoteKey`, `revoked`.
- `promote_iff`: `promote b` exactly when the code checks pass and every judgment passes on the second look (`supported`, `durable`, `secret` no, `private` as 3.5, `new` against the target, `routeAgrees`, `contradicts` no) and the owner's mode allows it (`promote = auto`, or an owner mark present).
- `contradicts_never_promotes`: `contradicts` yes, unsettled or failed gives `hold` or `defer`, never `promote`. `failed_defers`: a failed judgment never promotes. `owner_mode_never_auto`: under `promote = owner` with no mark, nothing is promoted.
- `promote_bank_is_routed`: the target is the bank the staged note's route named, and it is attached (so a promotion cannot widen scope: a domain note cannot be promoted to the class bank).
- `expired_never_promoted`; `promote_key_idempotent` (a repeat writes once).
- `revoked_not_candidate`: a revoked (bank, id) is removed from the candidates before judging.
- Witness: a staged note with all-pass answers and an owner mark promotes; the same with `contradicts` 800 holds.

### 5.7 `MemoryMeasure` (the counts, no thresholds)

`Tally` over `memory.recall_judged` and `memory.helped` records: `injected`, `injectedHelped`, `injectedNotHelped`, `injectedUnsettled`, `skippedHelped` (the shadow phase's would-have-helped), `skipped`. Theorems: the counts partition the records (`tally_partition`); a tally is additive over runs (`tally_append`). The ratios are computed in a report from these counts; no ratio is compared to a constant by code.

## 6. Cost, latency, and thresholds

### 6.1 The extra calls

| Step | Calls | Where in time | Draws on |
|---|---|---|---|
| Recall (today) | the provider's lookups, ~5 s per bank in parallel | before the first model call | the memory deadline |
| Judged recall (new) | **one** judge request with 2 yes/no per candidate (2N questions) | after the recall, before the first model call: ON the critical path; the only added latency before work starts | allowance line `memory_judge` |
| Reflection (new) | **one** chat call of the writer class | after the typed outcome; the report, outcome and exit code never wait on or change by it | `memory_reflect` |
| Per note (new) | one `search` (0.6 to 1.4 s, observed) and one judge request (5 yes/no + 1 choice) | after the reflection; notes in parallel | `memory_judge` |
| Staging post | one retain per accepted note (~3 s for a first write to a bank, observed) | same | the provider's own cost record (0073 item 6) |
| Review | per staged note: one search, one judge request, one retain on promotion | a later pool item | `memory_review` (the reviewer's own run is an ordinary item with its own spend) |

**Estimates, not measurements** (flagged, see the doubts): from the measured yardstick of 0026 (0.54 s and $0.0000163 for two questions; $0.00002 to $0.00006 per question) a judged recall of 10 candidates (20 questions) is about $0.0004 to $0.0012 and about one second; a note's judge request (6 questions) about $0.0001 to $0.0004. The reflection is a flash-class chat call over a few thousand tokens of typed facts: a few tenths of a cent. Against a worker run that costs dollars the money is small; the latency before the first call and the end-of-run wall time are what the owner will feel.

### 6.2 How it is measured and recorded

Every call leaves one typed `memory.cost` record: `{phase: recall_judge|reflect|note_judge|review|stage, calls, cost_pico, input_tokens, output_tokens, ms, model}` (the `JudgeRun.record`'s numbers, `null` when the provider did not report one, never `0`). The ratio of memory spend to the run's own spend and the wall time added are reported from these typed records by `MemoryMeasure`, so "does memory pay" is read from data. These costs are NOT counted against the run's money fuse (0073 item 6) but against their own allowance lines (profile data per route, like `LUNG_ALLOWANCE_USD`); a **memory spend breaker**, named in `docs/limits.md` (harm: a reflection or judge loop spending money with no run to stop it), makes a memory call that would pass its line fail closed: no injection, no note written. The existing call breaker (`LUNG_CALLS_PER_HOUR`) also applies to these calls.

**Thresholds** are data, set from probes on real inputs (the decision-API skill's step 7) and re-set when the judge model changes: the clear case, an ambiguous case, an unrelated note, an empty task, a negated note, an adversarial note arguing for its own usefulness, a note holding a made-up key in an unusual encoding. Until probed, the captain's default band of 0026 (300 and 700) is the profile's fallback and the phases run in SHADOW. A **holdout** (an optional arm that withholds a judged injection to measure its causal help) is the owner's decision, not part of v1.

## 7. Telemetry: the new typed events

All are journal records and telemetry rows with typed fields; none carries a secret, and a text is a handle to the stored text.

| Event | Fields | Written |
|---|---|---|
| `memory.recall_judged` | section 2.6 | once per judged recall, before the injection |
| `memory.reflected` | `run`, `candidates` (n and the handle of the stored typed list), `model`, usage; `memory.reflect_failed {reason}` | once per run, before any judgment |
| `memory.note_judged` | `run`, `n`, the six answers (permille or null), `route`, `verdict` (`write <bank>` or `drop <reason>`), usage | per note |
| `memory.stage`, `memory.staged`, `memory.unstaged` | `key`, `bank`, `id`/`reason` (intent, then ONE terminal record) | per accepted note |
| `memory.reviewed` | `key`, answers, `decision` (`promote`/`hold`/`reject`/`defer`), `reviewer`, usage | per staged note |
| `memory.promoted`, `memory.rejected`, `memory.held` | `key`, target bank, `id`/`reason` | on the decision |
| `memory.cost` | section 6.2 | per call |
| `memory.helped` | `run`, `n`, `helped` (permille or null), `judge` | per injected note (and in the shadow phase per candidate), a hindsight judgment on `{task, outcome, report, note}`: "did this note bear on how the work went?"; never a read of the agent's words |

**Recall precision** = injected notes judged `helped` / injected notes, from `memory.recall_judged` joined to `memory.helped` (counts, `MemoryMeasure`). **Missed help** (the judge's recall) is measured only in the shadow phase, where `memory.helped` is also asked of the skipped candidates. **Retain quality** = notes promoted / notes written, and the rate of owner reversals. The existing `memory.retain*`, `memory.note`, `memory.tool_unavailable` records go with the deletions of 4.2; `memory.unavailable` stays.

## 8. The order of the slices, and the rollout

Numbering continues from 0073's slice 10. Each landing is small, proved and unwired until its wiring slice; every wiring is behind a flag defaulting OFF; a phase is switched on only by the owner (0073 item 7 stands: nothing for Cookie, Augur or Forge before the owner has seen a live run).

| Slice | What | Enables |
|---|---|---|
| 11 | `MemoryNote` (types, render/decode, resolution) | nothing (unwired) |
| 12 | `MemoryRecallJudge` + `MemoryMeasure`'s recall counts | nothing |
| 13 | **Wiring: judged recall**, flag `memory.judge.mode = off | shadow | live` (default off): shadow judges and records, injects nothing; live injects the judged set. The unjudged `inject` is NOT reachable when the flag is set | **phase R1 (recall shadow), R2 (recall live)** |
| 14 | `MemoryRoute` (table, choice reader) | nothing |
| 15 | `MemoryReflect` (facts, decoder, candidates) | nothing |
| 16 | `MemoryStage` (names, order law) | nothing |
| 17 | **Wiring: reflective retain + staging**, flag `memory.reflect.mode = off | shadow | stage`: shadow reflects, judges and records, writes nothing; stage writes to the staging banks. `LUNG_MEMORY` with a write bank no longer reaches the three-note path | **phase T1 (retain shadow), T2 (retain to staging)** |
| 18 | `MemoryPromote` + the reviewer item, `promote = owner` | **phase P1 (owner-marked promotion)** |
| 19 | the contract: the deletions of 4.2 (zero references), the doc corrections (0073 state, `memory-operations.md`, `docs/limits.md`, trust ledger T51's "Enters"), the scoreboard re-bank within the standing rule | |
| 20 | `promote = auto`, revocation | **phase P2**, the owner's word only |

**What this means for the rollout plan.** The 0073 plan's remaining step, "the capped live trial", is re-pointed: the trial is the shadow phases R1 and T1 (capped: `LUNG_MAX_TASKS=1`, a small `LUNG_CALLS_PER_HOUR`, a scratch bank first), not the old path. **No memory phase may be enabled until the judged recall (for recall) and the reflective retain with staging (for retain) have landed**: until slice 13 no profile may carry a `memory` object, and until slice 17 none may carry a write bank. Between slices 13 and 17, recall may go live while nothing is retained: a recall over banks the owner has curated by hand is safe because every hit is judged. The two halves are independent: recall needs no staging, and the retain's NEW check falls back to the `search` when the run had no judged recall. The owner reads, at each step: the shadow records (R1, T1), the first staged notes and the reviewer's recommendations (T2, P1), and only then flips a switch.

## 9. What I doubt, did not check, or leave to the owner

Not checked (documents only; no build or run):

1. That `Judge.Thresholds.default` (300/700) is right for any of the new questions; they are meant to be probed (6.2). The `secret` clause in particular may need a stricter `lo`.
2. The cost and latency figures of 6.1: extrapolated from the 0026 yardstick for `noul` questions; a 20-question request and the reflector's call have not been measured.
3. That the decision API answers 2N independent questions in one request at acceptable quality and within its window for many candidates (the 0026 measurement is for two questions), and that a `choice` answer's per-option probabilities decode as `JudgeWire.Answer.choice` expects (the existing code reads only `noul` for decisions; `routeOf` is a new reader).
4. The selection of journal records that feed `SessionFacts` (names of the typed gate, round and failure records): not read here; the `MemoryReflect` slice must list them, and a typed highlight that is not in a typed record today would need its own spec first.
5. That the provider's duplicate-text refusal is per bank (0073 slice 8 says the provider refuses a text it already holds under another key; whether a promotion of the same text into another bank is accepted is unverified; the promotion's reviewer line makes the text differ, which is the safe side).
6. That the provider keeps staging banks apart and creates them on first write (the same mechanism as any bank, observed for the domain bank; `docs/memory-operations.md` section 1) and that `search` over several banks needs no new op.
7. That the first live runs (0073: "the first live runs were done") did not already write slice-8 log notes into a real bank. If they did, the judged recall treats them as candidates and most would be skipped, but deleting them is irreversible and the owner's call.
8. Where the vbm family registry is: `docs/plan/70-components.md`, named in `AGENTS.md`, is not in this tree, so "does `vbm-memory` already offer a judged recall or note type" is unchecked (rule of two). If it does, depend on it.
9. That `Std.Time` is the right core type for `Until Date` in `MemoryNote` (core first); to be confirmed in slice 11.
10. The reviewer's mechanism as a pool item (the queue's item type for a review, its profile, how the staged handles travel) was designed from the 0057/0073 descriptions, not from the current `lung-queue` and `lung-work` code.

Left to the owner: the thresholds and allowances; whether the `memory_retain` tool is deleted outright (this design) or kept as a proposal input; whether identity banks may ever be written automatically (default no); the holdout arm; promotion `owner` to `auto`; the one-time look at what the first live runs left in the banks.
