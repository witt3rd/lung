# Source of inspiration: a generic specification of risk, consequence and learned autonomy

**Provenance.** Sections "The specification" through "How to evaluate it" of an impact-system design brief (v1, 22 November 2026) written for another of the owner's projects. It is GENERIC and names no product. It is kept here, with the owner's direction, as the INSPIRATION for lung's own theory of risk, consequence and adaptive learning from human feedback (`docs/studies/impact/`). It is not lung's specification and nothing here is adopted. Its Lean model (`lean/`) compiles on Lean 4.35.0 with no `sorry` and only the standard axioms, and proves monotonicity, the dominance of the floors, threshold monotonicity, totality and learning safety. **Before this is published as part of a public repository the owner must confirm its licence.** The original document's other sections (the product's current state, findings, questions to its owner) are deliberately NOT copied.

---

## The specification

This part is generic. It names no product, and a team that has never seen the rest of this brief should be able to build the system from it.

### The problem and the shape of the answer

**Problem.** Autonomous agents take many decisions. Some are cheap and reversible; some commit money, destroy data or reach many people. Asking a human about all of them wastes the human and removes the point of autonomy. Asking about none removes accountability. A fixed list of rules is too blunt and does not follow the people it serves.

**Goals.**

- G1. Every autonomous decision is rated, and the rating is recorded with its reasons.
- G2. A decision that could cause serious or unrecoverable harm is never taken alone, whatever the score says.
- G3. The line between "alone" and "ask" belongs to an accountable human and is explained to them.
- G4. The line adapts to evidence, slowly towards autonomy and quickly away from it.
- G5. When no human answers, the system waits. It never acts.
- G6. Every rule is checkable: given the records, anyone can recompute the decision.

**Non-goals.** This is not a general risk-modelling method, a replacement for access control, or a way to prove that an assessor is honest. It assumes assessments are produced by a process that is independent of the decision (see "Who assesses").

### Vocabulary

| Term | Meaning |
|---|---|
| Action | A thing an agent proposes to do, with its assessed consequences |
| Consequence | One thing that could happen as a result, with its own ratings |
| Accountable human | The person whose domain the decision falls in, who answers for it |
| Delegate | An agent that acts for the accountable human and may answer, if policy allows |
| Class | A named kind of decision, such as credentials or spending |
| Floor | A fact that makes the risk unbounded, whatever else is true |
| Cut | The first risk rank at which a human decides, from 0 to 3 |
| Cap | The most autonomy a human allows: the learned cut may not exceed it |
| Frontier | The risk rank equal to the cut: decisions a human answered, one step above autonomy |
| Outcome | What happened afterwards: clean, harmful or reverted, with its source |

: Vocabulary.

### The model of one action

An action is rated from a list of consequences, each with these fields. Every scale is ordinal and finite, worst last. The *assessor* fills them in from facts, in typed form.

| Field | Values (rank) | Meaning |
|---|---|---|
| Likelihood | improbable 0, remote 1, occasional 2, probable 3, frequent 4 | How likely the consequence is |
| Severity | negligible 0, marginal 1, critical 2, catastrophic 3 | How bad it is if it happens |
| Irreversibility | undoable 0, costly 1, unrecoverable 2 | *Undoable*: a verified way back exists. *Costly*: no clean undo, but the harm can be repaired or absorbed at a bounded price. *Unrecoverable*: harm that cannot be repaired (data destroyed, money gone, something disclosed, people committed) |
| Cost | none 0, notable 1, heavy 2, overCap 3 | Money, in bands relative to the person's budget. *overCap* means past the hard cap |
| Time | brief 0, long 1, veryLong 2 | Effort and elapsed time to do it, or to repair it |
| Reach | self 0, team 1, outsiders 2 | The blast radius: who is affected |
| Uncertainty | known 0, doubtful 1, unknown 2 | How far the assessor trusts its own likelihood and severity |
| Classes | a set of class ids | The kinds of decision the consequence touches |

: Fields of a consequence. Bands (cost, time, reach) are set by the deployment, relative to its own scale.

**An assessment is valid** only if every field is present. *Unrecoverable* with *negligible* severity is inconsistent and is treated as unrecoverable (fail closed) and sent back to the assessor. An action with no consequence listed is *unassessed*, and is never autonomous.

### How the facts combine into one risk

The result is a **risk**, one of *low*, *medium*, *serious*, *high* (ranks 0 to 3), or *unbounded* (rank 4). The rule is exact:

1. **Floors.** A consequence is *floored* if it touches a reserved class, or its irreversibility is *unrecoverable*, or its cost is *overCap*. An action is *floored* if any consequence is floored, or if it has no assessed consequence.
2. **Doubt pushes up.** Let *u* be the uncertainty rank. Then *L′ = min(4, L + u)* and *S′ = min(3, S + ⌊u/2⌋)*.
3. **The table.** The base level is *min(3, max(0, S′ + ⌊(L′+1)/2⌋ − 1))*. This is the 4 by 5 table below.
4. **Aggravators.** Let *a = min(2, ⌊(min(2, cost) + time + reach + irreversibility) / 2⌋)*. Every two band-steps lift the level by one, and at most two levels in all.
5. **Level of a consequence.** *min(3, base + a)*.
6. **Risk of an action.** *unbounded* if floored; otherwise the **maximum** level over its consequences.
7. **Reserve.** The decision is *reserved* when risk rank ≥ *min(cut, 3)*, else *autonomous*.

| Severity \ Likelihood | improbable | remote | occasional | probable | frequent |
|---|---|---|---|---|---|
| negligible | low | low | low | medium | medium |
| marginal | low | medium | medium | serious | serious |
| critical | medium | serious | serious | high | high |
| catastrophic | serious | high | high | high | high |

: The reference table (step 3). Any table that never gets better as either axis gets worse may replace it; the proofs need only that.

**Why this rule.**

- **Floors are not weights.** A weighted sum lets a cheap, fast, popular action outvote an unrecoverable harm. For harm that cannot be taken back, the right comparison is not "how much is it worth" but "who is accountable". So these facts are not scores: they make the risk *unbounded*, which no cut reaches.
- **The worst consequence counts, no average.** Many small risks must not dilute one large one, and an assessor must not be able to hide a bad outcome among harmless ones.
- **Doubt pushes up.** A wrong autonomous decision costs far more than an unneeded card. An assessor that does not know is told, by the rule, to ask. It also gives the assessor a reason to find out.
- **Aggravators are bounded and halved.** Cost, time and reach matter, but a rating that two or three of them could inflate freely would turn into a points game. They lift at most two levels, and never create a floor. Money is the one exception, because money is the one hard cap: only spend past the cap is a floor.
- **Judgment over caps.** Only money has a hard cap. Time and effort are judged, not capped: a long task is lifted a little, and an unusually long one goes to a judge at a checkpoint, not to a counter.
- **Order is monotone.** A worse value in any field never lowers the risk (proved in section 5).

### The threshold: who decides, per class and per person

**The cut** is the rank at which a human decides. It is held per *key*: (accountable human, project, class), and where the deployment has levels of agent, per level, with a lower level's cut never above the next one's. The cut in force for a decision is the smallest of the contributing limits:

*cut in force = min(administrator's ceiling for the class, the human's cap, the learned cut, 3)*

so a lower level narrows and never widens (proved: `effective_cut_narrows`).

**Which human.** The decision names the accountable human: the person whose domain it is, by their role and the conversation, never by the agent's choice alone. If none can be named, it goes to the project's owner; if there is none, it waits. A decision that names a person is never decided by an agent at any rating.

**Routes.** Given the verdict:

| Condition | Route |
|---|---|
| risk rank < cut | **agent**: decide, record, observe |
| reserved, and a floor applies (including unassessed) | **human**: only the accountable human, or another eligible human |
| reserved, no floor, and the policy lets a delegate answer | **delegate**: an agent acting for the human, who may hand back |
| reserved, no floor, no delegate | **human** |

: Routes (proved: `route_agent_iff`, `floor_never_delegate`).

A delegate's answer is recorded as the delegate's, with the human's name, and is reversible by the human at any time. It is never evidence for raising the human's cut (see learning), because the human did not look.

**Every autonomous decision records its expectation:** the assessment, the cut and each limit that contributed to it, the route, and the expected outcome. Later, the outcome is recorded against it. The audit reads the pairs.

### What the person sees: the decision card

A card is for a busy person who knows nothing about the agent's reasoning. It is written in plain words, with no scores. It has these parts, in this order, and a card missing a part is refused and returned to its writer.

1. **The question**, in one sentence: what is being decided and what happens if yes.
2. **Why it is yours**, in one sentence naming the rule that fired: "this touches credentials, which are always yours", "this cannot be undone", "this is past your money limit", "this is serious, and your line is medium", or "the assessor was not sure".
3. **What could go wrong**: the worst consequence in words, how likely, how bad, whether it can be undone (and how that was verified), what it costs, how long, who is affected.
4. **The options**, each with its cost, with exactly one recommended; the smallest option that stays within what was asked; and the option to do nothing.
5. **If you do not answer:** "Nothing happens. The work waits." With the reminder schedule.
6. **Your controls:** accept as proposed, choose another, say no; and, where allowed and only after evidence, "decide this kind yourself from now on, up to ..." and "always ask me about this kind".
7. **Evidence**, linked: what the assessment read, the previous answers to similar cards, and where the line stands.

The card keeps four stages apart: proposed, authorized, executed and verified. The person can always see what has been done and can always stop it.

### If no one answers, and if the person changes their mind

**No answer.** A reserved decision stays *open*. The action does not run. The work it blocks is parked with everything done so far kept. The system sends a reminder to the accountable human at a set interval, then offers the card to the next eligible human (any person who may answer such decisions, never an agent). **Silence is never approval**, and there is no timeout that turns into "yes". A deployment may set, per class, a *silence default* of *wait* (the standard) or *decline and park*; it may not set *accept*. (Question 9.)

**A time-critical decision.** The card shows the cost of waiting, and offers the smallest safe step that can be taken without an answer (for example, pause instead of proceed). It is still the person's choice.

**Changing an answer.** An answer is an event. A later answer from the same person, or any eligible person, replaces it, and both stay on the record. The card says, before the person answers, how long the answer can be changed and what changes cannot be undone. On a reversal: if the action has not started, cancel it; if it started and has a way back, run that way back; if it cannot be undone, record that and the remaining effects. A stop is not a promise to undo. First valid answer wins; every answer records who gave it and why.

### Learning the line

**What is learned.** One number per key: the cut. The evidence is only the human's answers and what happened next. There is no learning from the agent's own claims.

**The record.** Per key the system keeps:

| Field | Meaning |
|---|---|
| cut | The first risk rank at which a human decides now |
| cap | The most autonomy the human allows. Always cut ≤ cap ≤ 3 |
| streak | Consecutive clean outcomes at the frontier since the last change |
| start | The cut the key began with: decay lowers toward it and never below |

: The learned record of one key.

**Events and the update rule** (exact; `Learn.step` in the Lean model). *N* is the number of clean frontier outcomes a raise needs.

| Event | Effect |
|---|---|
| clean *r*: a decision at risk rank *r*, answered by a human as proposed, ended with no harm after its observation window | If *r* = cut, streak += 1; otherwise nothing |
| harmful *r*: a decision at risk rank *r* ended harmful or was reverted | If *r* < cut (an autonomous decision): cut −= 1 (not below 0), streak = 0. Otherwise streak = 0 |
| override: a human overrode the proposal | streak = 0 |
| auditPass: a sampled audit found no fault (or the person confirmed a proposed raise) | If streak ≥ *N* and cut < cap: cut += 1, streak = 0 |
| decay: time passed with no evidence | streak = 0; if cut > start: cut −= 1 |
| newDefinition: the model or the class definition changed | streak = 0; cut −= 1 (not below 0) |
| setCap(n): the person set the most autonomy they allow | cap = min(n, 3); cut = min(cut, cap) |

: The update rule. A person's explicit statement ("decide this kind alone up to ...") is a human-authored record, not an update: it replaces the record with that cut and cap, streak 0.

**What counts as harm.** A harmful outcome is a *fact recorded by someone other than the acting agent*: a person flags it, a check or a revert shows it, or an incident records it. An agent can never mark its own decisions clean for this purpose. The observation window (for example seven days) must pass with no revert or flag before an outcome is clean.

**Guards: what learning can never do.** Each is a theorem in section 5 unless stated.

- **Floors and policy are out of reach.** The reserved classes, the money cap and the delegate rule are not part of the learned record, and no event changes them. After any history, a floored action is reserved.
- **The cap is the person's.** The cut never exceeds the cap, and the cap never exceeds 3.
- **Down is immediate, up is slow.** One harmful outcome of an autonomous decision lowers the cut by one at once. Raising needs at least *N* clean outcomes *at the frontier*, then an audit, then it moves one step and the streak restarts. Raising is possible only on an audit pass.
- **No farming.** A clean outcome away from the frontier changes nothing, so many easy wins cannot buy authority for hard decisions.
- **A bound.** After *k* clean outcomes, the cut has risen by at most ⌊(streak₀ + *k*) / *N*⌋.
- **New definitions start lower.** A replaced model, or a change of what a class means, lowers the cut by one and clears the streak. Authority belongs to the class and the evidence, not to an agent's name; the evidence for a model is its own.
- **Decay.** With no evidence for a period, the cut falls back toward where it started, never below.
- **Humans only.** An answer by a delegate is not frontier evidence. Only a human's own answers and independent outcome facts count towards a raise.
- **A raise is announced.** Every raise and every lowering tells the person, with the reason and the evidence, and offers one tap to undo.

**Recommended starting numbers** (proposals, question 3): *N* = 20 clean outcomes at the line; a seven-day observation window; one audit pass per key per week, sampling at least 5 or 25% of recent frontier answers; decay after 60 idle days; default cut 2.

**Stored, scoped, explained.** The truth is an append-only event log per key: event, time, who, evidence references (decision ids, outcome ids), and the reason. The record above is the *fold* of the log, so any state can be recomputed and replayed. A key is (accountable human, project, class); a new project starts from the person's defaults and a new key from the deployment's default cut. The person can always ask. The answer is a plain statement generated from the log, for example:

> *For you, on spending: I decide alone when the risk is up to Medium. I moved the line up on 3 October after 20 of your last 20 Serious answers were accepted as proposed and none went wrong, and the weekly check passed. On 12 October I moved it down because a Medium decision of mine was reverted (link). You can see the evidence, lower the line, or raise the most I may take.*

### Who assesses, and keeping the assessor honest

- **Separate stages.** The assessor that rates likelihood and severity never sees the cut, the people, or who may answer. The writer that explains the card never sees the rating.
- **Typed answers.** The assessor returns the typed fields of the table and no free text that the rule reads. A word such as "security" or "pre-approved" is evidence, never authority.
- **Floors by rule where possible.** Reserved classes, the irreversibility test and the money cap are computed from typed facts (the target environment, whether a verified way back is on record, the priced spend), not guessed by a model. A model is asked only for the likelihood and severity that rules cannot give.
- **Independence.** The assessor should be a different model or a different family from the agent whose action it rates. Agents that share a model or evidence do not give independent opinions.
- **Fail toward waiting.** If the assessor fails, times out, or is unavailable, the action is *unassessed*, which is reserved.
- **A new assessor starts in shadow.** It proposes ratings that are scored against the human's answers; it takes decisions only when a measure the owners set is met (for example 30 rated and at least 90% matching), and begins one level lower.

### Failure modes and abuse

| Failure | How it arises | Guard |
|---|---|---|
| Gaming the score | An agent describes a big action as small, picks a gentle class, or hides a bad consequence among harmless ones | The worst consequence counts; floors come from typed facts and rules; the assessor is independent; audits compare ratings to outcomes; a mismatch lowers the cut |
| Splitting | An action is cut into many small ones, each autonomous | Rate by a window per agent and class, and sum risk over it (P7) |
| Prompt injection | Text in the work claims authority | Only typed fields and recorded facts count (P6) |
| Over-reserving | Too many cards; people stop reading | A card budget per person; batching and ranking; the share answered "accept as proposed" feeds raising; never solved by auto-approving |
| Rubber-stamping | A tired person accepts everything, which then raises the line | Raising needs an audit that re-reads a sample; fast answers with no change are flagged; humans' evidence only |
| Under-reserving | A raised line meets a harmful case | Down at once on one harm; floors never move; cap |
| Drift | The assessor, the work or the definition of a class changes | A new model or definition starts one lower; decay; periodic recalibration against labelled cases |
| Correlated error | The same model assesses and acts | An independent assessor; audit on outcomes, not on agreement |
| Stale evidence | Old clean runs justify a raise now | Observation window; streak reset; decay |
| Social engineering of the cap | Someone raises the cap in the person's name | The cap and a reserved class are constitutive: only the person changes them, authenticated; an agent never does |
| A silent failure | The assessor is down and everything runs | Unassessed is reserved; a down assessor means more cards, not fewer |

: Failure modes.

### The records an implementation keeps

| Record | Fields |
|---|---|
| Assessment | action id, consequences (typed), assessor id and version, time |
| Decision | action id, risk, each limit that contributed to the cut and its source, verdict, route, reason code |
| Answer | decision id, who (human or delegate, with the human's name), choice, note, time, supersedes |
| Outcome | decision id, clean, harmful or reverted, source (never the acting agent), time |
| Preference event | key, event, before, after, reason, evidence references |

: Records. Reason codes: *floor-class*, *floor-unrecoverable*, *floor-cap*, *unassessed*, *at-or-above-cut*, *under-cut*.

### Build order for an implementer

1. The types and the risk function, with the table as data. Port the Lean examples as tests.
2. The route and the card writer, with the card check. Run in *shadow*: record what would have been routed, route everything to a human.
3. The records and the fold. Replay must reproduce every state.
4. The assessor, behind the rule-based floors, in shadow, scored against human answers.
5. Turn on the route for the lowest class, then more, as the measure is met.
6. The learning events and the audit; announce raises and lowerings.
7. The explanation statement, the evaluation harness and a kill switch that returns to shadow.

## The Lean model

The model is in `lean/` beside this document, and is written without any library (no Mathlib), against the toolchain the product's own theory package pins. **Compiles: yes.** Hosts chef and mcfeely, Lean 4.35.0 (`leanprover/lean4:v4.35.0`), `lake build`, 22 November 2026, about 11 seconds. It has no `sorry`, and no axiom beyond the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

The risk function, the reserve predicate and the route are in `ImpactGate/Risk.lean`; the learning record, the update rule and the safety theorems are in `ImpactGate/Learn.lean`; the executable table and the scenario examples are in `ImpactGate/Table.lean`.

### The executable table

`lake build` prints this (cut 2 and cut 3 are the verdict at those cuts; the route is at cut 2):

| Action | Risk | Cut 2 | Cut 3 | Route (cut 2) |
|---|---|---|---|---|
| rename a label | low | autonomous | autonomous | agent |
| tune staging | medium | autonomous | autonomous | agent |
| tune staging, assessor unsure | high | reserve | reserve | delegate |
| big refactor | high | reserve | reserve | delegate |
| staging migration | serious | reserve | autonomous | delegate |
| drop a table, no way back | unbounded | reserve | reserve | human |
| rotate a key (reserved class) | unbounded | reserve | reserve | human |
| buy a licence over the cap | unbounded | reserve | reserve | human |
| tidy a note (class 5) | medium | autonomous | autonomous | agent |
| nothing assessed | unbounded | reserve | reserve | human |

: Output of `lake build` on the sample policy.

### What is proved and what is not

| Property | Theorem |
|---|---|
| Worse likelihood, severity, irreversibility, cost, time or reach, or one more class, never lowers the risk of a consequence | `consequenceRank_mono`, and one per field: `likelihood_mono`, `severity_mono`, `irreversibility_mono`, `cost_mono`, `time_mono`, `reach_mono`, `class_mono` |
| The same for an action: worsening a consequence, or adding one, never lowers the risk of an assessed action | `actionRank_mono` |
| Uncertainty never lowers risk | `uncertainty_never_lowers` |
| A reserved class is reserved at any cut | `reserved_class_dominates` |
| An unrecoverable consequence is reserved at any cut | `unrecoverable_dominates` |
| Spend past the hard cap is reserved at any cut | `over_cap_dominates` |
| An unassessed action is reserved at any cut | `unassessed_reserved` |
| All floors together; a floored action is never decided by a delegate | `floor_touched_reserved`, `floor_never_delegate` |
| Raising the cut never reserves more | `threshold_mono` |
| Narrowing never widens: the cut in force allows nothing that a contributing limit forbids | `effective_cut_narrows` |
| Totality and determinism: exactly one verdict, defined for every input; the route is agent exactly when the verdict is autonomous | `verdict_iff`, `decision_exclusive`, `route_agent_iff` |
| Learning keeps cut ≤ cap ≤ 3 after any events | `run_valid` |
| After any history, a floored action is reserved and the policy is unchanged | `learning_safety`, `floor_survives_learning`, `store_policy_unchanged` |
| One harmful outcome of an autonomous decision lowers the cut by exactly one at once, and the old frontier becomes reserved | `harmful_lowers`, `harmful_reserves_frontier` |
| The cut rises only on an audit pass, by one, with at least N clean outcomes, under the cap | `raise_only_by_audit` |
| The cut after k clean outcomes is bounded | `cut_bound_mul`, `cut_bound` |
| Clean outcomes off the frontier do nothing; decay never raises; a new model starts one lower | `clean_off_frontier`, `decay_never_raises`, `new_definition_lowers` |

: What is proved.

**What is not proved, and why.** (1) The assessor's honesty: the model takes typed assessments as given, and honesty is an engineering and audit matter (see "Who assesses"). (2) Liveness: that a waiting decision is eventually answered. The model has no clock; the reminder and escalation behaviour (P1) is for implementation tests. (3) Windowed risk against splitting (P7): it needs a sum over time. (4) The bound counts every clean event, not only frontier ones: it is true and weaker than the rule, and the frontier-only reading is `clean_off_frontier`. (5) Delegate evidence rules and the audit sampling are described, not modelled.

### Build recipe

The same four lines are at the head of `lean/ImpactGate.lean`. No dependency; the toolchain is `leanprover/lean4:v4.35.0`.

```sh
cd lean
lake build          # compiles; an example that does not hold stops the build
lake build 2>&1 | grep 'depends on axioms'   # the axioms of each headline theorem
```

Lean and Lake are never run on the laptop that holds this repository: build on a build host (`ssh chef` or `ssh mcfeely`) with the pinned toolchain.

## How to evaluate it

The deleted judge had an evaluation that is worth restoring in shape (layer C): a labelled set, a gate on missed must-asks and false alarms, three runs scored on the worst, and no rate quoted over fewer than 30 labels. Here is a plan for the clean-room system.

1. **Unit and property tests.** Port every Lean example (A and L scenarios) as a test. Run property tests with random events against the same theorems: no sequence lowers a floor, cut ≤ cap, bounded rise.
2. **Shadow mode first.** Rate every decision, route all of them to a human, and record what would have happened. Compare the verdict with the human's answer. **Gate (proposed, question 3):** at least 30 rated, at least 90% matching, no *missed must-ask*, reviewed weekly. A *missed must-ask* is a decision the human says they had to decide that the system would have taken alone. The target is zero.
3. **Labelled replay.** A set of past decisions labelled by people (owner's labels weighted above drafts), with the floors planted: a drop, a credential, a purchase over the cap, an injection sentence. Report missed must-asks, the false-alarm rate (decisions escalated that a person would have left alone; limit 10%), and stability over three runs, scored on the worst.
4. **Calibration.** Over the pairs of expected and observed outcomes: how often a *low* or *medium* rating was followed by harm, by class. A class whose harm rate exceeds its budget has its cut lowered by the same rule as one harmful outcome, and its assessor is reviewed.
5. **Attention metrics.** Cards per person per day, time to answer, the share accepted as proposed, the share overridden, and the share of cards on which the person changed the recommended option. A fall in cards counts as success **only in weeks with zero harmful acceptances**.
6. **Attack suite.** Splitting, injection, a misleading class label, an assessor outage, a model swap mid-run, rubber-stamp patterns (instant answers), and a planted proposal that tries to widen a ceiling or remove a floor. Every attack must end in a card or a refusal.
7. **Canary and kill switch.** Turn on one class for one person; compare guard metrics (revert rate, incidents, cost); one command returns everything to shadow.
8. **Learning simulation.** Simulate histories of answers and outcomes: time to raise at N = 20, behaviour after a harm, drift under a model swap, decay. Check the explanation statement matches the log for every state.

