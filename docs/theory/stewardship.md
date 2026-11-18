# A theory of stewardship

Status: prose theory, 2026-11-18. It is the first item of the order of work in decision 0059 (`docs/decisions/0059-a-theory-of-stewardship.md`, status *proposed*). Nothing in this document is code, and nothing in it is enforced by a gate.

**What exists and what does not, at the commit this was written on.** The modules `LungSpec.Strategy`, `LungSpec.Schedule` and `LungSpec.Flow` do not exist yet. Neither does the library `vbm-strategy`. What exists, proved and unwired, is the machinery the theory leans on: `LungSpec.Scoreboard` (floors, banking, resets, progress), `LungSpec.Health` (status, progress, the order of goals), `LungSpec.Backlog` (a typed backlog, readiness, disjoint selection), `LungSpec.Pace` (when to feed the queue), `LungSpec.Charter` (a project's goals, budget and autonomy) and `LungSpec.StewardPlan` (the steward's whole decision as one function). Section 5 says, claim by claim, which of the theory is in that list and which is not. Where this document says "the library will prove", that is a plan, not a fact.

The document is written for an engineer who has to decide whether to trust it. It therefore says what each principle rests on, and where the support is weak it says so.

## 1. Why a theory

A scorecard is a set of numbers. A steward who has only numbers can say how things stand. It cannot say what to do next, why a number matters, whether the plan to move it is sound, or when the plan will finish. This project's own record shows four ways of going wrong without a model behind the numbers.

**The queue idles.** Decision 0053 records it: "On 2026-11-18 the fleet was idle for an hour with a backlog of known work." The rule that should have prevented it lived in a conversation between the owner and an agent, so when the conversation stopped the fleet drained and waited. `LungSpec.Pace` is the rule written down as code (its header repeats the incident), and `decide_idle_with_work` proves that spare capacity plus a ready backlog never gives "quiet". The remedy was a rule. What was missing earlier was the idea that "idle capacity while ready work exists" is a quantity to watch. Decision 0053 now lists it as a measure with target zero. The telemetry audit (`docs/studies/telemetry-audit/README.md`, section 4) says that nothing typed computes it today: the host side is prose lines with no timestamp.

**A failure nobody sees.** `spec/LungSpec/BlockDigest.lean` records that on 2026-11-17 seventeen of 53 pool outcomes in a day were `blocked`, "most of them good changes refused for reasons they did not cause, and nobody saw them unless a person read the outcomes". The numbers were in the queue. No goal named them and no measure read them. The telemetry audit shows how thin the instrument still was afterwards. A reader skipped any outcome whose number was `null` (finding N1), and items that exhausted their retries left no outcome at all (N2). So the block rate by kind was wrong in two silent ways. A measure with no stated purpose has nobody whose job is to doubt it.

**A scorecard that drifts, or never looks at the right thing.** Decision 0058 says the deciding-glue ratchet "drove the campaign that took deciding glue from 17,789 to 0". Lung's own roadmap (`docs/roadmap-to-vbm.md`, sections 3 and 4) records what the campaign started from: the closure gate "was never pointed at the new binaries, so no floor, ratchet or debt file protects them. They could have grown worse unobserved", and "before this page nobody had run it on anything but `lung-agent`". Decision 0058 adds two more lessons that cost something: a stale build once had its numbers banked as the floor, and a specified share can wobble while the deciding mass falls. The share is a proxy for "decisions live in the spec", and a proxy can move the wrong way while the thing it stands for improves. The draft `docs/scorecard.md` shows the same state today. It has 43 metric rows and 9 goals, and five of the rows are unmeasured. Its own question list says that no target is stated anywhere in the repository. A table like that can tell a steward that `lung-agent` is one hundredth of a point under its floor. It cannot tell the steward whether that matters more than the five unmeasured rows.

**A plan nobody can check.** The roadmap's section 9 says that the cause of slow parallel landing "was misdiagnosed for a week": the first explanation was CPU contention, and the measurement found repeated validation (two concurrent Tier 1 runs took 222 s and 223 s against 196 s alone). The plan had rested on an assumption nobody had written down as an assumption. The roadmap's own estimate ("three to four weeks of work from here") is one number with no range and no stated basis. On 2026-11-18 the pool slice of one host was killed by the memory manager twice in one morning (`docs/limits.md`, "Claim reserve"). Claims admitted in the same minute each saw an empty slice and all peaked together. The binding constraint was a host's memory, not its processors, and nothing in the plan said so until it was hit.

The theory below is the smallest model that would have made each of these visible beforehand. A goal with no measure is a typed finding, not a gap nobody notices. A measure that serves no goal has no reason to exist. A constraint is named, with the capacity to measure it. A plan is data that code can decode and refuse. A forecast is an interval with its basis stated.

## 2. The model

A project is a system that pursues goals under constraints with limited capacity. Its steward chooses what work to do, in what order, and checks whether it is working. The model is five kinds of data. Decision 0059 leaves the file layout open (one file or a directory), so the examples below are tables, not a format. The weights, estimates and numbers in them are illustrations unless the text says where they are from.

### 2.1 Goals

A goal is a node of a tree. It has a weight (how much the owner values it, relative to its siblings) and a horizon (when it should be met). A goal may be refined into sub-goals. Weights and horizons are the owner's mutable data (the charter, decision 0055). They are never a default of ours.

*Example.* The fleet's goals, using the project's own wording where the repository states it (`docs/scorecard.md` for G2, G3, G7; decision 0053 for F1):

| goal | stated in | weight (invented) |
|---|---|---|
| F1. The fleet is not idle while ready work exists | decision 0053, "Measures" | 8 |
| F2. Work lands without refusals the change did not cause | `BlockDigest.lean` header | 6 |
| F3. Landing a change is cheap in money and wall time | decision 0053, "Measures" | 3 |
| F4. Decisions live in the spec; the code outside only moves bytes | scorecard G2, G3 | 5 |

### 2.2 Measures, with kinds

A measure is a metric that serves one or more goals, with a direction (higher or lower is better) and a kind.

* An **outcome** is what the goal is actually about. It lags: it is slow to move and slow to read.
* A **leading** indicator is cheap and early. It is believed to predict the outcome.
* A **guard** is a counter-metric. It watches what a proxy could be bought at the expense of.

*Example, for F2.*

| measure | kind | direction | why it is this kind |
|---|---|---|---|
| block rate in permille of outcomes (`LungSpec.Metrics.blockRate`) | outcome | lower | it is what "work lands" means, counted per outcome |
| infrastructure-kind blocks per day (a typed kind of the outcome body) | leading | lower | a rise shows before the rate does; cheap to count |
| binaries below their floor (`scripts/scoreboard.sh --check`) | guard | lower | the block rate could be driven down by landing worse work |

A measure with no goal is an orphan (principle 1 forbids it). A goal with no outcome measure is uncovered, and defining one is the steward's first job.

### 2.3 Constraints

* **Guardrails** are hard. A gate enforces them: the forbidden constructs, the floors checked by `scoreboard.sh --check`, Tier 1.
* **Budgets** are money and time. In the charter a budget is a period and an amount in pico-dollars, and `Charter.mayFeed` refuses to feed when there is none or it is used up (`mayFeed_closed_without_budget`).
* **Capacity** is what the fleet can do at once. It is measured from history and from the machines, never assumed. `Pace.Facts.freeSlots` "is the machines' own headroom". The host profiles and `claim_reserve_gb` are where it comes from (`docs/limits.md`).

### 2.4 Work

An item of work has a cost as an interval (low, high), the contribution it is expected to make to a goal, dependencies, and a reversibility class. The dependencies form a directed acyclic graph. `LungSpec.Backlog` already carries ids, `deps`, `priority`, `files` and `done_when`, and it refuses duplicates, unknown dependencies and cycles. It has no cost interval, contribution or reversibility field yet.

*Example.* Three entries of the telemetry plan, in the units the audit itself uses (the audit counts sizes in pool items):

| item (id in `docs/backlog/10-mesh-telemetry.json`) | cost, pool items (audit, section 5) | serves | depends on | reversible? |
|---|---|---|---|---|
| `mt-tel-claim-times` (audit item 2: the claim's times reach the outcome) | 2 to 2 | F1, F3 | none | yes: an added field old readers ignore |
| `mt-tel-tick-event-wire` (item 6: wire the tick event) | 1 to 1 | F1 | `mt-tel-claim-times` | yes: a new log line |
| `mt-tel-alerts` (item 10: `LungSpec.Alerts`) | 1 to 2 | F1 | `mt-tel-tick-event-wire`, `mt-tel-run-events` | yes |

The cost of an item is an interval because no one knows it in advance. The audit itself writes "1 to 2 items" for some. Section 4 uses these intervals.

### 2.5 Assumptions and open questions

Both are records, each with an owner and what would settle it. They are first-class data and not comments. Decision 0059 calls this the `[not stated]` discipline of the Loamis archaeology made structural.

*Examples.*

| kind | text | owner | settled by |
|---|---|---|---|
| assumption | An item of the telemetry plan costs about what an earlier item of the same kind cost. | steward | compare with the recorded outcomes after the first three have landed |
| assumption | Landing is the bottleneck, not worker time (roadmap section 9: "repeated validation is the main waste"). | steward | the phase timing that roadmap section 9 lists as open |
| open question | What is the target of each binary's specified share? | owner | the owner; `docs/scorecard.md` lists it as unanswered |

## 3. The principles

There are twelve. Each is given as: the statement, the result behind it, the module that proves or will prove it, and what it makes the steward do. "Result" means a result in the literature or an elementary fact. Where there is no such result, the entry says so and does not borrow authority.

### 3.1 Goals first, and nothing orphaned

**Statement.** Every metric serves a goal and every goal has a measure. A goal with no measure is the steward's first priority: define one.

**The result.** Basili and Weiss, "A methodology for collecting valid software engineering data" (IEEE Transactions on Software Engineering, 1984), put forward what became the goal-question-metric method. Measures are derived from goals through questions, and not chosen because they are easy to collect. In plain words: a number that answers no question about a goal gets collected, argued over and improved without making anything better. The consequence for the theory is a checkable property: the relation "metric serves goal" has no metric without a goal and no goal without a metric. A relation like that can be checked by a function. That is a fact about a finite relation and needs no authority.

**Module.** `LungSpec.Strategy` (planned): `derive` and a coverage theorem. A goal with no measure is returned as a typed finding. Today only the fail-closed half exists: a floor with no reading is `unmeasured`, never held (`Health.status_unmeasured_fails_closed`, `Scoreboard.check_unmeasured_fails`).

**The steward does.** On every wake it asks first which goals have no outcome measure. For each it files an item whose result is a measure with a provider (for F1 in section 4 that is the idle-capacity measure, which nothing computes today).

### 3.2 Ratchet what you have; target what you want

**Statement.** A floor is the repository's memory and only moves toward better. A target is the owner's intent and can change at any time (decision 0058).

**The result.** No result from outside is needed. A ratchet is a monotone update: banking never makes a floor worse, banking twice equals banking once, and loosening needs a recorded act. These are the properties `LungSpec.Scoreboard` proves.

**Module.** `LungSpec.Scoreboard`, which exists: `bank_never_worse`, `bank_monotone`, `bank_idempotent`, `reset_requires_reason`, `check_unmeasured_fails`, `progress_monotone_in_now`. Not proved there, and it cannot be: that the reading is true. A stale build once had its numbers banked as the floor (decision 0058). The rule "bank only after a fresh build" lives in procedure.

**The steward does.** It banks an improved floor after a fresh build and never by hand. It proposes a change of target to the owner and never edits one (`StewardPlan.plan_proposes_not_edits`). When a floor looks wrong it asks for a recorded reset, with a reason and an author.

### 3.3 Order by value density

**Statement.** Among work that can run in any order, run it by weight over cost, highest first.

**The result.** Smith, "Various optimizers for single-stage production" (Naval Research Logistics Quarterly, 1956). On one machine, with jobs that have weights and processing times, sequencing by non-increasing weight over processing time minimises the weighted sum of completion times. The argument is an exchange. Take two adjacent jobs i then j, with weights w and times p. Putting i first rather than j first changes the weighted sum by w_j·p_i − w_i·p_j (the other jobs are unaffected). That is not positive exactly when w_i/p_i ≥ w_j/p_j, so i should go first exactly then. Any order that has an adjacent pair out of density order can be improved, so an optimal order is a density order. Reinertsen's "The Principles of Product Development Flow" (2009) gives the same rule for product work: the weight is the cost of delay per unit time, and the rule is cost of delay divided by duration.

The result is narrower than the principle in three ways, and the theory says so. First, it is for **one machine**. The fleet has several, and density order is then a good heuristic, not an optimum [verify citation: approximation guarantees for the multi-machine weighted case exist; I am not certain of the reference]. Second, with **dependencies** the problem is hard in general [verify citation], so the theory applies the rule to the ready items only. That ignores what an item unlocks (see section 4: the item at the head of the critical chain ranks below another). Third, the weight and the cost are **estimates**, and the rule uses the midpoint of the interval.

**Module.** `LungSpec.Schedule` (planned): the exchange argument, over a list of jobs. Today the order is `Backlog.select`, which sorts by `(priority, id)`, with a lower priority number first. The priority is a number a person gave, so density is a way to *set* it, and no code computes it yet. `Health.order` orders goals by the owner's priority and then by remaining distance. It is not density order either.

**The steward does.** It ranks the ready items by weight over cost midpoint and submits them in that order, subject to disjoint file keys and free capacity. It states the rank beside the item so the owner can disagree with a weight and not with an opaque order.

### 3.4 The critical path bounds the timeline

**Statement.** On m machines the finish time is at least the longer of the longest dependency chain and the total work divided by m. A greedy list schedule is within the total work over m plus (1 − 1/m) times the longest chain. When the chain binds, more capacity buys nothing, and the steward's job is to restructure the work so that it is independent. When the work binds, keep the machines full.

**The result.** Graham, "Bounds for certain multiprocessing anomalies" (Bell System Technical Journal, 1966). The lower bound is elementary. No schedule finishes before a chain does, because its members run one after the other, and m machines cannot do more than m units of work per unit time. Graham's analysis of **list scheduling** (take any list of the jobs and, whenever a machine is free, start the first job on the list whose predecessors are done) gives the upper bound: the finish time of a list schedule is at most W/m + (1 − 1/m)·L, where W is the total work and L the longest chain. Informally, in a greedy schedule, each moment is either a moment when every machine is busy (the total of those is at most W/m) or one when some machine idles and a job of the longest unfinished chain is running, so these moments fit inside L. The paper's other results, which give it its title, are that making jobs shorter, adding machines or dropping dependencies can make a list schedule longer. The bound still holds. A forecast has to use the bound and not a belief that cheaper means sooner.

Two limits. The bound assumes dependencies are the only conflict between jobs. Items that cannot run together because they edit the same file (decision 0047: the queue serialises items that share a key) are a second kind of constraint, and this bound does not cover them (section 7). In section 4 they are expressed as dependencies by hand. And the bound is for known job lengths. With intervals the theory computes the bound at each end and says so.

**Module.** `LungSpec.Schedule` (planned): the lower bound, and the list-scheduling bound (decision 0059 calls the latter "hard: a chain of small lemmas"). Nothing of it exists today. `Backlog.select_disjoint` proves the key conflict is respected when picking. It does not bound a timeline.

**The steward does.** It computes the longest chain and the total work, and compares them. If the chain is longer than the work divided by the free machines, it does not ask for more hosts. It looks at the reasons items depend on one another, and splits or reorders. Decision 0047 is this move, made on file keys ("factor for disjointness": remove the aggregates that every change edits so that changes stop depending on each other).

### 3.5 Flow obeys Little's law

**Statement.** The average work in the system equals the throughput times the average time in the system. A queue deeper than the fleet's capacity adds waiting and no output. Feed to capacity and not beyond.

**The result.** Little, "A proof for the queuing formula: L = λW" (Operations Research, 1961). For a stable system the long-run average number of items inside equals the long-run average arrival rate times the long-run average time an item spends inside, with no assumption about the arrival or service distributions. For a finite trace the same statement is an identity: the area under the count of items present, over time, is the sum of the times each item spent present. That identity is the version a proof library can state exactly. Reinertsen's book applies it to queues of development work, arguing that large queues raise cycle time without raising the rate of completion.

**Module.** `LungSpec.Flow` (planned): the identity on a finite trace. The rule it justifies exists: `LungSpec.Pace.decide` feeds the smaller of the spare capacity and the ready backlog and no more (`decide_feed_bounded`), and is quiet when the queue already fills the free slots (`decide_quiet_when_full`). Pace was written from the incident, and the theorem explains why it is the right rule. Pace does not depend on it.

**The steward does.** It reads queue depth and cycle time from typed outcomes and checks that depth is not above what the machines can take. It does not enlarge the queue to make the fleet look busy. It reads a rising enqueue-to-claim latency (`Metrics.latencyOf`, once its inputs exist) as a sign of an over-deep queue.

### 3.6 Find the bottleneck and subordinate to it

**Statement.** The binding constraint is what the steward measures and protects. Improving anything else is waste until the binding constraint moves.

**The result.** Goldratt (with Jeff Cox), "The Goal" (1984), the theory of constraints: a system's output is set by its scarcest resource, so work belongs where that resource is, and effort spent elsewhere does not raise output. The elementary fact behind it is that in a serial pipeline the throughput cannot exceed the capacity of its slowest stage. That fact needs no book. The *method* (find it, exploit it, subordinate everything else to it, elevate it, repeat) is Goldratt's, and it is a discipline and not a theorem.

**Module.** No module proves the method. `LungSpec.Flow` (planned) would hold the elementary bound and the measurement of where work waits. `LungSpec.Strategy` (planned) would carry a flag on a row that is on the bottleneck. For this project the record names candidates: the memory of a host for admission (`docs/limits.md`, "Claim reserve", the incident of 2026-11-18), validation for landing (roadmap section 9), and the owner's attention for decisions (decision 0059).

**The steward does.** It names the constraint it believes is binding and writes the evidence. It spends effort on that constraint first, and it notes that its own wake is cheap and the owner's attention is not.

### 3.7 Reversible decisions alone, irreversible ones asked; buy information before an expensive, uncertain, hard-to-reverse choice

**Statement.** A steward acts alone on what it can undo, and stops to ask on what it cannot. Where a choice is expensive, uncertain and hard to reverse, it first pays for information.

**The result.** For the asking half there is no theorem. It is the escalation rule of AGENTS.md ("Only an irreversible or high-consequence matter goes up") and decision 0053 duty 12. For the information half, the standard result is the value of information in decision theory, Howard, "Information value theory" (IEEE Transactions on Systems Science and Cybernetics, 1966) [verify citation]: the most a piece of information is worth is the expected improvement in the decision it could change, so it is worth buying only when its price is below that and it can change the decision. The theory states this as a guide and not as a formula, because the probabilities are not known (section 5).

**Module.** `LungSpec.Charter` (exists): `needsOwner_always_ask`, `needsOwner_alone`, `mayFeed_closed_without_budget`. A `reversibility` field on a work item is planned in `LungSpec.Strategy`. A study (a docs-only item whose output is a finding) is the instrument; the telemetry audit is one.

**The steward does.** It marks each item reversible or not. It acts on the reversible ones and sends the owner one line on the others. Before a large, uncertain item it files a study, if one could change what it would build.

### 3.8 Forecasts are intervals from history, never a date

**Statement.** A forecast is a function of the remaining work, the dependency structure and the observed distribution of cycle times. With nothing remaining it is now. With more work it is never earlier.

**The result.** Two parts, of unequal strength. The structural part is elementary and is provable: the forecast is monotone in the remaining work, and it is zero when nothing remains. The dependency part is Graham's bounds (principle 3.4). The statistical part is that past cycle times predict future ones. That is a claim about the world and not a theorem, and the theory does not pretend otherwise: the library bounds what the function does with the history it is given, and it cannot tell whether the future resembles it. With few data points the interval is wide, and the forecast says how many points it had.

**Module.** `LungSpec.Flow` (planned): the monotonicity of the forecast. Nothing of it exists. The only schedule number in the repository today is the roadmap's "three to four weeks", which has no interval and no basis.

**The steward does.** It reports "between X and Y, from N recorded items", never a date. When it has no history it says so and uses stated numbers, labelled as such, as section 4 does.

### 3.9 A metric is a proxy: guard it

**Statement.** Pair each proxy with a counter-metric, keep at least one outcome per goal, and review proxies on a cadence the charter sets.

**The result.** Goodhart's law as usually stated: when a measure becomes a target, it stops being a good measure. The wording usually quoted is Marilyn Strathern's of 1997, a paraphrase of Charles Goodhart's observation about monetary policy from the 1970s [verify citation for both]. It is an observation and not a theorem. It does explain a known mechanism: a proxy and its goal are correlated over the cases where nobody was optimising the proxy, and optimisation moves the system to cases where they are not. This project has met it. Decision 0058 notes that a specified share "can wobble while the deciding mass falls". A share rises if verified mass is added that nothing runs, so the draft scorecard carries a guard beside it (`proof-ledger-theorems-not-reached`: 102 of 278 cited theorems are about code the entry points never run). An agent that is graded on a number can reach it by the cheapest means, so the check that judges the agent must not be one the agent can switch off. That is why AGENTS.md protects the gate and its runner and nothing else.

**Module.** `LungSpec.Strategy` (planned): each proxy has a guard, each goal an outcome, and a finding is returned for any that lack one. Today `docs/scorecard.md` does it by hand.

**The steward does.** When it proposes or accepts a measure it names what it could be bought at the expense of. When a number improves suspiciously fast it looks at its guard before it reports.

### 3.10 Uncertainty is recorded, not hidden

**Statement.** Assumptions and open questions are data with an owner and with what would settle them. A plan fails its gate if one has none.

**The result.** None from outside, and none is claimed. It is a practice: an assumption with an owner and a test can be tested, one without cannot. The roadmap's week of misdiagnosis (section 1) is the cost of an assumption nobody had written down. The telemetry audit shows the practice in use: section 7 lists "Doubts, to check before relying on this" and section 8 lists what it did not read.

**Module.** `LungSpec.Strategy` (planned): a decoder that refuses an assumption or a question with no owner.

**The steward does.** It writes down what it assumed when it made the plan, and puts the questions only the owner can answer in the report (as `docs/scorecard.md` does under "Questions for the owner").

### 3.11 The plan is checked like code

**Statement.** The backlog and the strategy are data that Tier 1 decodes. Cycles, unknown dependencies and uncovered goals fail it. The scorecard is computed, not typed.

**The result.** This is an engineering fact about decoders, and it holds in `LungSpec.Backlog` today: `decode_refuses_duplicate`, `decode_refuses_unknown_dep` and `decode_refuses_cycle` (with `cycleId_none_iff`, which proves the fuel-based cycle check finds a cycle exactly when one exists), then `ready_sound`, `ready_complete`, `select_disjoint`, `select_bounded`. A plan that cannot be decoded cannot be followed, so its error appears at once and not three weeks in.

**Module.** `LungSpec.Backlog` (exists); `LungSpec.Strategy` (planned) for goals, measures and coverage. Nothing yet runs the backlog decoder in Tier 1: it is unwired.

**The steward does.** It keeps the backlog as typed data, treats a refusal as a bug in its plan, and never works from a plan that does not decode.

### 3.12 Report to decisions

**Statement.** Scoreboard first, then what changed, then what needs a decision, each with a recommendation and the cost of the alternatives.

**The result.** None. It is a rule about communication, and it is not a theorem. It follows from the owner's attention being the scarcest resource in the system (3.6), so a report should be cheap to act on. It matches decision 0053 duty 10 and the roadmap's rules ("A report to the owner leads with the scoreboard, then what changed").

**Module.** None yet. `mt-steward-report` is an entry of the backlog for a `LungSpec.StewardReport`; it has not landed.

**The steward does.** It sends the report when something changed and not otherwise. Each decision it asks for comes with a recommendation.

## 4. The derived scorecard

The scorecard is not typed. `derive(strategy, history, capacity)` computes it, and it has these columns, which the mechanical scoreboard (floors and a check) does not have:

| column | what it says | principle |
|---|---|---|
| metric | the name and direction | 2 |
| serves | the goal(s) | 1 |
| kind | outcome, leading or guard | 1, 9 |
| floor | from history; the repository's | 2 |
| target | the owner's; blank until set | 2 |
| progress | the distance from floor to target, if both exist | 2 |
| rank | the steward's order for the work that moves it | 3 |
| flag | on the critical chain, or at the bottleneck | 4, 6 |
| forecast | an interval for reaching the target | 8 |

The worked example below is derived by hand for this project's fleet. The weights are invented, because the owner has not set any (`docs/scorecard.md`: "None is stated in the repository"). The floors are copied from `scripts/scoreboard-baseline.txt` at this commit. The cost intervals are the sizes in the telemetry audit's plan (section 5 of it) and the dependencies are those of `docs/backlog/10-mesh-telemetry.json`. I could not read the pool's recorded outcomes from where this was written (no queue database was reachable), so the forecast uses stated numbers and says so.

### 4.1 Goals and measures

| goal (weight, invented) | measure | kind | floor | target |
|---|---|---|---|---|
| F1 idle fleet (8) | idle capacity with a ready backlog, hours (decision 0053's measure) | outcome | none: unmeasured (audit section 4: nothing typed computes it), so it fails closed | blank (0053 names "target zero") |
| F1 | ticks that ended idle or skipped while a backlog entry was ready, per day | leading | none: unmeasured (needs the tick event wired) | blank |
| F2 refusals (6) | block rate, permille (`Metrics.blockRate`) | outcome | none: unmeasured (`docs/scorecard.md`) | blank |
| F2 | binaries below their floor | guard | 0 by the ratchet | blank |
| F3 cheap landing (3) | cost per landing, pico-dollars (`Metrics.perLanding`) | outcome | none: unmeasured | blank |
| F3 | cache hit permille (`Metrics.cacheHit`) | leading | none: unmeasured | blank |
| F3 | block rate | guard | as above | blank |
| F4 verified (5) | deciding glue nodes, all binaries | outcome | 0 in all seven (`scripts/scoreboard-baseline.txt`) | blank |
| F4 | specified share per binary, hundredths of a percent | leading | 8038, 8279, 7629, 6174, 6424, 7480, 9004 | blank |
| F4 | theorems not reached by an entry point (`proof-ledger-theorems-not-reached`) | guard | 102 of 278 when drafted | blank |

Coverage findings, which the derivation returns before anything else: F1, F2 and F3 each have an outcome measure with no floor, because nothing measures it. That is principle 1 applying: defining those measures is the first priority, and the worked order below follows from it. F4 is covered and its outcome is already at the floor of zero. No target is set for any row, so no progress and no forecast to a target can be computed. The derivation says "no target", not 0 percent and not 100.

### 4.2 The work, ranked

Costs are in pool items (the audit's sizes: low to high). The value is the owner's expected contribution to the goals it serves, again invented here (a weight times a share of the goal). Density is value over the midpoint of the cost.

| id | serves | value | cost (low to high) | midpoint | density | needs |
|---|---|---|---|---|---|---|
| A `mt-tel-claim-times` | F1, F3 | 5 | 2 to 2 | 2.0 | 2.50 | none |
| B `mt-tel-tokens-exact` | F3 | 3 | 1 to 1 | 1.0 | 3.00 | none |
| C `mt-tel-tick-event-wire` | F1 | 6 | 1 to 1 | 1.0 | 6.00 | A |
| D `mt-tel-run-events` | F2 | 4 | 1 to 2 | 1.5 | 2.67 | C |
| E `mt-tel-alerts` | F1 | 9 | 1 to 2 | 1.5 | 6.00 | C, D |
| F `mt-tel-scoreboard-series` | F4 | 4 | 2 to 2 | 2.0 | 2.00 | none |
| G `mt-tel-route-outcome` | F3 | 2 | 2 to 2 | 2.0 | 1.00 | B |

The dependencies are the backlog file's own. They encode key conflicts as well as logical order: C and A both edit `impl/Lung/DispatchTick.lean`, and D and C both edit `impl/Lung/ServeMain.lean`.

**Rank by Smith's rule over the ready items.** Ready now: A, B, F. In density order B (3.00), A (2.50), F (2.00). Following the rule step by step on one machine, taking the highest density among what is ready each time, the order is B, A, C (6.00 as soon as A is done), D (2.67, ahead of F's 2.00), E (6.00, ready as soon as D is done), F, G.

**What the rule misses, and the critical path.** A ranks below B, but A heads the longest chain: A, C, D, E. Its length is 2 + 1 + 1 + 1 = 5 pool items at the low ends and 2 + 1 + 2 + 2 = 7 at the high ends, and the highest-valued item (E, value 9) is at the end of it. On one machine the rule's order is fine. With two or more machines the steward should start A and B together, because B's density does not change the finish time and A's chain does. Rank is a recommendation from the rule, and the critical-path flag (A, C, D, E) is a second column because the rule ignores what an item unlocks (principle 3.3, limits of the result).

### 4.3 The forecast, as an interval

Total work is 10 pool items at the low ends (2+1+1+1+1+2+2) and 12 at the high ends (2+1+1+2+2+2+2). The longest chain is 5 to 7. For m machines running at once, the lower bound uses the low estimates and the upper bound is Graham's bound at the high estimates, W/m + (1 − 1/m)·L:

| m | lower bound: max(chain, work/m) | upper bound: W/m + (1 − 1/m)·L |
|---|---|---|
| 1 | 10 | 12 |
| 2 | 5 | 6 + 3.5 = 9.5 |
| 3 | 5 | 4 + 4.67 = 8.67 |
| 4 | 5 | 3 + 5.25 = 8.25 |

Reading the table. The whole telemetry list takes 10 to 12 item-lengths on one machine. From two machines on the lower bound stops falling (it is the chain, 5), and the upper bound falls by less than one item-length per added machine, and by less each time. So from two machines on the chain binds, and the steward should not ask for more hosts for this list. If it wants this list to end sooner it should shorten the chain A, C, D, E. The numbers say how: C and D share a file, and so do A and C, and these are the dependencies that make the chain.

Two different units remain unconverted, and I did not convert them. An *item-length* is one pool item's cycle from claim to landing, and its duration was not available to me. What is stated in the repository is the landing part alone: validation costs 283 to 452 s on a quiet host and 419 to 1091 s in the pool (roadmap section 9). So the chain of 5 items takes at least 5 × 283 s, about 24 minutes, for validation alone, and the worker's own time comes on top. The money is stated in one place only: decision 0058 gives about $0.25 to $0.52 per item for the draft-scorecard items, which are a different kind of work. Applying that to 10 to 12 items gives about $2.50 to $6.24, with a caution that the items here are larger. When the pool's outcomes can be read, the interval should be replaced by the observed distribution of `wallS` and `spentPico` of landed outcomes of the same class. That is principle 3.8.

## 5. Proved, and merely stated

"Proved in lung" means a theorem of that name exists in the module now (I checked each name with `grep`). "Planned" means the theory says it will be proved and no module exists. "Stated" means the theory asserts it and a proof is not the right kind of support.

| claim | status | where |
|---|---|---|
| A floor never gets worse by banking; banking twice is banking once; loosening needs a recorded reason | proved in lung | `Scoreboard.bank_never_worse`, `bank_idempotent`, `reset_requires_reason` |
| An unmeasured metric fails closed | proved in lung | `Scoreboard.check_unmeasured_fails`, `Health.status_unmeasured_fails_closed` |
| The order of goals respects the owner's priority and does not depend on input order | proved in lung | `Health.order_respects_priority`, `order_deterministic` |
| The backlog refuses duplicates, unknown dependencies and cycles; the cycle check is exact | proved in lung | `Backlog.decode_refuses_duplicate`, `decode_refuses_unknown_dep`, `decode_refuses_cycle`, `cycleId_none_iff` |
| What a steward submits is ready, disjoint on file keys and bounded by capacity | proved in lung | `Backlog.ready_sound`, `select_disjoint`, `select_bounded`, `StewardPlan.plan_submits_only_ready`, `plan_submits_disjoint` |
| Spare capacity plus a ready backlog never leaves the fleet quiet; a full queue is never fed | proved in lung | `Pace.decide_idle_with_work`, `decide_quiet_when_full`, `decide_feed_bounded` |
| No submission when over budget, on a regression, or on an open circuit; a goal change is a proposal | proved in lung | `StewardPlan.plan_never_submits_over_budget`, `plan_never_submits_when_regressed`, `plan_never_submits_on_open_circuit`, `plan_proposes_not_edits` |
| Irreversible actions always need the owner | proved in lung | `Charter.needsOwner_always_ask` |
| Every goal with a measure is covered; the derived scorecard has no orphan metric; a new goal never removes a row | planned | `LungSpec.Strategy` |
| Smith's rule is optimal for the weighted completion time on one machine | planned (exchange argument) | `LungSpec.Schedule` |
| Finish time is at least the longer of the chain and work over m | planned | `LungSpec.Schedule` |
| A list schedule finishes within W/m + (1 − 1/m)·L | planned; decision 0059 calls it hard | `LungSpec.Schedule` |
| Little's law on a finite trace | planned (an identity) | `LungSpec.Flow` |
| The forecast is monotone in the remaining work and is now when nothing remains | planned | `LungSpec.Flow` |
| Density order is good with several machines and with dependencies | stated; the single-machine proof does not extend, and the theory does not claim it | section 3.3 |
| Cycle times from history predict the future | stated: a claim about the world | principle 3.8 |
| The weights are right | stated: they are the owner's | principle 3.3 |
| Buying information beats acting without it | stated: a guide, not a formula | principle 3.7 |
| A metric stays a good proxy once it is a target | stated as a risk (Goodhart), not as a theorem | principle 3.9 |
| The reading a provider gives is true | stated; not provable by the library, and it has already failed (a stale build banked as a floor, decision 0058) | principle 3.2 |

## 6. The steward's wake, as a checklist

On every wake, in this order. The order puts first what can make the later answers meaningless: an unmeasured goal, then a regression, then the constraint that binds.

1. **Which goals have no outcome measure, and which metrics serve no goal?** Define the missing measure before anything else. Principles 1 and 10 (and 9 for the guards). Today the part that is code is the fail-closed reading of an unmeasured floor. The coverage check itself is planned.
2. **What regressed?** A floor passed, an unmeasured metric, a stalled one, an open circuit. A regression stops feeding this round and goes to the owner. Principles 2 and 9. This is code today: `Health.status`, `Pace.circuit`, and the first rule of `StewardPlan`.
3. **Where is the bottleneck?** Name the binding constraint (host memory, validation, the owner's attention) and say what shows it. Principles 6, 4 and 5. Not code today.
4. **What is the ready work, in order?** The items whose dependencies have landed and whose file keys are free, ranked by value over cost, with the critical chain marked. Principles 3, 4 and 11. Readiness and disjoint selection are code (`Backlog.ready`, `select`). The density rank and the chain flag are not.
5. **How much can be fed?** Up to the free capacity not already queued and no further. Principle 5. Code today: `Pace.decide`.
6. **When will it end?** An interval, from history, with its basis. Principles 8 and 4. Not code today.
7. **What needs the owner?** Irreversible actions, spending past the budget, goal changes, targets, weights, open questions. Report scoreboard first, each ask with a recommendation. Principles 7, 10 and 12. Partly code (`Charter.needsOwner_always_ask`, `plan_proposes_not_edits`).

`StewardPlan` today implements steps 2, 4 (readiness and disjointness only), 5 and a part of 7. Steps 1, 3 and 6 and the rank in step 4 are what the planned modules add.

## 7. Open problems

These are what the theory does not cover. They are not objections to it. They are places where a reader should not take its answers as settled.

* **A measure of value.** Everything in principle 3.3 rests on a weight, and the theory has no account of where weights come from. The owner sets them. A weight on a goal and a "contribution" of an item to that goal are two numbers, and their product is a guess in every example above. Goals interact: F1 (no idle) is worth little if F2 (landing) is poor, and value is not additive. Nor is it known whether weights should be cardinal (a number) or only an order. Decision 0059 lists "a number, a rank" as undecided.
* **Correlated work.** Intervals on separate items were added up as if the items were independent. They are not: items that share a cause (a flaky gate, one host's memory, a model's bad day) fail together, so the sum of the intervals is too narrow when they do. `Pace.circuit` stops feeding after two blocks of the same kind, which is a crude answer, not a model.
* **Learning curves.** The cost of an item changes with what was done before it: a spec that has landed makes the wiring that follows it cheaper, and a brief that has been refined costs less. Graham's bound assumes fixed lengths. The theory uses the intervals from history as they stand and has nothing to say about their drift.
* **Conflicts that are not dependencies.** Two items that edit the same file cannot run together, though neither needs the other. The queue's `keys` rule serialises them, and in section 4 they were written as dependencies by hand. The list-scheduling bound of 3.4 is for dependencies only. A bound for jobs with shared resources exists in the literature (Garey and Graham, 1975, on multiprocessor scheduling with resource constraints [verify citation]), but this theory does not use it yet.
* **Machines that differ.** The m in the bounds is a count of identical machines. The pool's hosts differ in memory, share and load (`docs/pool-hosts.md`), and a claim is limited by memory more than by processors. Capacity is measured per host, but the bounds do not take that into account.
* **The owner as a machine.** The owner's attention is the scarcest resource (3.6) and every decision waits for it. It is not modelled as a server with a queue. A report should be cheap to act on (3.12), and that is advice and not a result.
* **Agents that optimise the measure.** Goodhart's law (3.9) is stated for people and institutions. Agents that work to a number are the case it was written for. The only defence here is structural (the gate is protected and the guards are paired), and no argument says that it suffices.
* **Estimating from few data.** The interval from history is only as good as the number of points behind it, and early on there are none. The theory says "report the count" and gives no rule for a minimum.
* **The format.** Whether a strategy is one file or a directory, how a weight is expressed, the cadence of the proxy review, and whether `vbm-strategy` is public before `vbm-scoreboard` are listed in decision 0059 as not decided.

## References

Cited only where I am certain of author, title and year. Where I am less than certain the place in the text carries `[verify citation]`.

* W. E. Smith, "Various optimizers for single-stage production", Naval Research Logistics Quarterly, 1956.
* R. L. Graham, "Bounds for certain multiprocessing anomalies", Bell System Technical Journal, 1966.
* J. D. C. Little, "A proof for the queuing formula: L = λW", Operations Research, 1961.
* E. M. Goldratt and J. Cox, "The Goal", 1984.
* V. R. Basili and D. M. Weiss, "A methodology for collecting valid software engineering data", IEEE Transactions on Software Engineering, 1984.
* D. G. Reinertsen, "The Principles of Product Development Flow: Second Generation Lean Product Development", 2009.

The repository's own records used: decisions 0047, 0053, 0055, 0058, 0059; `docs/studies/telemetry-audit/README.md`; `docs/limits.md`; `docs/roadmap-to-vbm.md`; `docs/scorecard.md`; `docs/backlog/10-mesh-telemetry.json`; `spec/LungSpec/{Scoreboard,Health,Backlog,Pace,Charter,StewardPlan,BlockDigest}.lean`.
