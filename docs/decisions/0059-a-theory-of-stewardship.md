# 0059: a theory of stewardship (vbm-strategy); the scorecard as its projection

Status: proposed (2026-11-18). The owner: the planning discipline "should actually be part of the vbm-scorecard"; it makes the scorecard "conceptually much more than the mechanical scorecard"; it wants "a formal theory to back this discipline" that shows "how it leads to a better scorecard", i.e. "the steward and caretaker priorities and operating principles". Builds on 0053 (the steward), 0055 (charters), 0058 (the scoreboard as a library).

## The claim
A project is a system pursuing GOALS under CONSTRAINTS with limited CAPACITY. Its caretaker's job is to choose what work to do, in what order, and to know whether it is working. A scorecard of floors and targets is only the OBSERVABLE half of that: without the model that says why a metric exists, what it serves, what it costs to move, what depends on what, and how long it will take, a scorecard cannot say what to do next and cannot be trusted not to drift. So the family gets a larger library, `vbm-strategy`, that holds the model and the theory, and the scorecard becomes a PROJECTION of it: derived, covered, ordered and forecast. `vbm-scoreboard` stays the mechanical ratchet (it is the part of the projection that the lander enforces); the name need not change.

## The model (what a strategy is, as data)
- GOALS: a tree (a goal refines into sub-goals), each with a weight and a horizon: the owner's mutable data (the charter, 0055).
- MEASURES: metrics linked to the goals they SERVE, each of a KIND: an OUTCOME (lagging: what the goal is really about), a LEADING indicator (cheap, early, predicts the outcome) or a GUARD (a counter-metric that a proxy must not be bought at the expense of).
- CONSTRAINTS: guardrails (hard: a gate enforces them), budgets (money, time), and the capacity of the fleet (throughput measured from history, never assumed).
- WORK: items with an estimated cost as an INTERVAL, the goal-contribution they are expected to make, dependencies (a DAG), and a reversibility class.
- ASSUMPTIONS and OPEN QUESTIONS: first-class records, each with an owner and what would settle it (the `[not stated]` discipline of the Loamis archaeology, made structural).

## The operating principles (each tied to a rule or a theorem)
1. **Goals first, and nothing orphaned.** Every metric serves a goal; every goal has a measure. A goal with no measure is the steward's FIRST priority to define one. (Coverage theorem.)
2. **Ratchet what you have; target what you want.** Floors are the repository's memory and only move toward better; targets are the owner's intent and are mutable (0058).
3. **Order by value density.** Among work that can run in any order, run it by weight over cost, highest first: Smith's rule, which is OPTIMAL for the weighted completion time on one machine (exchange argument). With dependencies the order is by the same density among the READY items; where the proof does not extend we say so.
4. **The critical path bounds the timeline.** On m machines the makespan is at least the larger of the longest dependency chain and the total work divided by m; a greedy list schedule is within (total work over m) plus (1 minus 1 over m) times the longest chain (Graham). Consequence: when the chain binds, more capacity buys nothing; the steward's job is to FACTOR the work for independence (decision 0047), not to add hosts. When the work binds, keep the fleet full.
5. **Flow obeys Little's law.** Work in the system equals throughput times cycle time. A queue deeper than the fleet's capacity adds latency and no output: feed to capacity, not beyond (the rule of `LungSpec.Pace`, now justified).
6. **Find the bottleneck and subordinate to it.** The binding constraint (today the memory of a host; for decisions, the owner's attention; for landings, validation) is what the steward measures and protects; improving anything else is waste until it moves.
7. **Reversible decisions alone, irreversible ones asked; buy information before an expensive, uncertain, hard-to-reverse choice.** A study is the instrument (the AGENTS escalation rule, with a reason).
8. **Forecasts are intervals from history, never a date.** The forecast is a function of the remaining work, the dependency structure and the OBSERVED distribution of cycle times; with nothing remaining it is now; with more work it is never earlier.
9. **A metric is a proxy: guard it.** Pair each proxy with a counter-metric, keep at least one OUTCOME per goal, and review proxies on a cadence the charter sets (Goodhart's law as a rule of the scorecard).
10. **Uncertainty is recorded, not hidden.** Assumptions and open questions are data with an owner; the plan fails its gate if one has none.
11. **The plan is checked like code.** The backlog and the strategy are data that Tier 1 decodes (cycles, unknown dependencies, uncovered goals fail it); the scorecard is computed, not typed.
12. **Report to decisions.** Scoreboard first, then what changed, then what needs a decision, each with a recommendation and the cost of the alternatives.

## How the theory makes a better scorecard (the projection)
`derive(strategy, history, capacity)` yields the scorecard, with columns the mechanical one lacks: the GOAL each row SERVES and its KIND (outcome, leading, guard); the floor (from history) and the target (the owner's); the PROGRESS toward the target; a FORECAST interval for reaching it (principle 8); the RANK in the steward's order (principle 3); and a flag when the row is on the BOTTLENECK or the critical path (principles 4 and 6). Theorems make it trustworthy: the derived scorecard has no orphan metric and covers exactly the goals that have a measure (an uncovered goal is a typed finding, not a silent gap); it is monotone (a new goal never removes a row); its rank is Smith's order over the ready work; its forecast is monotone in the remaining work. The steward's priorities then FALL OUT of the scorecard: uncovered goals first, then regressions, then the ordered work, within the budget and the escalation rule.

## What is proved, and what is stated
PROVED in Lean as `LungSpec` modules, then extracted to the library: coverage and derivation; Smith's rule (the exchange argument); the lower bound on the makespan; the list-scheduling bound (hard: a chain of small lemmas); Little's law on a finite trace (an identity over the trace); the monotonicity of the forecast. STATED as principle, not theorem, and said so: that estimates from history predict the future (a statistical claim: the library bounds what the function does with the history it is given, not whether the future resembles it); the choice of weights (the owner's); the value of information (a guide, not a formula).

## Order of work
1. This decision and the PROSE THEORY (`docs/theory/stewardship.md`: the principles with their results, the literature by name, worked examples on this project and on the first product). 2. `LungSpec.Strategy` (the model, coverage, `derive`), `LungSpec.Schedule` (Smith, the bounds), `LungSpec.Flow` (Little, the forecast). 3. The first INSTANCES: a strategy document for lung and one for the first product (the plan in its `docs/plan/`). 4. Extract to `vbm-strategy` at the first stable point, as `vbm-scoreboard` was; the scoreboard becomes its dependency. 5. Wire `derive` into the steward (`StewardPlan`) and the console.

## Not decided here
Whether the strategy of a project is one file or a directory; how a goal's weight is expressed (a number, a rank); the cadence of the proxy review; whether `vbm-strategy` is public before `vbm-scoreboard`.
