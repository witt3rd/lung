# 0061: the build-through program (2026-11-18 to the meeting), and its budget

Status: accepted (2026-11-18; the owner: the meeting with the partner moved by a day, "we can work through the night and tomorrow", the aim being to arrive with the first product building itself, with lung and the `vbm-*` family, and already making progress on the hard problems and their experiments).

## The aim, stated so it can be checked
At the meeting: (1) the plan pages current and sourced; (2) the product repository a VBM repository whose specifications land through the lander; (3) the instruments of the hard problems BUILT and RUNNING ON SYNTHETIC DATA, reproducibly (the same seed gives the same result, on any machine); (4) the first judgment experiment collecting real labels; (5) a clear list of what only the partner can unblock (the data for the edge backtest, the customer terms for the shadow run, the legal read), because those cannot be built around.

## What exists now
- `LoamisSpec` (the product's Lean specification library, its Tier 1 gates, the engine's six layers with their decision kinds as the seed).
- Three new GENERAL libraries in the family, private until published: `vbm-decision` (typed decision models), `vbm-rng` (deterministic, splittable random streams), `vbm-forecast` (forecast verification: proper scoring, calibration, comparison). Each has its skeleton landed through the lander; the first slice of each (its `docs/spec.md`, written before any Lean) is running. The factory that made them: `fleet-ops/bin/new-vbm-lib` (about three minutes a library).
- The judgment experiment in lung: an inventory of every judgment point and heuristic, and a SHADOW run of a decision model beside the orchestrator's Judge.

## The order of work (risk-first, the owner's rule)
1. The exact quantities the hard-problem specifications share (`LoamisSpec.Units`): money, prices, quantities, probabilities in millionths, dates. Then, in parallel: the farm POSITION (H2), the MARGIN objective, the candidate ACTIONS, the SIMULATION and POLICY RANKING by the probability of reaching the margin goal (H3), the GUARDRAILS as typed constraints, the SHOCK schema and its judgment contract (H5), the BELIEF distribution and its tilt (H1).
2. The libraries' specifications, then their slices in parallel; Loamis consumes them as they land (vendored at signed releases, never by copying).
3. A synthetic end to end: seeded paths, a sample farm, policies ranked by the probability of the margin goal, graded by the scoring library: the demonstration that the machinery is sound, not a claim about any market.

## What cannot be built around (needs the partner)
The edge backtest needs the house scorecard and the analyst-expectation histories (H1); the shadow run needs one customer's marketing years (H2, H3); the duplicate audit needs read access to the warehouse (H8); the legal read is a human process (H6). The experiments' INSTRUMENTS are built now so that the moment any of that data arrives the experiment runs.

## Budget (the owner's mutable data: docs/charters/, new versions)
The first product's weekly envelope goes from $100 to $300 for this push, and each new library starts at $30 a week. The fleet's measured rate is about $1.3 a landing; the night's plan is on the order of a hundred landings across the projects. The owner changes any of this at any time; a steward reads it at every wake.

## Safety
Everything lands through the lander and its gates; nothing is published; the libraries stay private until the owner says; no secret is committed; a decision model is used in SHADOW first (recorded, never acted on) until its thresholds are calibrated from real outcomes.
