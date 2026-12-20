# Mission

> **To let people and organizations delegate real, consequential work to autonomous agents they can trust - and verify what happened.**

## Why this framing

- **People and organizations as beneficiaries.** Software only counts when it improves real outcomes for the people and organizations using it - an operator, a Captain, or a downstream application.
- **Outcomes, not activity.** Delegating work means getting real, verifiable results in the world - not more messages, specs, tables, or machinery.
- **Trust earned by verification.** Authority, spending, and external effects are mechanically bounded and independently verifiable, not assumed.
- **Technology as means.** Lean 4, C23, Postgres, and the fleet are how we earn that trust today, not the mission itself.

## Mission vs. value optimization

A mission sets direction; it does not excuse wasteful effort. Every initiative and change must pass a practical resource test:

1. **Who benefits?** Which specific person, operator, or downstream application sees a real improvement?
2. **Incremental outcome vs. baseline:** What real end-to-end capability works that did not work before?
3. **Total cost:** What is the full cost in money, time, operational drag, complexity, and human attention?
4. **Simpler alternative:** Is there a simpler, faster, or lower-machinery path to the same result?
5. **Proof:** What observable end-to-end journey shows that it worked - or that it did not?

Infrastructure is only an ingredient. A feature barely working end to end is worth more than elaborate machinery that never reaches a user.

## How this governs work

- **Breadth first, iterative deepening.** Deliver the simplest coherent version of the whole system before deepening individual components.
- **Line of sight.** Every unit of work traces from `Mission -> Goal -> Key Result -> Initiative -> Finite Deliverable (done_when)`. If it does not move a real outcome, cut it.
- **Less machinery, not more.** Reuse existing primitives. Before adding anything, name the requested capability that fails without it.
