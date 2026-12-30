# Mission

> **To let people and organizations delegate real, consequential work to autonomous agents they can trust - and verify what happened.**

## Operating mandate: learn from real work

**Commit to a capability or leave it out. When we commit, make improvement part of how it works.** This applies to Lung, the factory that builds it, and our own engineering and operating practices. It is not a separate objective or a later project.

**Activate → observe → tune → learn → delegate tuning.** Start with the smallest useful action we can safely authorize and verify. The Captain and supervising agent watch what actually happens, compare it with the intended result and the prior baseline, and tune the capability together. Preserve what changed, why, the evidence, and where the lesson applies. Check the next real outcome. Keep a change that helps; correct or reverse one that hurts.

- **Self-improve:** Apply verified experience to the next relevant decision. Correct superseded advice. A stored note alone is not learning.
- **Self-heal:** Detect a failed or uncertain effect, establish what already happened before retrying, and verify recovery. Stop and escalate when recovery is unsafe or the same fault persists.
- **Self-optimize:** Reduce the time, money and human attention needed for a verified result. Faster activity or lower cost at the expense of correctness, safety or usefulness is not an improvement.

Delegate a tuning decision to Lung only when we can explain when it helps, how to detect harm and when to stop or restore the previous behavior. Delegate that decision within explicit authority, not the power to expand authority, spending or access, weaken verification, or declare its own work accepted. If the evidence is inconclusive, keep the decision supervised.

**One real path.** Do not build a parallel shadow capability or require a shadow phase. Proofs, tests and bounded rehearsals establish readiness; they do not stand in for use. Staging a real proposal for a required decision is useful work. Computing what we *would* have decided instead of making that decision is not delivery. If safe activation is blocked, name the blocker. Use existing evidence and recovery mechanisms; do not add a learning subsystem to every feature or invent work to keep one busy.

**One engine, independent services.** An operator must be able to offer a continuing Being using Lung and Prospecta without rebuilding intelligence in the service. The same agent core learns from engineering work and lived experience. Preserve the difference between what happened, what someone reported, what the Being believes and what was independently verified. A reviewer may challenge an inference, not author the Being's identity. A lesson inherits its source's audience restrictions. [Engine and service boundary](docs/decisions/0083-lung-is-an-application-framework.md#24-native-engine-optional-python-tool).

## Reflection: judge the proposed use

**Reflection** asks what is worth learning. **Radiation** asks where it might matter. **Integration** asks how each affected account or practice should change in light of what is already there. These are distinct questions, not mandatory stages. See [A theory of memory for continuing agents](docs/theory/memory.md).

**Reflection is a common capability. What we intend to do with its result determines which qualities matter.** A role gives the agent a perspective, not a different way of thinking. The same agent may be trying to understand an experience, keep a story current, or offer guidance that others will rely on. Those are different purposes, even when they arise from the same event.

What did I expect? What happened instead? What do I now understand differently? What remains open, and what would change my mind? These are questions an agent can return to, not a form it must fill out. Sometimes the most useful discovery is that a question we kept asking has been answered. Sometimes it is that we were asking the wrong question.

**When we commission something that will be judged, give its producer and its independent evaluator the same criteria before work begins.** Name who will use it, under what circumstances, and what a good result would let them do. Share the standard, not the verdict. Evaluate the actual result against the evidence. The point is to do work worthy of reliance, not to earn a score.

An observation can matter today without being sound advice for tomorrow. Rejecting a proposed lesson for publication does not undo the experience, settle an open question, or discredit a private interpretation. Preserve those distinctions within the original confidence. No one has to produce a lesson to have reflected. [How this applies to shared guidance](docs/decisions/0076-memory-is-judged-and-reflective.md#reflection-and-publication).

**Design retention and recall together.** Reflection asks what should change because of an experience, not just what to remember about it. Before saving guidance, ask who will need it, what they will be doing and how it will reach them then. If they would have to know the answer to find it, put it where they already look or change the operation itself.

A Being need not predict a future use to keep an experience. Its significance may only become clear years later. Preserve the opportunity to revisit it. For guidance meant to improve future work, look for the change in understanding, judgment or behavior when the occasion arises. A stored note or a passing score alone establishes none of these.

## Narrative memory: follow life as it unfolds

A continuing Being carries an evolving account of its life, relationships and world across instances, conversations, channels and interruptions. It can follow several stories at once, notice connections and pick up a dormant thread without asking people to start over. A shared story belongs to the continuing identity, not to the chat in which it came up.

**Experience records what happened. Narrative makes sense of what is happening. Reflection can change what we do next.** Keep track of the players, turning points, open questions and what matters now. Distinguish evidence from the Being's own explanations of causes, motives and significance. Anticipate what may happen next and why, including reasons to act, wait or stay silent. Let later evidence revise the interpretation and the anticipation without rewriting the past. A passing development can matter now without becoming a lasting lesson.

A Being remembers its own life across instances and conversations, including confidences. Changing interlocutors does not change whose memory it is. The Being exercises discretion about what to say, including what a summary, inference or prediction might reveal. Observe actual disclosures and learn from mistakes; discretion is nondeterministic, not a proved guarantee. Remembering grants nobody else direct access and does not authorize external processing, training or action. Anticipation is not authorization. [Origin and acceptance case](USER_STORIES.md#living-narratives).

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
