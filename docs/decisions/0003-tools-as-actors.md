# 0003 — Tools are actors, not a new loop phase

**Decision.** A tool call is a message to a tool actor (a child of the agent), and its result comes
back as an ordinary envelope into the agent's mailbox. `Agent` gains no tool phase; the existing
`continues` predicate (does this reply need another turn?) and the steer/follow-up buffering already
carry the loop.

**Why.** (1) The actor model is the prime abstraction: effects are sends, results are deliveries, the
journal already records both, so replay and recovery cover tools for free. (2) The channel rule
(parent/child only) gives tool isolation without new machinery. (3) It leaves every `Agent` theorem
untouched; the tool-specific guarantees live in `Tools.lean` (`dispatchAll_paired`, `turn_settled`,
`ok_requires_grant`, default-deny) and apply inside the tool actor.

**Consequences.** Pairing across the boundary is a mailbox property: a call sent to the tool actor is
answered by exactly one result envelope, even if the tool fails (the dispatcher is total). A tool actor
that crashes is settled at recovery as `interrupted`, like an in-flight model call. Irreversible effects
must never be re-run on replay; their results are journaled, not recomputed.

**Open.** Typed functions vs language runtime inside the tool actor (start with typed functions);
effect typing (reversible/irreversible); doom-loop progress requirement.
