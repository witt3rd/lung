# Study: DeepSeek Harness, "Exploring Super-agent Design" (2026-11-01)

Source: https://x.com/DeepSeekHarness/status/2116857257245987236 (an architecture essay with preliminary
synthetic experiments; the authors say so). Fetched via a reader proxy; not independently verified. What it
claims, what lung already has, and what is worth taking.

## Their five modules, against lung
| Idea | Lung today | Verdict |
|---|---|---|
| **Two levels**: a long-lived Router (talks to humans, dispatches, never executes; no Bash) over context-isolated Workers that report only to it | principal > chief > steward > crew; the channel rule (parent/child or siblings only; crew never talk to humans or across branches) | **Already stronger**: ours is a theorem, theirs is a prompt. Worth making "the router executes nothing" a *capability* (attenuation: a chief holds only dispatch) |
| **Router batching**: events arriving during a turn queue and are injected together next turn; amortised cost per decision fell 6.4 s -> 1.6 s as load rose | the agent's `pending`/`later` buffers do exactly this at the turn boundary | **Have it**; worth a measurement in the fleet demo |
| **Event-driven Triggers** with **two-stage filtering** (deterministic fast path, LLM slow path) | no ingress layer: events enter only as commissions/steers | **Take**: a total, deterministic admission policy (source/allowlist -> respond / candidate / ignore) in front of any model call; theorem: an ignored event never wakes an agent or costs a token |
| **Subscription + pass-through**: follow-up events in a Thread go straight to the subscribed Worker by code, not via the Router; many-to-many; removing it cost +37% cache-read tokens | none | **Take** as a runtime-routed trigger (sender = the thread source, not a peer message), subscriptions granted by the parent like peer grants (`PeerGrant`); theorem: delivery only to current subscribers |
| **Inline & Spill, Chain of Recall** (context as a cache; spill the excess, recall by ID, each recalled object inlines neighbouring IDs) | decision 0002 (intake, out-of-line store, paging) | **Gap found**: an elided block says "full text is in the journal" but the model has **no tool to fetch it**. Take: a `recall HANDLE PAGE` tool over the store, and elision markers that carry the handle |
| **Async ReAct** (`start()` returns "Started" at once, the result arrives later as an event; `stop()` ends it) so the loop never blocks on a long tool | tools run synchronously in the driver | **Take**: fits the actor model (decision 0003) with no new agent phase: the immediate "Started" is the paired result, the completion arrives through the pending buffer; `stop` is a cancel to the tool actor |
| **Speculative execution** (do work ahead on environmental signals, deliver only if useful) | none | **Take, gated**: only reversible effects (we have effect typing), charged to a speculation budget; theorem: a speculative run performs no irreversible effect |
| **Compute/state/environment separation**; BYOM endpoint daemons | the journal is the state; recovery replays it | **Have the first half**; remote tool actors (endpoint daemons) are a future S8 item |
| **Watchdog**: an independent control loop that judges *progress*, not just liveness, driven by scheduled messages | doom-loop guard, leases, revival gate, supervisor; **no clock/tick event** | **Take**: a tick event and a watchdog actor outside the supervision tree whose only authority is observe + cancel/steer; theorem: it cannot execute |
| **Credentials never in the model's context** (agent uses them without seeing them) | tokens stay in the Copilot store and redaction runs at `put` | **Have**; make it a stated invariant of tool actors |
| Per-channel output norms (a 100-word reply cap for IM) | per-tool caps, input admission | small: an outbound cap per channel |
| A cheap model for the Router, a strong one for Workers | one model per run | small: model per role |

## Their evidence, with the caveat
Synthetic workload (~300 messages, ~20 work requests), a simulated coding tool, 5 runs each. A single session
with a subagent tool did not delegate at all under a neutral prompt (p95 29.5 min vs 15.7 min for the two-level
design): **delegation by prompt is unreliable, enforcement by architecture is not**, which is lung's premise.

## Not worth taking
Cloud container orchestration, IM/GitHub connectors and product questions (sessions as a UI concept): outside lung's
scope (a harness, not a product).
