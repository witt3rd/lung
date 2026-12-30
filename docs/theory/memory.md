# A theory of memory for continuing agents

**Working theory, first formulation.** This is an account of what memory is for, how it can change, and how to tell where it failed. It is not a claim about the biology of memory, a prescription for an agent's inner life, or a specification for a new service. Section 5 has a small machine-checked core. The behavioral claims in section 8 are open to challenge.

## 1. What survives an interruption?

Someone comes home on Saturday. You welcome them. On Wednesday you remember the return perfectly well. You also remember that you have been living together for four days. The return has gone from something you were looking forward to, to something happening now, to part of the explanation of why the house feels as it does.

The date hasn't changed. The fact hasn't become less true. **What has changed is the work that fact has left to do.**

A store can answer “When did they return?” without helping its reader answer “Where are we in this story?” An excellent search for *return* may repeatedly make the arrival vivid and omit everything that has happened since. Another welcome is not proof of a memory failure. It could be affectionate, playful, or the first meeting of these two people since the return. The useful question is whether the speaker could tell those situations apart.

**Memory is the capacity of a continuing subject to bring the past to bear on a later occasion.** A record is one means of carrying that capacity across an interruption. An account, a relationship, a skill or a changed practice can carry it too. Continuity does not require one continuously running process, or every experience in every prompt. It requires that the relevant distinctions can survive the change of process, place, time or task.

Two reasons for remembering must coexist. A subject may wish to revisit an experience whose importance nobody could have predicted. A worker may need an insight before knowing enough to ask for it. Preserve the first opportunity without demanding a business case. Design the second around the moment of need, not the vocabulary of the eventual answer.

## 2. The record and the account

Let `H` be a history of experiences, including observations, actions, testimony, failures and earlier interpretations. Let `K` be the present, revisable understanding carried forward from that history. `H` is not the world. It matters that a colleague said the permit was approved, even if it was not. It matters that I believed it, even after I have changed my mind. The three claims have different grounds.

A correction can preserve “we were told Saturday” while withdrawing “prepare for Saturday” and reopening “can the crew attend?” Acknowledgement can close an intention without deleting its cause. Two accounts can disagree about significance while agreeing about the event. A subject can change its mind without falsifying its past.

Keep the time of an event distinct from the time we learned of it, the interval over which a claim applies and the time at which we act. A late report of an early event may change our account of why something happened without making the event current again. Passage of time itself can change what is relevant even when no new message has arrived.

This distinction has limits. A journal may omit sensory details. An archive projection may omit tool traffic. A summary is another authored artifact, not an independent witness to its sources. Preserve attribution, uncertainty and recoverable references where permitted. A withdrawal can invalidate reliance on a source without logically refuting every conclusion once drawn from it. Reconsider the dependent justification. Respect actual deletion and confidentiality obligations; a principle of historical fidelity is not permission to keep everything forever.

## 3. Reflection, radiation and integration

These are three questions, not three processes that must run on every event.

**Reflection: what is worth learning?** Compare what happened with what was expected, what was intended and what is now understood. An insight may be an interpretation, a distinction previously missed, a question worth keeping open, a discovery that something is settled, or a new reason for doubt. Domain knowledge matters here. An insight needs a reason for significance and a way back to the experience, not a predetermined destination. The absence of an insight is a legitimate result.

**Radiation: where might it matter?** Follow the implications outward. Who would understand or act differently? On which occasion? Which accounts, relationships, decisions, expectations or practices depend on the old understanding? Where would each affected reader naturally encounter a change? A single experience can yield several insights; several experiences can jointly warrant one insight. One insight may reach zero, one or many destinations. A possible consequence is not a grant to inspect, edit or distribute anything.

**Integration: what should become different here?** First look at what is already there. Compare the insight with the destination's current meaning, evidence, audience and purpose. Weave it in where it belongs. Corroboration might strengthen the evidence without changing the text. A qualification might narrow advice. Two entries might become one; one might need to be split. A contradiction might need to remain visible until someone can settle it. An obsolete instruction may simply disappear because the operation now guarantees the behavior. Improving a body of knowledge may make it smaller.

Schematically, with `E` a selection of experiences and `o` a prospective occasion:

```text
reflect(E, K)                         -> candidate insights
radiate(insight, K, prospective uses) -> possible (destination, o) pairs
integrate(insight, current destination, authority) -> proposed disposition here
```

These arrows denote relations, not deterministic functions. Several answers may be defensible. Looking at a destination may change the insight itself. The same agent can answer all three questions in one turn. Another may revisit them years later.

**A change of destination can change the form of the insight.** The same incident may be a quotation in a history, a correction in an account, a local change to an estimate skill and evidence for a proposed invariant. Copying the same paragraph to four places is not integration. Conversely, if every relevant destination already carries the distinction, zero writes can be the right result of an excellent reflection.

Do not collapse these cases into one empty result: nothing worth drawing from the experience; no relevant destination found; already incorporated; unresolved conflict; change not authorized; destination unavailable; work never attempted; effect unknown. They warrant different next actions. If two destinations change and a third fails, report those three outcomes, not one successful bundle. A valid destination name is not a write receipt. An observed revision is not proof of who produced it.

## 4. Recall begins before the question

An **occasion** includes the reader, situation, time, accessible cues, authority and the decision or understanding at stake. It has a practical deadline: the point after which the information can no longer inform that decision. The cue must exist *before* the reader knows the answer. A request to publish a release is a useful cue. “Remember to reconcile uncertain acknowledgements” already contains the lesson.

A path can bring experience to bear in several ways:

| What the future occasion calls for | What should arrive, and how |
|---|---|
| Recollection | A recoverable episode or exact attributed passage, not just a later interpretation. |
| Recognition | An orientation to who someone is or what situation this is. Recognition can precede any explicit question. |
| A current fact | Cited evidence or a fresh read of the authoritative record, with standing and revision. |
| A developing situation | The current narrative, including which expectations remain open and which have been discharged. |
| A familiar activity | The applicable practice loaded before work, including an authorized local refinement when appropriate. |
| A dependency | The recorded relation between a commitment, its parties, supporting decision and evidence. Similarity does not establish the relation. |
| A promise coming due | A reliable wake or queue entry. An expectation alone does not cause delivery. |
| A behavior that must always hold | An enforced operation. The system may embody learning without the next worker recalling the incident. |

These are uses, not mutually exclusive kinds of storage. Different readers may need different things from the same source. Conversely, a single reader may need evidence from several mechanisms together. A worker's authority to consult one project does not follow it to another. What applies widely may still be entrusted locally.

**Recognition and recall can fail independently.** A Being can retrieve a person's birthday but fail to recognize the significance of a familiar phrase. It can also recognize the person immediately without remembering the date. An organizational analogue is recognizing an incident as a recurrence while having to look up the exact affected revisions. Neither task substitutes for the other.

## 5. A formal core: what must remain distinguishable?

Fix a reader and a question. Let `C` be a finite list of pairs of possible histories that the reader needs to distinguish on that occasion. Cases can include time, identity and available side information. A path `f` maps each case to an observation available by the decision. Use `unavailable` as a distinct observation when the reader actually learns of failure. A record the reader never sees does not count. A path may include a sequence of tool calls; specify the allowed interaction and deadline.

For a list of paths `P`, write `V(P,h)` for the ordered observations and define

```text
G(C,P) = [(a,b) in C where V(P,a) = V(P,b)].
```

`G` is a list of counterexamples, not a quality score. Three laws are proved in [VbmMemory.Occasion](https://github.com/witt3rd/vbm/blob/4e177452c9c5a86545f68a75e9769294b29e5c05/lib/vbm-memory/VbmMemoryProofs/Occasion.lean), over the [executable definitions](https://github.com/witt3rd/vbm/blob/4e177452c9c5a86545f68a75e9769294b29e5c05/lib/vbm-memory/VbmMemory/Occasion.lean):

1. **Coverage (`coverage`, `gap_iff`).** `G(C,P)` is empty exactly when every required pair is separated by at least one delivered path. No one path has to do it all.
2. **Residual (`residual`).** `G(C,P ++ Q) = G(G(C,P),Q)`. If old observations are preserved, new paths only have to distinguish what remains unresolved. This is the precise sense in which we can start radiation from an unmet need.
3. **Necessity (`indispensable`).** Given full coverage, removing one path creates a gap exactly when there is a pair that only that path distinguished. Ask for that pair before insisting on another representation. Two interchangeable paths may each be removable while removing both is wrong. This is not a minimum-cost or redundancy policy.

**Concrete witness.** Three histories: expected, arrived, acknowledged. One observation says whether the person is back. Another says whether the return has been acknowledged.

| History | Back? | Acknowledged? |
|---|---|---|
| Expected | No | No |
| Arrived | Yes | No |
| Acknowledged | Yes | Yes |

The first path alone loses the last distinction. The second alone loses the first. Together they separate every pair. Repeating the first path does not help. Lean checks these examples. This is about phase recognition, not a rule for when to speak.

**What makes this a theory of integration?** Consider one insight: a timed-out publication may have succeeded. The release skill already tells publishers to check the recipient. The running incident account still says “failed.” The next publisher and the person deciding whether to notify customers face different questions. The first destination needs no edit. The second must distinguish a confirmed failure from a missing reply. Checking only the skill would lose a consequence; copying the same warning into both places would obscure which publication is actually unresolved.

For fixed contrasts, compare the gaps before and after an integration as sets:

```text
repaired   = G(before) minus G(after)
regressed  = G(after)  minus G(before)
```

A change that repairs two distinctions and loses a third is not justified by a net gain of one. Name the lost distinction and who depended on it. Conversely a shorter representation with the same gaps may be preferable. These differences concern informational coverage, not the cost of reaching it, the truth of the content or the quality of its use.

**The warning for integration.** Replace both observations with just “back” and the last two histories collide again. The residual law does not license testing a rewrite only on yesterday's gaps. When replacing, summarizing or compressing, recheck the original contrasts, including the ones that used to work. Appending a note to storage is not necessarily adding an observation: it may displace another item from the actual context.

**What follows and what does not.** For a binary question, indistinguishable histories requiring opposite answers preclude an exact reader using only that view ([Correspondence, `collision_obstructs` and `no_recovery`](https://github.com/witt3rd/correspondence/blob/5bb45019868d681e9eb9f4d8e328d906aa2fcf73/Correspondence/Foundations.lean)). Random guessing does not restore the missing evidence. Conversely, distinguishable inputs do not prove that a model interprets them correctly. Different timestamps or IDs may separate two samples accidentally. Vary irrelevant details, hold the cue fixed and name the meaningful observation. An incomplete panel, a constant question or an empty list of cases can yield false comfort. The formal result neither chooses the right contrasts nor proves completeness of discovery, semantic truth, behavioral reliability or causal benefit.

## 6. Narrative is memory in time

A narrative is an authored, revisable account of change. It connects players, events, inferred causes, motives, commitments, open tensions and possible futures. Several stories can be active at once. A story may be dormant rather than concluded. Two participants may author different accounts of the same encounter.

An **anticipation** is a prospective interpretation recorded before the later evidence. It gives an absence or a surprise a reference point. If the visitor is expected tomorrow, an empty room today says little. If the visit was due an hour ago, absence may matter, but only if someone was in a position to notice. A disconnected camera is not evidence of an empty room.

The agent's own actions also become part of its history. Greeting someone changes what remains to be done. Speaking about an interpretation puts another account of it into circulation; hearing it repeated later may be an echo, not corroboration. Even the space an agent's previous words occupy can change what it notices next. Test continuity after intervening activity, not only in a fresh session.

A later event can fulfill, defeat, postpone or qualify an expectation. Ask which other expectations depended on it. Moving a broadcast from Saturday to Sunday does not move the engineer's promise to be available on Saturday. The date can now be settled while staffing becomes an open question again. This is radiation within an account of the future.

An expectation can inform attention, inquiry, initiative or restraint. It is neither an obligation nor permission to act. A fulfilled expectation is not proof that the proposed cause was right. Preserve what was anticipated *before* the outcome if we want to learn how well we anticipate.

## 7. Authority, identity and coherence

The subject of an experience, the speaker, the author of an account, its owner, the actor performing a change and the later recipient may all differ. Knowing whose experience it was does not settle who may alter a shared procedure or disclose an entrusted fact. Use established authority at the operation. A general insight about a confidential case does not automatically become public.

A Being's own recollection continues across interlocutors. Its private view is not the interlocutor's view. A private distinction may be essential to discretion while inappropriate in the reply. A model's discretion is an observed behavior, not a theorem. Permission to use an external processor, share an artifact, access another resource or train on it is separate. The owner of a personal account determines its meaning. Independent review can test a factual inference or suitability for a proposed shared use; it cannot confer or veto personal significance.

For shared work, read the current destination and its provenance before changing it. If another writer intervenes, re-evaluate the proposed integration against the new state. Reconcile uncertain receipts. Keep a disagreement visible where it affects reliance. Do not count a copied account as independent corroboration. Where an authoritative record already exists, preserve the link and its revision rather than create a rival truth.

## 8. Learning and how this theory could fail

**Learning is an experience-dependent change in a subject's capacity to understand, judge or act.** It may be latent until the next relevant occasion. A later difference is evidence to investigate, not necessarily an improvement or proof of its cause. An agent can learn a falsehood. An organization can learn through a changed procedure even if its next worker never knows the originating story. Name the subject and the particular capacity before claiming learning.

For an empirical claim distinguish: the experience was preserved; an insight was proposed; a destination changed; something reached a later occasion; the reader used it; the result was better. None alone establishes the next. Conversely, unchanged overt behavior can be appropriate after a genuine change in understanding. Compare reasons the agent can report, predictions registered in advance and decisions on nearby cases, not private reasoning traces.

| Hypothesis | Discriminating observation | What would count against it |
|---|---|---|
| An account of the current phase helps more than repeated retrieval of a milestone. | Hold the return fact and elapsed time fixed; vary whether an acknowledgement has already occurred. Compare recognition of what is still open with and without the account. | No improvement on unfamiliar cases, or improvement explained by an incidental cue. |
| Anticipation helps an agent notice a consequential change. | Hold the history and later event fixed; vary access to a previously recorded expectation. Ask which dependent plans need revisiting. Include missing observations and unrelated events. | More confident storytelling but no better discrimination, or more unwarranted action. |
| Integration depends on the existing destination. | Hold the insight itself fixed. Independently vary whether each destination already contains it, conflicts with it or is inaccessible. | The same edits regardless of state, or inability to distinguish redundant from inaccessible. |
| A skill can transmit learning across workers. | Observe a fresh worker's actual instructions before a different task; change just the applicable revision and compare decisions and outcomes. | The skill arrives too late, or a changed response does not improve the result. |

Use invented cases before considering any authorized observation of personal experience. The two [engineering comparisons](../../USER_STORIES.md#supervised-reflection-and-correction) and [specialist handoff](../../USER_STORIES.md#project-local-specialist-handoff) motivate these hypotheses. The former changed a skill while recomputing reflection, so it did **not** isolate integration of a fixed insight. The latter verified different instructions and observed different answers, not a general causal effect. No automated assessment of a Being is implied.

### Did remembering make a difference?

A reader can find the right passage, explain it and act consistently with it, yet have done just as well without it. In the [dispatch manifest comparison](../../USER_STORIES.md#from-a-timeout-to-a-dispatch-manifest), a fresh engineer found the relevant advice before writing the test. Another engineer with the earlier skill caught all the same faults. The task established that the path worked, but left no room to observe improvement on those faults. Distinguish successful recall from the additional value of recall. For the latter, look for a real decision where the missing experience has led to a different outcome, not merely a new setting in which familiar advice applies.

### When is integration finished?

Consider the same insight again, with no new evidence, purpose or authority. A second look may find something the first missed. But what would a reader now be able to distinguish or do that the current account does not already support? A change of wording is not in itself an answer. Nor is brevity the only measure: a shorter passage that loses a necessary qualification is a regression.

Separate **replay** from **reconsideration**. Replaying a committed edit must not apply it twice. Reconsidering an insight is another judgment. It need not produce identical prose, but if integration is complete for the stated purpose, it should find no further necessary change. This is a testable expectation of stability, not a proved law of model behavior.

The [fixed-insight comparison](../../USER_STORIES.md#integration-of-one-insight) found that the second pass left every revised record alone, yet proposed expanding two untouched ones. They already specified conditional writes; the second pass wanted an explicit exclusion of unconditional writes and a commit reference. Those might help a reader, but no newly resolved ambiguity was demonstrated. A claim that repeated integration reliably converges is premature.

## 9. Where this came from

This reconstruction distinguishes prior designs, inspected code and observations. It does not claim a historical system implemented everything it described.

- **Animus `718c718`, `spec/reflect.md` §§The Split, Design Principles; `spec/radiate.md` §§Concept, Surgical Integration, Failure Modes.** Domain-sensitive extraction deliberately omitted destination and classification. `script/animus/animus/rel/post.py:506–583` queues candidates. The older `memory/integrate.py:154–180` ties additive placement to primary success and novelty. A limitation worth reversing: a fact already present in one place can still be missing from another. Here radiation names discovery of consequences, integration the destination-specific disposition. Animus grouped both under radiation.
- **Janus plugin `517c5ba`, `plugins/janus/skills/role-reflection-integrator/SKILL.md` §§Anchor (c), The verdict shape, Proof-of-claim, Silence; `janus_reflection_integrator.py:569–680`.** Recognition versus lookup, existing content modulating placement, multi-target edits, conflict and unprocessed work. A well-formed target is evidence about the claim's address, not independent observation of its effect. The contributor skill `radiating-archive-into-janus-tiers` distinguishes the portrait from the exchanges that ground it.
- **ZK memory `1bb39fc`, `zk_memory/integrate.py:54–112`, `README.md` §§The careful-write spine, The de-merge spine.** Inspect candidate destinations, verify references, preserve decisions and allow splitting as well as merging. A failed comparison must not be interpreted as knowledge that nothing matches.
- **Continuum `21d0d96`, `scripts/watch_video_cookie.py:89–111,483,560` and `scripts/omni_shootout.py:255–274`.** Rolling accounts explicitly separated events, hypotheses and anticipation, inviting self-correction. This motivates a time-sensitive theory; prompts alone do not establish the behavioral effect. No word budget or fixed section count is inherited here. `docs/research/depth-line-synthesis-20261018.md`, §§The problem, What causes it, reports a difference in action detection for the same clip at session start and after sustained activity. That experiment concerns a particular action head, not proof of a general law of forgetting.
- **Prospecta `4c86079`, `docs/decisions/0002-consolidation-and-reflection.md` §§Ownership boundary, Preserve current operations and memories.** The engine preserves evidence and integrity. The agent interprets significance. Consolidation is not permission to rewrite a life.
- **Lung** [identity and continuity](../decisions/0028-agent-identity-and-memory.md), [occasion of use](../decisions/0076-memory-is-judged-and-reflective.md), [delivery mechanisms and gaps](../mission-reconciliation.md#where-learning-reaches-a-decision). Preserve one agent core. The theory commits us to distinctions and observable consequences, not to one subsystem per distinction.
