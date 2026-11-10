# 0030 — A task is one session; workers and reviewers are the same agent

Status: sections 1-5 decided 2026-11-10 (captain); "Found" is fact (read in the code the same day); "Order" is proposed.

## Decided
1. **Workers and reviewers are lung agents**, one core (0006, 0028). A reviewer is a profile whose `AGENTS.md` is a *viewpoint* (Warden for security, Architect, Inspector, ...). How many reviewers there are, and which, is configuration.
2. **A task is one session per agent, and a session is the agent's context, hibernated and resumed** (the captain's definition). The process ends, and the context it had (the primary prompt: system prompt, `AGENTS.md`, tools; the message history with tagged results; the handles) is what comes back when it is respawned, as an operating system resumes from hibernation. A task lasts N rounds of work, review and fix; the worker and each reviewer have their own session; nothing stays alive between rounds (0028 section 6: durable means record, never a process). A reviewer that remembers what it raised, what was fixed and what was rebutted needs no separate memory of closed findings: that machinery exists in spire-land only because its reviewers are stateless, and it is not carried over.

## Terms
- **Journal** (vbm-journal): the append-only record of everything that happened, every event and every full tool result, hash-chained. The source of truth; never edited.
- **Context** (vbm-context): what the model is shown at a step: the primary prompt (typed, byte-stable segments), the history (old bulky blocks elided to handles into the journal), then a throwaway tail.
- **Session**: the context, hibernated and resumed. Its hibernation image is the journal: waking is replaying it (`replay`, `recover_eq`), not a second copy of the context. A session wakes with the primary prompt it was SPAWNED with, taken from the journal, never re-read from disk; a change to the principles mid-task arrives as a new message.

3. **Shared principles**: one numbered, project-owned set. The worker reads it before it builds, so it knows what it will be judged on; every reviewer judges by it. A finding cites a principle by number or is a note; only a cited `fix` or `block` stops a landing. The law that judges a change is the law at the base: a change cannot rewrite the principles it is judged by. It is written once and pointed at, never copied into a brief or an `AGENTS.md`.
4. **Model and reasoning effort are configuration**: an abstract, ordered effort level on a session's profile, resolved by a registry (data) to a model and a reasoning setting. "A reviewer's model differs from the author's" is a property of the registry. The spec holds no vendor and no number.
5. **Where it runs.** The cycle belongs to the landing step (a review hook that returns findings), not the inbox: a review needs the worker's unlanded tree. Reviewers run as the caller's children on the same host, read-only, in its scratch worktree. The inbox (0029) is for work that does not need the caller's tree.

## Model classes (data, 2026-11-10; the spec names classes, never a vendor)
Four classes, the captain's choice, the first three Spire's. They are host data (which route serves a class), not spec: changing one is a configuration change.

| class | what it is | model today | port | measured |
|---|---|---|---|---|
| `fast` | cheap, quick chat | `anthropic/claude-haiku-5.5` | chat | |
| `everyday` | the default worker | `deepseek/deepseek-v4.1-flash-1017` | chat | |
| `frontier` | the most thought a task can ask for | `anthropic/claude-sonnet-5.5` | chat | 1M context, $2/$10 per M tokens, cache reads $0.10 per M, reasoning and tools; answered in 0.9 s |
| `decision` | a typed judgement, never text | `typesafe/jev-1.14` | decisions (`POST /api/alpha/decisions`) | 0.2 to 0.5 s and about $0.0001 per call; `noul` (probability of yes), `choice`, `score` |

`fast`, `everyday` and `frontier` are an ordered effort ladder over one chat port. `decision` is a different port: a request is a `state` and named typed `questions`, an answer is a typed value with probabilities, and there is no text and no explanation, so every judgement is journaled with its question and its state. `google/gemini-4-carbon` and `-argon` are not reachable with the fleet key (the workspace's zero-data-retention guardrail excludes the two endpoints it can reach); `frontier` is Sonnet until that changes.

## Found (2026-11-10)
- `lung-agent --recover JOURNAL` replays the machine over a journal and settles an interrupted run. A run that has ENDED is not resumed: it prints its recorded outcome and calls no model (`CoreMain.recover`, `Outcome.recoverEnded`). A finished session cannot be continued today.
- The pool's repair rounds are NOT a session: each round is a new instance with the original brief and a digest (12 lines of 240 characters) of the earlier rounds; its journal is renamed `.rN`. The truncation breaks the no-caps rule (AGENTS.md); the anti-flap text of `f1e7d9e` treats a symptom of stateless rounds.
- What exists: the journal as a fold of events, exactly-once intake of an input in the same record as its event (`InboxIntake`), steer and follow-up events, and the byte-prefix rule for requests (0002).

## Open
- That the request prefix survives a respawn byte for byte (a cache hit): to be proved in the Session spec, not assumed.
- Whether the journal records the primary prompt (system prompt, `AGENTS.md` text, tool set, limits) so a wake needs no files: `replay` takes the profile as a parameter today (`Persist.lean`).
- A reviewer in a session may anchor on its earlier view, or yield too easily to a rebuttal: measure before adding anything.
- Where the principles file lives (spire-land: `.spire/principles.md`).
- No round count: the money limits bound a cycle; one that runs out ends the item as blocked.

## Order (proposed)
(1) the Session spec: an ended journal accepts an appended message and continues, the prefix intact; (2) `--continue` in the agent, and the pool's repair rounds become a session (this removes the digest and its truncation); (3) the Effort and registry spec; (4) the Principles, Finding and Verdict spec; (5) the review hook in the lander (vbm-land, generic); (6) the reviewer profiles. Replay a reviewer on the known defects (the Inbox file of `fb207b2`, the #146 theorem) before (5), as evidence.
