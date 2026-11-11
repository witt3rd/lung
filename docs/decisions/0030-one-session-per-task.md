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
   **Wired at claim time (2026-11-11, the pool's step 4):** `lung-agent route ITEM` asks the decision model the two questions of `spec/LungSpec/RouteQuestions.lean` about an item's INTENT ONLY and `LungSpec.Route.decide` turns the answers into a class and a level (an explicit `route_class`/`route_reasoning` on the item wins each field on its own; a failed judgement is the host's configured default, tagged `default`), which `Route.plan` resolves through the host's `classes` registry — DATA in the host profile — to a model and a provider reasoning value, walking UP to the nearest class that spells the pair. The spec text is `spec/LungSpec/RouteRun.lean` and the claim's record of the decision is `spec/LungSpec/ClaimPlan.lean`; `pool/claim` runs it behind the host profile key `route` (default off: absent, today's behaviour byte for byte) and records the class, the level, the model and both sources TYPED in the item's outcome event, so a later calibration reads the routing of every item from the record. This is section 4 at the granularity 0034 section 3 (effort per task) can see; per STEP is still open.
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
- **The profile is not in the journal (accepted, item 1 of the Order).** `--continue` replays the journal under the profile the continuation
  was SPAWNED with: the driver re-reads the system text, the tool list and the limits from the environment and the disk, exactly as
  `--recover` does. That is correct only while the continuation runs on the SAME host, in the SAME work tree, with the same settings (a repair
  round, which is what the pool needs now). Recording the primary prompt in the journal is a later item; until then the limitation is stated in
  the header of `spec/LungSpec/SessionRound.lean` and checked in `scripts/test_session.sh` (the tools of the two requests are compared). What
  it would take: the journal records the primary prompt (system prompt, `AGENTS.md` text, tool set, limits) so a wake needs no files; `replay`
  takes the profile as a parameter today (`Persist.lean`).
- That the request prefix survives a respawn byte for byte (a cache hit): the CONTEXT half is proved (`SessionRound.continue_extends`: the
  message is appended, so the previous context is a prefix of the next request's, or the epoch rose); the RENDERING half is
  `Stored.render_prefix_stable`; the bytes at the provider's boundary are checked, not proved, by `scripts/test_session.sh` (the mock sees the
  first request's messages as a prefix of the second's), and the system text is the limitation above.
- A reviewer in a session may anchor on its earlier view, or yield too easily to a rebuttal: measure before adding anything.
- Where the principles file lives (spire-land: `.spire/principles.md`).
- No round count: the money limits bound a cycle; one that runs out ends the item as blocked.

## Landed (2026-11-10, item 1 of the Order): the session driver
`LUNG_SESSION=1` (solo agents only, off by default, byte for byte unchanged when off) makes `finish` record a **round end** (`Session.roundKind`,
the outcome's payload, `SessionRound.endReportR`) and end THIS PROCESS's round; the **run end** is the harness's, appended by
`lung-agent close JOURNAL OUTCOME-JSON` (refused on a journal that already has one, on one not at a round end, and on an outcome JSON that does
not decode: `closeVerdict`, the decision, and `closeRecord`, the record it appends or `none`). `lung-agent --continue JOURNAL --message TEXT` wakes the session (replay, `Session.wake`), puts the replayed turn back to `idle`
(`SessionRound.resume`: a round end leaves the agent `done`, and a `done` agent absorbs every event), appends the message as ONE follow-up event
from the commissioner with its intake id in the same journal record (`InboxIntake`, so it is accepted exactly once), and runs to the next round
end or run end. A journal at a run end, a journal that never ran (no input event), a journal with a call in flight, and the switch being off are
refused before any model is called (`contVerdict`). A reviewer is never a session (`on_reviewer`): its run ends with its typed report, not with a
round. The reviewer's own rounds and the pool's repair rounds are NOT in this item.

**Evidence.** Proofs: the two ends (`endReportR_off`, `endReportR_round`, `endReportR_round_entry`, `round_end_not_run_end`), the wake
(`resume_idle`, `resume_unchanged`, `resume_agent_wf`, `resume_inv`), exactly-once delivery of the message (`continueQueue_fresh`,
`continueQueue_recorded`, `continueQueue_input`), the prefix (`continue_extends`), and the two typed decisions with their exit codes
(`closeVerdict`, `closeRecord`, `closeOut_exit`, `contVerdict`, `contRefusal`), each with a non-vacuity witness. **Boundary checks**:
`scripts/test_session.sh` (real binary, the real jail, a stand-in at the provider boundary; declared where `scripts/test_outcome.sh` is, by its
name and in `scripts/tests-map.txt`) — a round end and not a run end; the message accepted exactly once; the first request's messages a
byte-identical prefix of the continuation's, read from what the provider was shown; `close` then `outcome`; a closed journal and one with a
call in flight refused with no model call; and off, the run ending as before. The golden transcript pins the new command lines
(`scripts/golden/cli.txt`).

## Landed (2026-11-11, the pool's step 2): a task's repair rounds are ONE session

Behind the host profile key `sessions` (default absent/`0`: `pool/claim`'s flag-off path is byte for byte the one it had): round 1 runs
under `LUNG_SESSION=1`, a repair round continues the SAME journal with `scripts/task --continue` → `lung-agent --continue JOURNAL
--message-file PATH` (the failure WHOLE: a typed header — the kind of round and the lander's exit code — then the lander's COMPLETE
output, never a digest; the command line cannot hold it, so a file carries it), and the harness writes the run's end once with
`lung-agent close JOURNAL --outcome-file PATH` at the terminal state. The journal is one file for the task (no `.rN` renaming) and the
item's outcome is the payload of its LAST round end, which `lung-agent round-end JOURNAL` prints (`LungSpec.SessionRound.roundOutcomeOf`; it
is a verb of its own, `LungSpec.Cli.roundEnd`/`CliPlan.roundSay`, because `outcome` reads the run's end and `round-end` the round's).
The spec of these rules is `spec/LungSpec/PoolSession.lean` (the switch, the shapes of a round and of the whole failure, and what
`close` is asked for; it PROVES statements about that typed data and nothing about the shell) and the reader is
`LungSpec.SessionRound.roundOutcomeOf`; the boundary check that the shell does what they state is `scripts/test_pool_claim.sh`. The
digest of `rounds.txt` is written and read in the flag-off path only, and is deleted when a canary host proves this one. The tests of it: `scripts/test_session.sh` (`round-end` and `close`) and
`scripts/test_pool_claim.sh` (a whole run under the key: two rounds, the prefix, the whole failure, one journal, one run end).

## Order (proposed)
(1) the Session spec: an ended journal accepts an appended message and continues, the prefix intact; (2) `--continue` in the agent, and the pool's repair rounds become a session (this removes the digest and its truncation); (3) the Effort and registry spec; (4) the Principles, Finding and Verdict spec; (5) the review hook in the lander (vbm-land, generic); (6) the reviewer profiles. Replay a reviewer on the known defects (the Inbox file of `fb207b2`, the #146 theorem) before (5), as evidence.
