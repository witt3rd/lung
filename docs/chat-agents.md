# Building a chat on lung: the recipe, the contract, and what the first one taught us

Status: design note and best practice, 2026-11-20. Written after the first lung chat ("Ask Loamis": a drawer in the Loamis console that talks to a lung agent over the repository) was built across three projects (Loamis, lung, the vbm libraries) and run for real. Everything marked MEASURED was run against the real agent; everything marked QUEUED is an item in the pool. The decisions behind it are in the Loamis repository (`docs/decisions/0006` and `0007`).

## 1. What a lung chat is
A chat is not a new kind of agent (decision 0028: there is one core; a role is data). It is **one lung session, one journal, resumed once per message**, plus a way for a person to read what the journal records.

    browser/page ──▶ proxy ──▶ gateway ──▶ lung-agent  (one process per message, never two at once per session)
         ▲                                     │ writes
         └──────── typed events ◀── lung-agent chat-events JOURNAL --after N ◀── the journal (append-only, hash-chained)

- The agent process lives for one turn. The journal is its memory (`--continue` replays it).
- The page shows what the **journal** says, through a typed reader. Nothing reads the agent's text or its stdout to decide or show anything.
- The gateway is a **boundary**: it routes messages and relays events. It decides nothing (a different correct gateway must not change what the chat does).

## 2. The recipe (MEASURED)
First message of a session, in the working copy the agent should read:

    LUNG_SESSION=1  LUNG_JOURNAL=<session>.jsonl  LUNG_ORIENT_FILES=<disposition>.md \
    LUNG_MODEL=<route>  LUNG_CALLS_PER_HOUR=<n>  LUNG_WALL_SECONDS=<n>  [LUNG_PRICE_IN/CACHED/OUT=<$ per Mtok>] \
    lung-agent "<the person's message, and only that>"

Every later message: the same environment, then

    lung-agent --continue <session>.jsonl --message "<the person's message>"

What the page reads, at any time, while the turn runs or after:

    lung-agent chat-events <session>.jsonl --after <last seq seen>      # JSON lines, see section 3

| setting | why it must be so |
|---|---|
| `LUNG_SESSION=1` | Without it a turn ends with no round end in the journal, and `--continue` is refused ("has a call in flight"). With it the agent has a `finish` tool and every turn ends with a typed round end. |
| `LUNG_JOURNAL` on **every** turn | Without it a continued turn writes its scratch file (`lung-agent.journal.py`) into the working directory and dies with `permission denied` if that is read-only. |
| `LUNG_ORIENT_FILES=<file>` | The agent's disposition goes into its **system text**, recorded once in the journal (`docs/instructions.md`). Never prepend it to the person's message: the first `user` event would then contain the whole disposition and a page would show it as the person's question. |
| the same environment on every turn | The journal does not record the profile (decision 0030, "Open": the model, tools, prices and orient files are re-read from the environment on a wake). A different environment on turn 3 is a different agent. |
| `LUNG_PRICE_*`, no `LUNG_SPEND` | Lung prices a call only from the route's prices, and the money fuse is opt-in. To **account without limiting** (decision 0007 of Loamis) give the reader the prices and leave the fuse off. |
| a read-only working copy | The agent's workspace is writable by design (workers edit files). Read-only is by file permissions on a clone (`chmod -R a-w`), an honest but weak barrier; a jail mount is the strong one. |

## 3. The typed event contract (the journal read as a conversation)
`LungSpec.ChatTrace` (`spec/LungSpec/ChatTrace.lean`) reads the journal's records into events, one JSON object per line, `seq` counting from 1:

    user {text} · thinking {text|null, tokens|null} · toolCall {id, tool, input} · toolResult {id, ok, output, size, pointer|null}
    assistant {text} · usage {promptTokens, cachedTokens, outputTokens, spentPico: "<decimal>"|null}
    turnEnd {outcome: answered|failed|aborted, reason|null} · refusal {reason} · notice {text}   (notice: QUEUED)

Proved (and the reason a page can trust it): **order** follows the journal; `seq` equals position (so a reload asks for `--after N` and gets exactly the rest, with no duplicates); **append-only** (a longer journal never changes events already seen: so it is safe to read a live journal); a `turnEnd` comes only from the journal's typed outcome record, never from text. A page must tolerate a replay (ignore a `seq` it has) and a gap (note it, apply it).

## 4. Design rules, each with its reason
1. **Typed, never parsed.** The agent's stdout is prose (`[core] python call 0 -> 5693 chars`); parsing it is a heuristic. The journal is the data. If a fact the page needs is not in the journal, the reader says `null`; it never guesses.
2. **The gateway decides nothing.** Settings are the operator's, a missing one is a refusal naming it, no number of ours (no defaults). It starts one process per message, stops it by the pid it started (never a pattern kill), and keeps the agent's output in a log file for the operator, never for the page.
3. **One turn at a time per session.** A second message while one runs is refused (409), not queued behind a lock.
4. **Accounted, not limited.** Spend accounting is always on (a priced usage per call, a ledger line per turn); limits are only the ones that protect the machine (wall time, calls per hour, lung's refusal of a third identical tool call). The operator who starts the gateway is accountable for its cost.
5. **Interaction is a state machine, presentation is data** (Loamis decision 0004): the drawer's open/closed and the turn's lifecycle (not connected, idle, sending, streaming, failed) are a Lean machine with safety theorems (no send when not connected or empty; closing the drawer does not stop a running turn; one turn in flight). The page is thin.
6. **Not connected is a state, not a dead input.** When no gateway is configured the page says so and how to connect.
7. **Read-only by default.** A chat's agent may not change anything; when a change is wanted it names the task to send (changes are items through the inbox, never a back door).

## 5. Gaps found, and where each was closed
| gap | found | project | status |
|---|---|---|---|
| no typed reader of the journal as a conversation | design | lung | `LungSpec.ChatTrace` + `lung-agent chat-events` landed |
| the last proof (`bodies_end`) exhausted the worker's money; the file was recovered from the kept patch and landed without it | build | lung | recovered and landed; proof landed as its own item |
| the harness's reminder (`[The run is not over until you call finish ...]`) is delivered on the owner's channel, so the reader reports it as a user message and miscounts turns | first live run | lung | QUEUED (`notice` kind, uses the journal's own reminder classification) |
| usage is priced only under spend control, so a chat's cost is always `null` | first live run | lung | QUEUED (the reader prices from `LUNG_PRICE_*`, reusing the spend function) |
| a plain-text reply with no `finish` is recorded `noFinish` as the RUN's end after one reminder, and `--continue` refuses a closed run: a forgotten `finish` kills the chat though every answer was right | first live run | lung | QUEUED (`LUNG_REPLY_ENDS_ROUND`: a conversational reply ends the round as `finish done`) |
| `lung-agent chat-events` on a missing journal ends in `uncaught exception` instead of a typed refusal | first live run | lung | OPEN (note, not queued) |
| `--continue` with no `LUNG_JOURNAL` writes scratch files into the working directory instead of beside the journal it was given | first live run | lung | worked around in the gateway; OPEN as a smell |
| the gateway did not set the session switch, the journal on every turn, or the disposition as instructions | first live run | Loamis | QUEUED (the gateway item) |
| the disposition was prepended to the first message and showed as the person's question | first live run | Loamis | QUEUED (same item) |
| the page's decoder is fail-closed, so a new event kind shows as an error until the web side knows it | design | Loamis | QUEUED with the reader change; see the lesson below |
| a stray "Ask" button on the landing page linked to a page that did not exist | review | Loamis | fixed; the link test now fails on a dead link and on an area link where an item link belongs |
| the pre-wired gateway tests passed while the first real conversation failed on its second turn | first live run | Loamis | see the lessons: the fakes encoded my assumptions |
| boundary tests (`test_today.sh`, `test_affects.sh`) existed but ran nowhere | review | Loamis | wired into Tier 1 |
| 25-minute Tier 1 from a hand-copied "warm" directory and several heavy Lean builds at once | owner report | Loamis (and the lander: vbm-land) | Lake's content-addressed artifact cache plus one build at a time per host (Loamis decision 0069): 1,532 s to 85 s |
| the agent's view of the live snapshot is a copy of the files at set-up time | first live run | Loamis | OPEN (the read-only clone needs refreshing: a refresh command run before a first turn) |
| prompt-cache hit rate was 0 percent on this route | first live run | lung | OPEN (not investigated) |

## 6. Lessons (the transferable part)
1. **Run the real agent by hand before you brief a worker.** Four defects (no session switch, no journal on turns two and later, the disposition shown as the question, no cost) were invisible to the hermetic tests because the fakes encoded the same assumptions as the code. Do one real conversation first and record its journal; make that journal a test fixture.
2. **A fake must mirror the real contract, not your idea of it.** Record real journals and real event streams as fixtures; a fake agent that prints what you expect proves only that the gateway agrees with you.
3. **A contract between a producer and a consumer needs a drift check, not a hope.** Twice the page and the binary that feeds it were out of step (a field the page required that the old binary did not write; an event kind the decoder did not know). A fail-closed decoder is right (a clear error beats wrong data) but the producer and consumer should agree at start-up (a contract version or a conformance run), and a new event kind needs the consumer's change queued with the producer's.
4. **Split proof-heavy items from the definitions.** The item that defined the reader and proved nine theorems ran out of its money ceiling on the last proof. Items that read a real format AND prove properties of it are two items. When a worker dies late, the kept patch holds the work: recover it, compile it, land what is sound, and queue the rest with the exact statement and where the proof failed.
5. **Link and contract tests belong in the gate.** A page may not link to a place that does not exist, and an item must link to ITS page, not to the area's overview: both are checked against the real routes and the real data.
6. **A test that runs nowhere is not a test.** Check that the boundary tests are called by the gate.
7. **Measure before you size a cache or a limit.** The slow landing was one module taking 1,441 s under memory pressure, not "the proofs are slow": it took a profile per module to see it.
8. **Hand-writing is the exception.** When a worker dies and the owner needs the result now, do it by hand, say so plainly, and queue the remainder as an item.

## 7. Definition of done for a chat
A chat is not done until a person (or a script) has had a REAL multi-turn conversation through the page and the following hold: the first answer cites files it actually read; a follow-up keeps its context; the person's message is shown as written (no disposition, no harness text as the user); every turn ends with a typed outcome (`answered`) and none is `failed` for a forgotten `finish`; the cost of each turn is in the ledger as a priced amount, not `null`; closing the drawer mid-answer does not stop it and the badge shows; a page reload replays the conversation without duplicating; stopping a turn stops the process by its pid; with no gateway configured the page says so; the agent cannot write to the working copy (try it).

## 8. Open questions
- Memory across sessions (an identity, decision 0028: a name for a memory): today a session is a journal and a new conversation starts empty.
- Whether the chat should let the agent send an item (a change request) itself, with the reader's confirmation (the Loamis Action machine exists for that).
- Making the profile part of the journal (decision 0030, "Open"), so a wake cannot run under a different environment.
