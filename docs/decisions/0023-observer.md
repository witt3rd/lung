# 0023 Observer: watch the queue and live agents, read-only

## Status

decided (docs only; nothing is wired by this change). Facts are from `docs/observer-survey-a.md` (usage, watch, ls, journal, cost) and `docs/observer-survey-b.md` (packages, `substrate/http.c`, the pool schema, redaction); that is the evidence base, and where the surveys say a capability is absent this decision treats it as absent.

## Context

People want to see what the pool is doing: which items are queued, which are held, who holds them, what finished, what each live agent is spending in time and tokens. Today that view exists only as three terminal commands and a journal:

- `lung-agent usage JOURNAL` prints the rows of `spec/LungSpec/CallNumbers` (`recsOf`, `rows`, `Totals`, `render`).
- `lung-agent watch ARG [FROM]` prints `spec/LungSpec/CliPlan.watchSay from_` — one line per journal record from `FROM`, the record's compact JSON cut at 200 characters.
- `lung-agent ls` prints the rows of `LungSpec.Heartbeat.report`, a `Heartbeat.View` per index entry (beat from `readBeat` on `<journal>.beat`, `lockHeld` from `Jnl.writerLive`); exit 1 when a row alarms (`lsExit`).
- The queue side is the pool database (`pool/sql`): `snapshot(q)` and `outcomes(q)` are the two read verbs, and `lung.sent`/`lung.hold`/`lung.outcome` are the state; `running` is the `lung.hold` row whose `gen` equals the live `read_ct`, `done` is `lung.outcome` plus `pgmq.a_<q>`, and `exhausted` is derived, never written.

The surveys bound what can be built from here, and each boundary shaped this decision:

- **There is no server anywhere.** `substrate/http.c` is a client only: `lung_http_request` dials out over TLS and nothing binds, listens or accepts; there is no `listen(`/`accept(`/`bind(` in `substrate/`, `impl/`, `spec/`, `scripts/` or `pool/`. Lung dials out; nothing dials in.
- **There is no SSE server.** No `vbm-sse` package exists (the pins are `vbm-context`, `vbm-journal`, `vbm-llm`, `vbm-json`, `vbm-simd`); SSE appears only as the client-side `data:`/`[DONE]` parser in `impl/Lung/Native.lean`.
- **There is no follow.** `vbm-journal` has no tail, watch or offset API: every shim opens and closes per effect and `readAll` returns the whole file, so a follower today re-reads and re-verifies the whole journal. A byte-offset read exists (`readB`, `Scan.findByte` over a flat buffer), a follow path does not; the C shim set (`write`, `fsync`, `fsyncDir`, `truncate`, `readAll`, `replace`) has no `read_from (path, offset)`.
- **There is no Postgres wire code** (`libpq`, `PQconnect`, `pgwire`, nothing). Postgres is reached as a subprocess: `pool/lung-q` shells out to `psql` with every value passed as a psql variable, and `pool/conformance.sh` (Tier 2, docker) runs the port laws against a real Postgres + pgmq.
- **There is no money anywhere.** No price table, rate or currency field exists in `spec/`, `impl/`, `substrate/`, `scripts/` or `docs/`. What exists is a token *weight*: `Policy.weightedCost` with `outputWeight := 4` (uncached prompt 1, cached 1/10 rounded up, completion 4), stored as the record's `units`, and `Agent.charge` debits `budget - max 1 usage`; `impl/Lung/Limits.lean` prints "cost units", a ratio of what the budget charges, not a cash figure.
- **Redaction exists and is proved.** `spec/LungSpec/Redact.lean` is generic (`redact`, `redact_length`, `redact_clean`, `redact_idempotent`); `LungSpec.Policy.redactText` masks by shape, `LungSpec.ReasoningText.clean` by exact value; `Lung.Store.put` is the one door that applies it. It is a heuristic and `spec/LungSpec/Ledger.lean` admits so — "no-credential-in-a-committed-file" is only `.partly`.

What must not happen: a second implementation of the numbers. The usage rows, the watch lines, the heartbeat rows and their exit codes are already `spec/`, with proofs; a viewer that recomputes any of them in Rust, in C or in a second Lean module splits the source of truth that the whole verification story rests on.

### Libraries beyond lung

`witt3rd/vbm-sse` is a verified SSE stream **reader** (HTML Standard 9.2.5 and 9.2.6, with proved chunk invariance) with C, WebAssembly, Python and Rust bindings. It is not pinned here (`lake-manifest.json` pins five libraries) and it has no server side. So: the Rust GUI consumes the observer stream through vbm-sse's generated Rust bindings, never a hand-written parser; lung's own client-side parser (`streamReply` in `impl/Lung/Native.lean`) is a candidate to replace by the pinned library — a later, separate change that would lower handler mass. The observer still emits its own events.

## Decision

**1. The observer is Lean, in lung, and it is specified first.** A `spec/LungSpec/Observer.lean` defines the view model: queue rows (from `snapshot` and `outcomes`: msg id, id, gen, host, visible, vt, exhausted, enqueue time, outcome body) and per-host summaries (workers, live agents, per-agent totals) plus aggregates over them. It **reuses** `CallTotals`/`CallNumbers` (`Totals`, `Totals.share`, `hitPct`, `rows`, `render`), `Heartbeat` (`View`, `report`, `state`, `alarm`) and `CliPlan.watchSay` for the journal lines; it never re-derives what they prove, and it adds no second notion of a call, a wall time, a share or a beat. Theorems land with it in the same slice — at minimum that a view model row set is a function of its sources, that aggregates are sums over the rows, and that redacting the output never changes its length (via `redact_length`) and never leaves a masked unit.

**2. Three ports, contract-first.** Each is a contract in `spec/` with at least one implementation in `impl/` and a conformance suite that any compliant implementation must pass. The core names no concrete backend for any of them — in particular no Postgres (decision 0007 §11, invariant 3):

- `QueueSource` — the read side of the pool: rows of live items (`snapshot`) and of finished items (`outcomes`), as data. The **core names no Postgres**: no table, verb, SQL, role or connection string appears in a spec type. The first implementation is the existing psql route (`pool/lung-q`'s subprocess discipline: values as psql variables, never spliced into SQL text), which needs no new C.
- `JournalSource` — read a journal, and **follow it from an offset**: `read_from (path, offset)` returning the bytes after `offset` plus the new offset, so a follower re-verifies only the new lines instead of the file. Today the absence is honest: the capability is not hidden anywhere (survey A §2, survey B §1).
- `ObserverTransport` — serve the view model as JSON and as SSE (`text/event-stream`), from a listening socket. Client-side SSE parsing already exists in `impl/Lung/Native.lean`; a *serving* path does not.

Each suite is a real test in the existing shape (`scripts/test_*.sh`, ran-evidence), so it states how many cases it ran. `JournalSource`'s and `ObserverTransport`'s prove their laws with no external process (a scratch file, a loopback socket). `QueueSource`'s laws are pure functions of the rows it returns; against a real database they are exercised the way the pool is already exercised, by `pool/conformance.sh` (Tier 2, docker), not by a new Tier 1 dependency.

**3. New C boundary only for what is missing, each with a trust-ledger entry.** Exactly two additions to `substrate/`, and both are boundaries, not decisions: a **listening socket** (bind, listen, accept, close on a loopback/tailnet address; the framing and the policy stay in Lean) and **`read_from (path, offset)`** for the journal. Each gets its row in `docs/trust-ledger.md` and passes `scripts/trust-ledger-check.sh`; neither decides anything the spec could decide. Where the journal shim lives decides nothing: the shims are the pinned `vbm-journal`'s (`native/vbm_journal.c`), so a `read_from` there is also a pinned-library change (`scripts/pinned-lib.py`, `scripts/pinned-libs.lock`, a new hash line); if it cannot land in the pin, the same shim lands in lung's `substrate/` and `JournalSource` adapts, with the same laws either way. Nothing else in C: in particular the Postgres read goes through the existing psql route first, and a wire client is not authorised by this decision.

**4. Money is data in a port, never spec arithmetic.** A price table (provider, model, currency, per-unit rates) is **DATA** supplied to a port; the spec computes a *display* amount as a pure function of the table and the record's existing token counts. `units` stay exactly as they are: `weightedCost`'s prompt-token equivalents and `Agent.charge`'s budget are untouched, no theorem changes, and no cash figure ever feeds a decision, a budget or a guard. If the table is absent the observer shows units and says so.

**5. Redaction at the observer output.** Every string the observer emits passes `LungSpec.Policy.redactText` (by shape) and `LungSpec.ReasoningText.clean` where the run's known values are available (by exact value), on top of `LungSpec.Redact`'s proved core — applied at the output edge, after the view model and before the transport, so JSON and SSE are both covered. The surveys' limits are stated in the doc, not glossed: a secret with no known shape, not in the environment, and containing a space is not masked. The generic core (`Redact`) is a **candidate to extract to a `vbm-*` library once a second consumer exists** — not now, and not by this change.

**6. Topology: one observer per worker host, one central queue read.** Each worker host runs an observer that follows its own journals (agents live there) and reports its per-host summary; the queue is read once, centrally, where the Postgres credentials are. Tailnet only: the listening socket is reachable from the tailnet and from nowhere else. **Read-only, no controls in v1**: no cancel, no release, no retry, no steering from the GUI — those remain queue verbs held by their owners, and a viewer that could act would be deciding.

**7. The GUI is Rust, outside lung, and it only renders.** The Rust GUI lives in its own repo or its own cargo root, never in this tree, and it holds **no logic**: no aggregation, no formatting rules that the spec owns, no redaction of its own. Its types are generated from the Lean wire schema (the JSON emitted by `ObserverTransport`), so a change to the view model is a type error in the GUI rather than a silent divergence. It speaks to `ObserverTransport` and nothing else.

## Consequences

- The numbers people watch keep one source of truth: the GUI shows what `usage`, `watch` and `ls` already say, because the view model calls the same spec functions.
- Two new C boundaries widen the trusted base; the ledger carries them, and the listening socket becomes the first inbound surface lung ever has — a conformance suite plus a tailnet-only bind is the mitigation, and the fact is recorded rather than implied.
- Following a journal becomes cheap (new bytes only), which is a prerequisite for a live view; today's whole-file re-read stays correct but is too expensive to poll.
- The psql route costs a subprocess per queue read. Acceptable for a viewer; if it stops being acceptable, a `QueueSource` implementation may change without touching the spec — that is what the port is for.
- Money appears on screen for the first time, and only as a display over a data table; the budget semantics are unchanged, so no proof and no guard moves.
- Redaction is a heuristic at the output edge: the observer will not leak what the store would not, and will not catch what the store would not.
- The spec change lands first and unwired (imported by no `impl/`); the binary arrives behind a flag defaulting **off**.
- A follow-read that lands in the pinned `vbm-journal` moves a hash that `scripts/pinned-lib.py` verifies; that ledger is part of the change, not an afterthought.
- A Rust GUI in another repo cannot be gated by Tier 1 here. The wire schema is the contract, and the GUI is the consumer that keeps the schema honest.

## Slices

1. **Unwired spec.** `spec/LungSpec/Observer.lean`: the view model (queue rows, per-host worker and agent summaries, aggregates) plus the wire schema, reusing `CallTotals`, `CallNumbers`, `Heartbeat` and `CliPlan.watchSay`; the three port contracts (`QueueSource`, `JournalSource`, `ObserverTransport`); the redaction at the output edge; theorems for rows, aggregates and redaction. Imported by no `impl/`.
2. **Follow-read in `vbm-journal`.** `read_from (path, offset)` — the C shim, its trust-ledger entry and (when it goes into the pin) its pinned-library line, the Lean `Shims` extension, `JournalSource`'s first implementation, and the conformance suite: read from 0 is `readAll`; read from an offset equals the tail of `readAll`; a torn tail is dropped as `Basic.read` drops it; the chain verifies over the increments.
3. **Observer binary behind a flag default off.** The listening socket and its ledger entry, `ObserverTransport` serving JSON then SSE, `QueueSource` over the psql route, one observer per worker host with the central queue read, tailnet-only.
4. **The GUI.** The Rust renderer in its own repo or cargo root, types from the Lean wire schema, rendering only, no controls in v1.

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
