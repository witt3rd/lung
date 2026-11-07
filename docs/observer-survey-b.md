# Observer Survey B

## 1 What the pinned vbm-sse and vbm-journal libraries in .lake/packages expose

**vbm-sse: not found.** `lake-manifest.json` pins five packages — `vbm-context`, `vbm-journal`, `vbm-llm`, `vbm-json`, `vbm-simd` — and `.lake/packages/` holds exactly those five. No `vbm-sse` (or `vbm_sse`) name appears anywhere in the repo. SSE exists only as a *client-side parser*: `impl/Lung/Native.lean` (`streamReply`, over the `data: ...` / `[DONE]` chunks of a provider stream), not as a server that serves events.

**vbm-journal** (`VbmJournal/`, plus the unlinked `VbmJournalProofs/`): append-only JSON-lines journal with a hash chain, a signature file and crash recovery.
- `Basic`: `Body`, `Entry`, `Params` (+`ofLists`), `lineOf`, `frame`, `headFrom`, `sealAll`, `encodeFrom`, `parseLines`, `verifyFrom`, `Read`, `read`, `verifyB`, `readB`, `openStep`, `openCalls`, `settleEntries`.
- `Machine`: `Effect`, `Mode`, `St`(+`init`), `Event`, `commitPlan`, `recoverPlan`, `step`, `recoverPlanB`, `stepReplyB`.
- `Driver`: `Shims` (`write`, `fsync`, `fsyncDir`, `readAll`, `truncate`, `putSig`, `getSig`), `Shims.perform`/`runPlan`, `ack`, `driveRaw`, `guarded`.
- `Real` (`Shims.real`, `Params.real`, `@[extern]` `realWrite`/`realFsync`/`realFsyncDir`/`realTruncate`/`realReadFile`/`realReplace`), `Sim`, `Sig` (`macMsg`, `verdict`, `Sig.make`), `Sha256` (`sha256`, `hmacSha256`), `Json` (`jEnc`, `jDec`, `jDecB`, `jInput`, `jLink`, `Params.jsonl`), `Scan` (`findByte`, `splitSpB`), `World`, `Concrete`, `Examples`.
**Can either serve events or follow a file? No to both.**
- Serving: nothing here listens on a socket, holds a subscriber or writes an HTTP/SSE frame; the journal is written by the local writer process only.
- Following: there is no tail/watch/offset API. Every shim takes a path and opens and closes it per effect (`Real.lean`), and `readAll` returns the **whole** file; `Basic.read` verifies from `genesis` and returns the entries plus the dropped torn tail. A follower would have to re-read the file and re-verify it, or be built on `readB`/`Scan.findByte` (a byte-offset scanner over a flat buffer) — a read path exists, a follow path does not.

## 2 What substrate/http.c does; listening-socket, server or Postgres wire code

**`substrate/http.c`** (the only file in `substrate/`) is a **client only**: one HTTP/1.1 request/response over TLS.
- Exports `lung_http_request(method, url, bearer, headers, ctype, body, timeout_ms, cancel_fd)` (GET or POST; extra header lines; bearer token; returns the body or `lung:<tag>:<retry_ms>:<msg>`), `lung_cancel_new` (an eventfd), `lung_cancel_fire`, `lung_cancel_close`.
- Internals: `parse_url`, `has_ctl` (rejects control bytes in url/credential/header), `tcp_connect` (outbound `socket`+`connect` via `getaddrinfo`, `SOCK_STREAM|SOCK_CLOEXEC`), `tls_start` (OpenSSL, TLS ≥ 1.2, peer cert + hostname verified), `conn_write`/`conn_read`, `wait_fd` (poll with a silence deadline and the cancel fd), `dechunk`, `dec_ll`, `ci_prefix`.
- Bounded and fail-loud: `MAX_RESPONSE` 64 MiB, `MAX_ERR` 200, no redirects/proxies/cookies/keep-alive/compression, `Retry-After` honoured capped at 120 s, and the SSE deadline trick — in a `text/event-stream` only a `data:` line restarts the silence deadline (a comment-only stream times out).

**Listening socket / server: not found.** No `listen(`, `accept(`, `bind(`, `SO_REUSEADDR` or server loop anywhere in `substrate/`, `impl/`, `spec/`, `scripts/` or `pool/`. The only `socket(` call is http.c's outbound connect. Lung dials out; nothing dials in.

**Postgres wire code: not found.** No `libpq`, `PQconnect`, `pgwire` or hand-rolled protocol anywhere, and no C beyond `substrate/http.c` and `scripts/fgate-shim.c`. The pool reaches Postgres as a **subprocess**: `pool/lung-q` shells out to `psql` and passes every value as a psql variable (`scripts/test_pool_q.sh` pins that values are never spliced into the SQL text); `pool/conformance.sh` (Tier 2, needs docker) runs the port laws against a real Postgres + pgmq.

## 3 The pool database schema in `pool/sql`: queue state, running items, outcomes

Four files: `pgmq.sql` (the pgmq extension, vendored plain SQL), `lung.sql` (the lung layer over it), `grants.sql`, `producer-role.sql`. A **queue is a pgmq queue** (`pgmq.meta`: `queue_name`, `is_partitioned`, `is_unlogged`, `created_at`); its messages live in `pgmq.q_<queue>` (`msg_id`, `read_ct`, `enqueued_at`, `last_read_at`, `vt`, `message`, `headers`), finished ones in `pgmq.a_<queue>` (+`archived_at`). Queue names: `pool`, `steer`, `inbox_<instance>` (`lung.open_queue`).

**lung's own three tables** (the state a follower wants):
- `lung.sent(q, id, sender, at)` — PK `(q,id)`: an id outlives its message; send is idempotent forever.
- `lung.hold(q, msg_id, gen, host, at)` — PK `(q,msg_id,gen)`: **who held which delivery**; `gen` = pgmq's `read_ct` = the fencing token, `host` = `lung.host()` (the LOGIN role, `h_` stripped). This is the running-item table: a row means "host X took delivery gen of msg_id".
- `lung.outcome(q, msg_id, gen, host, body, at)` — PK `(q,msg_id)`: the **terminal** record, `body jsonb` the outcome object (`{"outcome":"cancelled"}` for a withdrawn item), and `pgmq.a_<q>` keeps the payload.

**Six host verbs** (`grants.sql`: `lung_host` gets exactly these; `lung_door` gets `send` only; `lung_admin` gets all; `lung_view` reads the tables): `send(q,id,body,delay)` → msg_id or null, `claim(q,id,lease)` → `(msg_id, gen, body)`, `renew(q,msg,gen,lease)` → bool (fenced by gen+host), `finish(q,msg,gen,outcome)` → bool (writes `lung.outcome`, archives), `snapshot(q)` → `(msg_id, gen, visible, exhausted, host, enq_at, vt_at, db_now, body)` for **every live message**, `outcomes(q)` → `(msg_id, id, gen, host, at, body)` for every finished one. Admin: `cancel`, `release`, `open_queue`, `close_queue`.

**What shows running vs queued vs done:** queued/live = `pgmq.q_<q>` (and `snapshot`'s `visible`/`vt_at`); running = the `lung.hold` row whose `gen` equals the live `read_ct`; done = `lung.outcome` + `pgmq.a_<q>`. `exhausted` is **derived** (`read_ct > message->>'retries'`), never written. Priority, aging, dependencies and labels are not in SQL: they are the client-side `choose`.

## 4 Any existing redaction or secret stripping in `spec/` or `impl/`

**Yes — a proved, word-level redaction, in two layers.**

- **Generic core, `spec/LungSpec/Redact.lean`**: `redact (secret : α → Bool) (mask : α) (c : List α)` — replaces a secret unit by the mask, never drops. Theorems: `redact_length` (never drops, never grows), `redact_clean` (no secret survives, given `secret mask = false`), `redact_idempotent` (twice is once), `redact_nonsecret`, `redact_noop`.
- **By shape, `spec/LungSpec/Policy.lean`**: `mask := ""`, `hasSub`, `secretWord` (length ≥ 20 **and** containing `sk-`, `ghp_`, `AKIA`, `xox`, `eyJ`, `tid=`), `mask_clean`, `redactText` (split on spaces, redact, rejoin).
- **By exact value, `spec/LungSpec/ReasoningText.lean`**: `secretName` (a name holding KEY/TOKEN/SECRET/PASSWORD/PASSWD/CREDENTIAL), `usable` (≥ 8 chars, not a piece of the mask), `secretValues` (the run environment's), `knownWord`, `secret`, `redactWords`, `clean`; `clean_nil` proves that with no known value `clean` *is* `Policy.redactText`, plus `redactWords_clean`/`_length`/`_idem`.

**Where it runs in `impl/`**: `Lung.Store.put` (`impl/Lung/Store.lean`) — the one door into the out-of-line store applies `LungSpec.Policy.redactText` before appending and before the write-ahead journal record; `Lung.Store` also builds the run's value list as `ReasoningText.secretValues (environ ++ [("KEY", key)])`, so the reasoning log is cleaned by shape *and* by exact value (`Lung.Reasoning.Cfg.vals`). Also `Lung.RoleQueueCheck` (the old append path) and `Lung.Sim` use `redactText`.

**What is not covered (say so):** redaction is a heuristic, and the spec admits it — `spec/LungSpec/Ledger.lean` lists "no-credential-in-a-committed-file" as only `.partly`, "redaction is a heuristic (Redact); the env-name rule is a convention". A secret with no known shape, not in the environment, and containing a space is not masked.
