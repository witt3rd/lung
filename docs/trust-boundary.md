# Trust boundary

Everything the proofs *assume* and do not prove. Changes are spec-level (locked, CODEOWNERS).

| Component | Where | What we assume | Plan |
|---|---|---|---|
| Error classification | `substrate/http.c` tags, `Lung.classifyError` | HTTP status / transport condition is mapped to the right `ProviderClass` (401/403 auth, 402 quota, 429 rate limit with `Retry-After` capped at 120 s, 5xx overloaded, context-overflow text on 4xx, ...). A misclassification changes only retry vs stop, never safety. | Table-driven tests against recorded provider responses. |
| Retry jitter and sleep | `impl/Lung/Main.lean` | The runtime sleeps the spec's `delayMs` with 80-120% jitter, never above `max delayMs 120000`. | Move into the scheduler. |
| C23 HTTP client | `substrate/http.c`, `impl/Lung/Http.lean` | One POST per call over TCP; TLS (OpenSSL 3.6, statically from the Lean toolchain) >= 1.2 with peer certificate and hostname verified against the system CA bundle (`SSL_CERT_FILE` or `/etc/ssl/certs/ca-certificates.crt`); hard overall deadline; response bounded (8 MiB); chunked and Content-Length bodies decoded and checked for truncation; non-2xx is an error; CR/LF in url/credential rejected; no redirects, proxies, or keep-alive. DNS lookup (`getaddrinfo`) is blocking and outside the deadline. | `io_uring` completion loop (no blocking per agent); fuzz the response parser; replace blocking DNS. |
| `Lean.Json.parse` | `impl/Lung/Main.lean` | Total, returns `Except`; extracts `choices[0].message.content`. | Verified JSON parser (adversarial input). |
| Payload store | `impl/Lung/Main.lean` | Handle -> string map, append-only, in the driver. | Out-of-line context store with journal. |
| Synchronous driver loop | `impl/Lung/Main.lean` | Calls `llmComplete` exactly once per in-flight request after the HTTP call returns. (`Lung.llmComplete` is proven to refine the spec; the driver's *calling discipline* is the assumption.) | Move calls to worker threads; model the driver's obligation in the spec. |
| Journal file | `impl/Lung/{JournalIO,Durable}.lean`, `substrate/journal.c` | Write-ahead: each action is appended (one `write`, `fsync`, directory fsync on create) *before* it is applied. Every record carries a SHA-256 chain hash over the previous one: an edited, deleted, reordered or inserted record breaks the chain and recovery fails closed. A final fragment without a newline is a torn tail and is dropped (and truncated before appending). `Json.parse` is total. OpenSSL's SHA-256 and the kernel's `fsync` are trusted. The chain alone is tamper-*evident*: someone who can rewrite the whole file can re-chain it, so the head is also **signed** (see *Journal signature* below). | Anchor the signed head outside the machine; journal as the content store. |
| `inject` sender | `LungSpec.inject` | The caller vouches for `e.sender` (the principal/steward on whose behalf it injects). | Authenticated principal identity. |
| Call abort | `substrate/http.c`, `Main.lean` | A cancel fires a cancel eventfd; the substrate polls it with the socket and fails the call as `interrupted` promptly (the blocking `getaddrinfo` is the one stage it cannot interrupt). The spec does not depend on the abort happening: a call that returns normally still ends the agent `interrupted` (`cancelled_reports_interrupted`). Tool abort is still simulated. | Tool process abort; async DNS (S8). |
| Crash detection | `lung-agent --recover`, journal | A journal with a call in flight and no completion means the process died (write-ahead discipline). Recovery settles it as `interrupted`; the proofs assume the journal is intact (hash chain: S1-4). | Write-ahead claim with terminal records; supervisor-driven recovery. |
| Lean runtime / compiler / kernel | toolchain | Sound; extraction preserves semantics. | `leanchecker` replay in Tier 2. |

(Resolved: payloads are now `ref handle | status code`; the spaces are disjoint by construction.)

- **Redaction detector** (`Lung.secretWord`): the spec proves redaction is total, idempotent and replacing,
  but not that the heuristic recognises every secret. A credential that does not look like one passes.

- **Copilot credential** (`impl/Lung/Copilot.lean`, `substrate/http.c`): a long-lived GitHub token is kept at
  `~/.lung/oauth/github-copilot--<profile>.json` (dir 0700, file 0600, replaced whole; created empty and restricted
  before the secret is written) and exchanged on demand for a short-lived bearer that also names the API host. A token is
  never printed (`ToString Login` shows only its shape; errors name the fix, not the token). It is an unverified
  component: the spec does not prove it. Whether GitHub's terms allow a non-editor client to present an editor's
  identity is the owner's decision (rung's O18); pi does the same with the same app id and headers.
- **Extra request headers** (`lung_http_request`): header lines are validated in C (no control bytes, `Name: value`).

- **Python executor** (`impl/Lung/Python.lean`, `impl/Lung/guest.py`): the agent's general-purpose hand. Containment is
  bubblewrap: the host is read-only, `$HOME` is replaced by an empty tmpfs (no ssh keys, no lung/pi/rung/Copilot
  credentials, no Doppler config), only the workspace and the guest's state dir are writable, the environment is cleared
  (no `OPENROUTER_API_KEY`, no tokens), there is no network unless `LUNG_JAIL_NET` is set, and a strike over the timeout is
  killed. `--selftest` checks each of these on the real jail. Not proved: the jail is only as strong as bubblewrap and the
  kernel's namespaces; anything the workspace or an added read-only tree (`LUNG_JAIL_RO`) contains is visible to the model.
  The workspace must therefore be a throwaway git worktree, never a tree holding secrets.

- **Journal signature** (`impl/Lung/Sign.lean`, `lung_hmac_sha256_hex` in `substrate/journal.c`): the chain head is signed after
  every append, `HMAC-SHA256(key, "index:head")` into `<journal>.sig`, with a 32-byte key created at first use in
  `~/.lung/journal.key` (mode 0600, created empty and restricted before the secret is written; hidden from the agent's jail). A
  journal that was cut back below the signed point, rewritten with a consistent chain, or checked with another key is refused
  (fails closed; Tier 1 tests each). Records after the signed index (a crash between append and signature) are an unsigned tail:
  reported, accepted. An older journal with no signature is reported unsigned (`LUNG_REQUIRE_SIG=1` refuses it). This closes the
  "tamper-evident, not tamper-proof" gap *against anyone without the key*. It does not cover: a holder of the key (the key is the
  root of trust), deleting a journal whole, or anchoring the head anywhere outside the machine. The HMAC is hand-built from the
  EVP digest calls (RFC 2104, block 64); it is in the C substrate, so it is unverified code (CODEOWNERS covers `substrate/`).

## Closure (measured by `scripts/ClosureGate.lean`, Tier 2)
The premise of the project is that what executes is closed under the proofs. The closure gate walks every definition reachable from
`main` and classifies it: `spec` (a `LungSpec` definition), `refined` (an impl module with a refinement theorem, listed in
`scripts/closure-refined.txt`), `boundary` (an `@[extern]` of ours), `toolchain` (Lean's own, trusted) or **UNVERIFIED** (an impl
definition with no proof behind it). The first run (2026-11-02) found 386 unverified definitions against 163 spec and 13 refined, led
by `Lung.Main` (100), `Fleet` (48), `Chief` (34), `Copilot` (32), `JournalIO` (28), `Python` (24). The per-module count is the
ratchet in `scripts/closure-baseline.txt`: it may only fall, and the goal is zero (decision 0007).

**Correction (same day).** The first measurement undercounted: a `partial def` is an opaque constant whose body lives in
`<name>._unsafe_rec`, which the walk did not follow, so every partial function's callees were missed. With that fixed the
`lung-agent` figures are 168 spec, 13 refined, 406 unverified (baseline re-based). The new interpreter binary `lung-core`
(`Lung.Interp`, decision 0007) is measured separately: 99 spec and 152 unverified definitions, with the loop, the budget, the tool
checks, the pairing and the context all inside the proved step (`scripts/closure-baseline-core.txt`). Its unverified part is the
handlers (model call, Python jail, Copilot credential, limits discovery, the store and redaction) and the Native JSON codec.

**By mass, not count (docs/studies/lung-gates-audit.md).** A count of definitions is a count of rows, not of code. Measured in
expression nodes: `lung-agent` is 9% spec or refined (21.9k) against 232k unverified; `lung-core` is 24% (12.5k against 38.6k).
Outside Lean and outside these figures: the C substrate (522 lines) and the Python guest (427 lines). 40 of the 168 spec
definitions `lung-agent` reaches (17 of 99 for `lung-core`) are mentioned by no theorem statement: spec in name only.

**Handlers, and the journal step (2026-11-02).** A port implementation is classed `handler` (exempt from the unverified ratchet)
only when a generic conformance suite for its contract is recorded in `scripts/closure-handlers.txt`; otherwise it is unverified code
with a label. Today only the journal (`Lung.Jnl`, `Lung.JournalIO`, suite: `lung-core --selftest`) qualifies. Adding journaling and
recovery to `lung-core` raised its glue (the recovery code in `CoreMain`, `Interp.rebuild`) and re-based the ratchet upward, on
purpose and in this commit; it comes down when replay-from-journal and the settle step move behind the port and the spec.

**Steering step (2026-11-02).** `Lung.InboxPort` and `Lung.Inbox` (the directory layout) are handlers with a recorded suite. The
interpreter's polling and ack sequencing (`Interp.poll`, the `src` handling in `drive`) are glue: the decision they make is the proved
`intake`, the sequencing (record with the event, acknowledge after it is durable) is tested by the crash case in
`scripts/test_core_steer.sh`. The `lung-core` ratchet was re-based upward for them, in this commit.

**The finish gate (2026-11-02).** The verifier's *policy* is the machine's (`Verifier.lean`, proved); its *checks* are the handler
`Lung.Verifier` with a recorded suite (`lung-core --selftest`), which includes the regression for a reading artefact the old driver
had (a command that succeeded silently printed `[exit 0]` and was read as a failure). `Interp.runGate` only connects the port to the
jail and to git.

**One binary (2026-11-02).** `lung-agent` is the interpreter (`Lung.CoreMain`); the old driver is gone and the closure gate measures
this one binary: 182 spec, 68 handler, 346 unverified definitions; by mass 23.0k spec, 23.3k handler, 133.2k unverified (the unverified
part is dominated by `Fleet`, `Chief`, `Ledger` and the provider plumbing). `lung-sim` is a simulation of the verified actor runtime,
not the agent, and is not measured.

**Steward decisions moved to spec (2026-11-02).** `Fleet.lean` now parses, performs and words; the decisions are `Steward.verb` and
`Steward.memberDone`. The closure numbers do not fall yet (359 unverified definitions, mass 135.0k, up 1.8k from the glue that
converts between records and the spec's state, against 25.9k of spec): the saving comes when the task table stops being a file and
becomes a projection of the journal, and when the chief's decisions move too.

**Chief decisions moved to spec (2026-11-02).** `Chief.lean` (the impl) parses, performs and words; the decisions are
`LungSpec.Chief.verb`, `memberDone` and `resolve`. Closure: 220 spec definitions (30.1k mass) against 363 unverified (134.8k); the
unverified mass is flat (the conversion glue offsets the decision code that left), so the reduction still waits for the files
(`items.jsonl`, `tasks.jsonl`, the resolutions directory) to become projections of the journal and for the ledger backends to become
ports with a suite.

**Verb handlers (2026-11-02).** `Fleet` and `Chief` contain no decisions any more (they are `Steward.verb` and `Chief.verb`); what is left is
argument parsing, performing acts and wording, which is handler code with a suite that must exercise every verb (the closure gate
checks that each verb name appears in the recorded suite, and that Tier 1 runs it). The suite found a latent bug the day it was widened:
`rework_task` ignored `LUNG_CREW_CMD`. Handler mass (46.6k before, 82.3k now) is ratcheted too: a bigger trust boundary is a deliberate
re-base, not a drift. Unverified mass is 44.5k (it was 134.8k before today's extraction and suites).

**Closure, state of 2026-11-02 (end of day).** Every definition `lung-agent` executes is now spec (242 definitions, 31.7k expression nodes), a named
handler with a recorded suite that Tier 1 runs (393 definitions, 124.5k), our C boundary (4), the toolchain, or **unverified: 6
definitions, 2.6k nodes, all in `Lung.CopilotNet`** (the token exchange and the device login, which need the real GitHub service and
have no offline suite). What this does and does not say:
- A *handler* is code outside the proofs whose behaviour is pinned by a suite. The gate checks the suite exists, that Tier 1 runs it, and
  for the verb handlers that every verb is exercised; it does not check that the suite is *good*. "Exempt" means "named and tested", not
  "verified". The trust base is therefore the handlers (124.5k nodes, ratcheted) plus the C substrate plus Lean's compiler; the proofs
  cover the machine, the policies, the delegation protocols and the journal/inbox/gate/recovery laws (spec, 31.7k).
- The next reduction is of the handlers themselves: move what is still decision into spec (the task and item tables as journal
  projections, the ledger's work-tracker port, argument parsing and wording as total functions with exhaustiveness), and replace script
  suites by conformance suites inside `lung-check` where a contract can be stated once for any implementation.
