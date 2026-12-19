# Trust boundary

Everything the proofs *assume* and do not prove. Changes land like any other change.

| Component | Where | What we assume | Plan |
|---|---|---|---|
| Error classification | `substrate/http.c` tags, `Lung.classifyError` | HTTP status / transport condition is mapped to the right `ProviderClass` (401/403 auth, 402 quota, 429 rate limit with `Retry-After` capped at 120 s, 5xx overloaded, context-overflow text on 4xx, ...). A misclassification changes only retry vs stop, never safety. | Table-driven tests against recorded provider responses. |
| Retry jitter and sleep | `impl/Lung/ModelCall.lean` | The runtime sleeps the spec's `delayMs` with 80-120% jitter, never above `max delayMs 120000`. | Move into the scheduler. |
| C23 HTTP client | `substrate/http.c`, `impl/Lung/Http.lean` | One GET, POST or PUT per call over TCP; TLS (OpenSSL 4.1, statically from the Lean toolchain, compiled against the vendored 4.1 headers in `substrate/openssl-4.1/` and checked against the linked library at the first handshake) >= 1.2 with peer certificate and hostname verified against the system CA bundle (`SSL_CERT_FILE` or `/etc/ssl/certs/ca-certificates.crt`); deadline of silence (`timeoutMs` without a byte received ends the call; every byte read restarts it, in an event stream only a `data:` event: SSE comment keepalives do not); response bounded (64 MiB, `HttpExchange.budget`); chunked and Content-Length bodies decoded and checked for truncation; non-2xx is an error; CR/LF in url/credential rejected; no redirects, proxies, or keep-alive. DNS lookup (`getaddrinfo`) is blocking and outside the deadline. | `io_uring` completion loop (no blocking per agent); fuzz the response parser; replace blocking DNS. |
| `Lean.Json.parse` | `impl/Lung/Native.lean` | Total, returns `Except`; reads a plain answer's `choices[0].message.content` and folds a streamed reply's events. | Verified JSON parser (adversarial input). |
| Payload store | `impl/Lung/Store.lean` | Handle -> string map, append-only, in the driver. | Out-of-line context store with journal. |
| Synchronous driver loop | `impl/Lung/Interp.lean` | Calls `llmComplete` exactly once per in-flight request after the HTTP call returns. (`Lung.llmComplete` is proven to refine the spec; the driver's *calling discipline* is the assumption.) | Move calls to worker threads; model the driver's obligation in the spec. |
| Journal file | `impl/Lung/Jnl.lean` over the pinned `vbm-journal` (its `native/vbm_journal.c`; T33; lung has no journal C of its own) | Write-ahead: each action is appended (one `write`, `fsync`, directory fsync with the first record and after every recovery) *before* it is applied. Every record carries a SHA-256 chain hash over the previous one: an edited, deleted, reordered or inserted record breaks the chain and recovery fails closed. A final fragment without a newline is a torn tail and is dropped (and truncated before appending). `Json.parse` is total. The library's SHA-256 and file operations (T33) and the kernel's `fsync` are trusted. The chain alone is tamper-*evident*: someone who can rewrite the whole file can re-chain it, so the head is also **signed** (see *Journal signature* below). | Anchor the signed head outside the machine; journal as the content store. |
| `inject` sender | `spec/LungSpec/Journal.lean` (`inject`) | The caller vouches for `e.sender` (the principal/steward on whose behalf it injects). | Authenticated principal identity. |
| Call abort | `substrate/http.c`, `impl/Lung/Http.lean` | A cancel fires a cancel eventfd; the substrate polls it with the socket and fails the call as `interrupted` promptly (the blocking `getaddrinfo` is the one stage it cannot interrupt). The spec does not depend on the abort happening: a call that returns normally still ends the agent `interrupted` (`cancelled_reports_interrupted`). Tool abort is still simulated. | Tool process abort; async DNS (S8). |
| Crash detection | `lung-agent --recover`, journal | A journal with a call in flight and no completion means the process died (write-ahead discipline). Recovery settles it as `interrupted`; the proofs assume the journal is intact (hash chain: S1-4). | Write-ahead claim with terminal records; supervisor-driven recovery. |
| Lean runtime / compiler / kernel | toolchain | Sound; extraction preserves semantics. | `leanchecker --fresh` replay in Tier 1 + independent `nano-lean` (`nl-fast`) Rust NbE kernel verification on `LAND_RC=1` release candidates. |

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
  credentials, no Doppler config), so a worker's shell tools never see a login or a key (proved in `spec/LungSpec/Jail.lean`,
  theorem `home_hidden`), only the workspace and the guest's state dir are writable, the environment is cleared
  (no `OPENROUTER_API_KEY`, no tokens), there is no network unless `LUNG_JAIL_NET` is set, and a strike over the timeout is
  killed. `--selftest` checks each of these on the real jail. Not proved: the jail is only as strong as bubblewrap and the
  kernel's namespaces; anything the workspace or an added read-only tree (`LUNG_JAIL_RO`) contains is visible to the model.
  The workspace must therefore be a throwaway git worktree, never a tree holding secrets.

- **Journal signature** (`impl/Lung/Sign.lean` for the key, `VbmJournal.driveSigned` and its HMAC in Lean over the library's SHA-256 shim for the rest): the chain head is signed after
  every append, `HMAC-SHA256(key, "index:head")` into `<journal>.sig`, with a 32-byte key created at first use in
  `~/.lung/journal.key` (mode 0600, created empty and restricted before the secret is written; hidden from the agent's jail). A
  journal that was cut back below the signed point, rewritten with a consistent chain, or checked with another key is refused
  (fails closed; `scripts/test_journal_sig.sh` tests each). Records after the signed index (a crash between append and signature) are an unsigned tail:
  reported, accepted. An older journal with no signature is reported unsigned (`LUNG_REQUIRE_SIG=1` refuses it). This closes the
  "tamper-evident, not tamper-proof" gap *against anyone without the key*. It does not cover: a holder of the key (the key is the
  root of trust), deleting a journal whole, or anchoring the head anywhere outside the machine. The HMAC (RFC 2104 over the library's SHA-256) is the
  library's, so it is unverified code (T33; CODEOWNERS covers `substrate/`).

## What the machine assumes of each FFI component (decision 0008, item 3: the boundary)

Three statuses are kept apart: **proved** (a Lean theorem over a model), **tested** (a gate that can fail, run against the real C), **trusted** (assumed,
nothing checks it).

### `substrate/journal.c`: append, truncate, digests
Contract in Lean: `spec/LungSpec/Substrate.lean` (`Appended`, over the file's bytes). Tests: `scripts/test_substrate.sh` (fault injection on the real C;
nine mutants of `journal.c`, each breaking one assumption, must each be caught) and `lung-check` (`Lung.SubstrateCheck`, through the real `@[extern]`).

| # | Assumption | Status |
|---|---|---|
| A1 | **Ack means durable.** `lung_journal_append` returns ok only after every byte of the line was written and `fsync(fd)` returned 0; a created file also had its directory `fsync`ed (after the file's). | tested (call order observed; fsync/dir-fsync failure injected) |
| A2 | **Whole line, in order, at the end.** One call appends exactly `line` (the caller supplies the final `\n`; bytes verbatim: NUL and non-UTF-8 pass) to the end of the file (`O_APPEND`); earlier bytes are untouched; a short write or `EINTR` is completed, never reported. | tested |
| A3 | **Errors are reported, never swallowed.** `open`, `write`, `fsync`, directory `fsync` failures each return an `IO` error (`journal open/write/fsync/dir fsync: <strerror>`), close the descriptor, and acknowledge nothing. | tested (EIO injected at each call; real ENOSPC via `/dev/full`) |
| A4 | **An error leaves a prefix.** After an error the file holds the old bytes plus some prefix of the line (a torn tail; the whole line when only an `fsync` failed): the record is unacknowledged and may or may not be present. | proved as a consequence of the contract: `append_ok_read`, `append_err_read` (the reader sees the old log, or the old log plus the line, never a half record). That the C only ever leaves a prefix is tested (crash injected mid-write and before fsync) |
| A5 | **An append error is fatal to the writer.** The interpreter never retries in process (the exception escapes `drive`; nothing catches it), so an unacknowledged-but-present record cannot be followed by a duplicate; recovery drops the torn tail. | tested by inspection only: no code catches a journal exception (`grep` the callers `Interp`, `Store`); not a gate |
| A6 | **Truncate** cuts to exactly `len` bytes, durably (fsync), fails if the file is missing (never creates). | tested; `truncate_repairs` proves cutting at the whole lines drops the torn tail and nothing else |
| A7 | **Owner-only** files (`0600`). | tested |
| A8 | **No cross-writer atomicity is assumed.** Concurrent whole-line appends from several processes stay whole on a local file system (`O_APPEND`), but the machine does not rely on it: one live writer is kept by the `flock` fence (`Fence.lean`, `fileLogFenced`). | tested (4 writers x 150 lines of 3000 bytes) |
| A9 | **Digests.** `lung_sha256_hex` and `lung_hmac_sha256_hex` are SHA-256 and RFC 2104 HMAC of the string's bytes, including keys longer than the block. A failure inside OpenSSL returns `""`, which fails every comparison (fails closed). | tested against FIPS 180-4 / RFC 4231 known answers |
| A10 | **The kernel and file system.** `fsync` success means the data (and, for the directory, the entry) survives power loss; after an `fsync` error nothing about the file's state is assumed (hence A5). A disk that lies, or an NFS/rclone mount, voids A1. The journal lives on a local file system. | trusted |
| A11 | **The test shim.** `scripts/substrate_test/lean/lean.h` replaces `<lean/lean.h>` for the fault-injection build (no Lean runtime). It only has to agree on strings and IO results; `lung-check` runs the same contract through the real header. | tested (two independent harnesses) |

What is **not** covered: `journal.c` is not verified. Memory safety of its ~60 lines is by inspection and the test; there are no sanitizer runs (AGENTS.md: proofs
replace them). RefinedC/VST were investigated for it and are not installed here (see the PR report); the useful proof (the write loop covers exactly `n` bytes, every
error path closes the descriptor) is small, but the durability claim itself (A1, A10) rests on the kernel and cannot be proved from the C.

### Agent shutdown

Only `lung-agent` wraps the compiler-generated `main`. After it returns (including Lean task-manager finalization), flush stdout and stderr and terminate with the returned status via `_Exit`. This avoids racing libuv signal teardown in process-global destructors. It does not join libuv itself. Journal writes, heartbeat shutdown and any required cleanup must finish explicitly before return; no `atexit` handler is a durability mechanism. The footprint-only relink flushes its counters separately.

### `substrate/http.c` and OpenSSL

**Generated, hosted, not freestanding.** At `d40a6fef`, Lean 4.37 generates the exchange loop in `LungSpec.HttpExchange`; the hosted executable still uses runtime allocation, closures, clocks and IO. A diagnostic link rooted at `lp_lung_LungSpec_HttpExchange_drive___redArg` used generated C23 with `-ffreestanding -nostdlibinc -ffunction-sections -fdata-sections` and the `vbm-rt` headers from VBM `01c4760`. Do not mix the prebuilt mimalloc-enabled `Std` archive with this allocator. Recompiling H1 and 47 additional Init/Std modules from source removed the `lean_alloc_small_object_core` dependency but left 43 unresolved symbols after section GC, including `lean_apply_*`, strings, big integers, IP conversion and `lean_io_mono_ms_now`. Overlapping Init definitions in the scratch shim were weak for diagnosis only. This was not an executable or an initialization-closure test.

**Initialization matters.** At `9abf671e`, diagnostic native links with Lean 4.37.0's stock `libStd.a` and `libInit.a`, no runtime and section GC, reported 62 undefined symbols for `HttpFlow.advance` alone versus 106 with `runtime_initialize_lung_LungSpec_HttpFlow` retained. These are not counts for the earlier LTO/shim experiment. A function-only link understates the boundary.

To isolate upstream dependencies, a scratch rebuild of the H1 module family removed `Std.Time` imports and replaced the `Std.Http.Data` umbrella's `Body` import with `Body.Length` and `Init.While`. With `Machine.step` and the H1 runtime initializer as roots, linker-map initializer symbols fell from 843 to 519; `Std.Async` and `Std.Time` initializers disappeared. Undefined symbols fell from 96 to 84, including removal of task and random-byte dependencies. Without initialization the narrower build still needed 61 symbols. Hosted probes agreed on POST encoding, fixed and chunked bodies, truncation and the size-limit case. This is not equivalence or a freestanding build. Keep stock Std; narrowing imports alone does not justify a fork. Revisit when upstream offers a smaller H1 closure or a target warrants porting the required runtime primitives. Include initialization in every extraction acceptance test.

Isolation results: the generated `HttpControl.classify` linked without runtime symbols and passed 49 native boundary cases. This does not extend to `HttpFlow.advance`. With that pure parser transition as the sole root, the same diagnostic link needed 41 symbols; compiling the generated modules with `-flto` and linking with `--lto-O3` reduced that to 25. Direct `ByteArray` iteration instead of `.data` removed `lean_byte_array_data` (24 remain). These are diagnostic flags, not production build settings. The remaining closure includes H1 writer code (`writeHead` reaches IP rendering even from `Machine.step` on input), string and numeric primitives, and closure application. Require a real native link, initialization and behavioral comparison; do not count stubs or compiler output alone as freestanding execution.
**Production request path.** `LungSpec.HttpEndpoint.parse` uses `Std.Http.URI` to select the destination, TLS mode and target. URLs must round-trip and cannot contain credentials or fragments. `Lung.Http` calls `LungSpec.HttpEncode.prepare` before handing bytes and connection parameters to C; `Std.Http.Protocol.H1` serializes GET, POST and PUT. Targets must round-trip unchanged. Extra headers cannot override Host, Connection, Content-Length or Transfer-Encoding. Correct standard-library encoding and faithful FFI byte transfer are assumed, not proved. The generated `LungSpec.HttpExchange` loop owns the client, byte budget, silence deadline and cleanup. It calls `LungSpec.HttpFlow.advance` after each nonempty read. C must verify the peer before returning a handle, transfer all requested bytes, use the same monotonic clock as `IO.monoMsNow`, report errors distinctly from EOF and release resources without closing the caller's cancellation descriptor. `Std.Http` removes HTTP framing before `LeanSse.feedF` observes event dispatch. `HttpProgress.observe` discards the packed output on each read, preserving parser state. A separate extraction probe using VBM `9b651e5` linked this observer and its initializers with no undefined native symbols or WASM imports; all 81 two-piece splits of a comment followed by a data event dispatched exactly once on each target. This is not freestanding linkage of the whole HTTP parser. `LungSpec.HttpDecode` classifies status and interprets numeric Retry-After. The standard parser's framing, header limits and completion events remain trusted. Invalid UTF-8 success bodies are rejected. The generated driver publishes a mutex-protected progress snapshot. MCP reads the session ID from the parsed response headers, not a second raw header buffer.

**Response replacement pilot, not production assurance.** A standalone Lean 4.37.0 `Std.Http.Protocol.H1` client using the existing `tcp_connect`, `tls_start`, `conn_write` and `conn_read` over loopback serialized a POST and delivered the first SSE body fragment before the server sent the terminating chunk. It accepted completion, rejected premature EOF, a mismatched IP and an untrusted certificate, and timed out on a stalled response. These observations concern a single-connection prototype, not the shipped agent. Keep TLS and socket ownership together; prefer the standard protocol machine over a second parser.

The raw response budget includes headers and framing. The H1 chunk ceiling matches that budget. HTTP completion alone does not establish application completion.

What the machine assumes (the table row *C23 HTTP client* has the mechanism): (H1) one request yields at most one response, bounded to 64 MiB, or an
error; a truncated body is an error; (H2) the TLS peer certificate and host name are verified against the system bundle, TLS >= 1.2, or the call fails;
(H3) a cancel and the silence deadline end the call (blocking DNS excepted); (H4) every transport and HTTP failure is tagged so that
`Lung.classifyError` can choose retry-or-stop (tested by the classification table); (H5) CR/LF and control bytes in the url, credential and extra headers are refused before the wire. Status: H4 tested, H1/H3 tested end to end against the mock model only, H5 by inspection of the C (no test), H2 **trusted** (OpenSSL, the CA bundle, the
system clock). The response parser is not fuzzed. No contract is stated as a Lean port yet: that needs the model-call port to carry the transport's failure
modes as an alphabet (`ModelCall`/`Llm` are handlers with a suite).

### The Python guest and process spawning (`guest.py`, `Members`, `Python.lean`)
What the machine assumes: (P1) a tool call returns a bounded result or a failure, never both; a strike over the timeout kills the process group; (P2) the jail
(bubblewrap) hides credentials and the network as described above; (P3) a spawned member (steward/crew/validator) is a separate process whose stdout and exit
status are its whole report, and whose journal is its own. Status: P1/P2 tested by `--selftest` and the Python suite; P3 tested by `Members.selfTest` with stub
members; the strength of the jail is **trusted** (bubblewrap, kernel namespaces).

### Written boundary contracts for OS, CLI, and toolchain facilities (T08, T13-T17, T24, T42, T45-T47, T49, T52-T53)

- **Lean proof replay (`leanchecker`, T08):** `leanchecker --fresh` replays every declaration in `LungSpec`, `Lung`, and their transitive imports (`.land/lean.conf`) in a fresh kernel process and exits 0 iff every `.olean` declaration passes the Lean kernel without skipped checks or unpermitted axioms; `.land/tool/lean/recheck-selftest.sh` verifies a false theorem with a skipped check is rejected.
- **Independent 2nd-kernel replay (`nano-lean` `nl-fast`, `LAND_RC=1`):** On release candidates (`LAND_RC=1`, `scripts/tier1.sh`), when `nl-fast` is available on `PATH`, `lake env nl-fast --olean LungSpec && lake env nl-fast --olean Lung` runs in parallel beside `leanchecker` to independently type-check every declaration (including `.olean.private` module proofs) in a separate Rust NbE kernel before a signed release tag is cut.
- **Host measurement utilities (`stat`, `df`, `nproc`, T13):** `stat -c %a` prints the octal file mode on one line (checked by `CopilotLoginCheck` for `0600`/`0700`); `df --output=avail -BG DIR` prints a header line followed by one data line whose integer prefix before `G` is available GiB (`LungSpec.DispatchHostRead.dfGb`, where missing or malformed output reads `0` and fails closed); `nproc` prints the integer core count on stdout (`Lung.CheckRunner.cores`, where unreadable or `0` defaults to `1`).
- **Git and GitHub CLI (`git`, `gh`, T14):** `git status --porcelain` lists uncommitted or untracked paths (empty stdout means a clean tree); `git worktree`, `git fetch`, `git rebase`, and `git push` follow `docs/worktrees.md`; `gh` JSON queries (`--jq`) return typed fields or exit non-zero (never parsed as prose).
- **Gate and build utilities (`nm`, `jq`, `flock`, `timeout`, T17):** `nm` prints ELF symbol names on stdout (guarded by `scripts/symbols.deny` and its negative self-test in `scripts/tier1.sh`); `jq` parses and emits RFC 8259 JSON and exits non-zero on malformed input; `flock` acquires an advisory exclusive lock on a file descriptor or fails non-blocking (`-n`); `timeout` sends `SIGTERM` (then `SIGKILL` after grace) when wall time expires and exits 124.
- **Footprint counting allocator (`scripts/fgate-shim.c`, `impl/Lung/Footprint.lean`, T24):** `--wrap` on `lean_alloc_small_object_core`, `mi_malloc`, and `mi_free` atomically counts allocations, allocated bytes (`mi_usable_size`), and freed bytes (`fp_stat` 0/1/2); `fp_touch` prevents dead-code elimination and `fp_zero` returns `0` opaquely; test-only (`lung-footprint`, scratch `lung-agent`), never linked into shipped binaries.
- **POSIX shell stream merge (`sh`, T42):** `sh -c 'exec "$@" 2>&1' sh LAUNCHER BIN ARGS...` (`Lung.OrchestrateAgent.runProcess`) merges stderr into stdout in write order, `exec`s `BIN` directly so the exit code is the child's, and passes every argument verbatim without word splitting.
- **Worker session supervision (`setsid`, `kill`, `systemd-run`, T45):** `setsid sh -c 'echo $$ > PIDFILE; exec "$@"'` starts the worker as leader of a new session and process group; `kill -TERM -- -PID` and `kill -KILL -- -PID` signal that entire process group; `systemd-run --user --scope --slice=S` places the worker in its own systemd scope under `S` and `exec`s it directly.
- **Kernel PSI pressure files (`/proc/pressure/cpu`, `/proc/pressure/memory`, T46):** Linux kernel PSI format (`some avg10=X ...`, `full avg10=X ...`); `LungSpec.DispatchHostRead` reads `some` `avg10` for CPU and `full` `avg10` for memory as truncated permille, and missing or unreadable files read `0`.
- **Pool file and process utilities (`rm`, `cp`, `rmdir`, `mktemp`, `test`, `env`, `date`, `hostname`, T47):** `rm -rf --` removes a directory tree; `cp -a` copies preserving attributes; `rmdir` removes an empty directory; `mktemp -d` creates and prints a unique directory path; `test -x` exits 0 iff executable; `env -0` prints NUL-separated `NAME=value` entries; `date -u +%FT%TZ` prints UTC ISO-8601 time; `hostname` prints the host name.
- **Systemd scope stop and sweep (`systemctl`, T49):** `systemctl --user stop UNIT` stops all processes in `UNIT` and exits 0 (or 5 if not loaded, treated as success by `LungSpec.ScopeSweep.stopOk`); `systemctl --user show '*.scope' --timestamp=unix -p Id -p Slice -p ActiveState -p ActiveEnterTimestamp` prints `Key=value` stanzas separated by blank lines with `@SECONDS` timestamps (`LungSpec.ScopeSweep.parseShow`), failing closed (no stops) on non-zero exit or parse failure.
- **Steward wake runner (`lung-steward`, T52):** Built from this tree under the same gates; `lung-serve` invokes `lung-steward --wake-file <path>`, which decodes the wake payload (`LungSpec.StewardRun`), reads and writes state in Postgres, and exits 0 on success or non-zero on unreachable or invalid state.
- **Docker image preflight (`docker`, T53):** `docker info` exits 0 iff the daemon is reachable; `docker image inspect REF` exits 0 iff `REF` is present locally; `docker pull -q REF` exits 0 iff `REF` is pulled (`LungSpec.Doctor.checkDockerImages`).

## Footprint of the executables (measured 2026-11-20)

Sizes in MB, before and after this change (`-s` on every executable except `skeleton`; the 12 modules that did a bare `import Lean` now import `Lean.Data.Json`, plus `Std.Time` for `Lung.Instances`):

| executable | before | after |
|---|---|---|
| lung-agent | 124.0 | 82.4 |
| lung-check | 134.7 | 90.5 |
| lung-dispatch | 119.9 | 79.5 |
| lung-footprint | 119.8 | 79.4 |
| lung-orchestrate | 122.8 | 81.5 |
| lung-protected | 4.5 | 2.8 |
| lung-queue | 126.3 | 84.9 |
| lung-serve | 120.0 | 79.6 |
| lung-sim | 126.4 | 85.1 |
| lung-work | 119.1 | 79.1 |
| skeleton | 119.5 | 119.5 (not stripped: not shipped) |

Why they are still large: the Lean emitter calls `lean_initialize()` (the initialiser of the WHOLE `Lean` library) in any module whose transitive imports include a module named `Lean.*` (`usesModuleFrom env `Lean`, `Lean/Compiler/IR/EmitUtil.lean`), and that call keeps the compiler and the tactic framework reachable, so `--gc-sections` (already in leanc's link line) cannot drop them. The 12 bare `import Lean` were narrowed, but about 90 other modules import `Lean.Data.Json` (the `Lean.Json` type of the wire), so the whole closure still emits `lean_initialize()`; only `lung-protected` (no `Lean.*` import) takes the light `lean_initialize_runtime_module()`. A few-megabyte agent needs the wire types moved off `Lean.Json` onto the vendored `LeanJson` (no `Lean.*` module anywhere in the closure): a change of every wire module, not an import edit. The saving that remains is `-s` (symbols and debug info), 30 to 40 MB per binary.

## Closure (measured by `scripts/ClosureGate.lean`, Tier 2)
The premise of the project is that what executes is closed under the proofs. The closure gate walks every definition reachable from
`main` and classifies it: `spec` (a `LungSpec` definition), `refined` (an impl module with a refinement theorem, listed in
`scripts/closure-refined.txt`), `boundary` (an `@[extern]` of ours), `toolchain` (Lean's own, trusted) or **UNVERIFIED** (an impl
definition with no proof behind it). The first run (2026-11-02) found 386 unverified definitions against 163 spec and 13 refined, led
by `Lung.Main` (100), `Fleet` (48), `Chief` (34), `Copilot` (32), `JournalIO` (28), `Python` (24). The goal is zero (decision 0007); the per-module count is printed by `scripts/ClosureGate.lean`, no file ratchets it.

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
