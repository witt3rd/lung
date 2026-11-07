# The trust ledger

One file listing **everything outside our direct control that lung executes or depends on**: code we did not prove, code we did not write, and facilities we assume. It
exists because of `~/donald-azkg/lean4c.md` section 0 (verified by construction is the first priority; the size of the unverified base and the handling of its boundary is
the most critical measure) and decisions 0007/0008. A boundary with no entry here does not land (`scripts/trust-ledger-check.sh`, Tier 1).

**Snapshot at the commit that added this file** (closure gate, `lung-agent`): specified (`spec`) 342 definitions, 42,943 expression nodes; handler 400 definitions, 124,318 nodes;
UNVERIFIED 6 definitions, 2,602 nodes; boundary (our `@[extern]`s in the closure) 4. So **about 25% of the executed mass of our own code is specified; about 73% is handler code
that is only *named and tested*** (entries T20-T22 below, which are the largest item here and the one the plan is to shrink), and the C, the libraries, the compiler and the OS
come on top. A *handler* is not verified (HANDOFF section 5). The numbers move: `lake env lean --run scripts/ClosureGate.lean`.

## How the gate keeps this file true (and why relabeling cannot satisfy it)

The set of things that must appear here is **derived from the tree and the compiled closure, not from this file**: every `@[extern]` symbol in `impl/` and `spec/` (read from the
source, because the closure walk skips private externs: `httpRequestC` is one), every file under `substrate/`, `impl/**/*.py` and `.github/workflows/`, the build pins, every module
the closure reports as handler, boundary, UNVERIFIED or refined (`scripts/ClosureGate.lean --emit`), the toolchain roots, the libraries `lakefile.lean` links, every tool `impl/` runs
and a watch-list of tools `scripts/` runs, every host `impl/` talks to, and the OS facilities used (`flock`, `rename`, `fsync`, `eventfd`, DNS, processes, the clock). Each such item is a
key (`file:`, `extern:`, `module:`, `toolchain:`, `lib:`, `tool:`, `host:`, `os:`, `fs:`, `outside:`, plus `libc`, `lean-runtime`, `ca-bundle`) that an entry must name on its **Covers** line.
- A new boundary (extern, module classed handler or UNVERIFIED, C file, tool, host) with no entry **fails**. Moving a definition between classes does not remove it from the required set: it is
  required while it is executed and outside the proofs; only a module that really leaves the closure, or becomes `spec`, stops being required.
- A `Covers` key that names nothing real fails (a stale or invented cover), and **removing any entry fails** (the gate does this to itself on every run, one entry at a time: an entry that
  covers nothing required is padding). Dangling file references fail. An entry needs all seven fields, a **Plan** from `verify | replace | sandbox | accept`, and `accept` needs
  `because ...`. **Assumes** must link a written contract or say `no written contract` (counted as a gap); **Test** must name a test that can fail or say `none` (counted as a gap).
- Not covered by the gate (say so rather than pretend): a tool called from a script that is not on the watch-list in `scripts/trust-ledger-check.sh`, and the *quality* of an entry's prose
  (the Test it names is checked to exist, not to be good; that is review's job). The ledger is reviewed on a schedule for this weakness (lean4c.md 0.3 rule 4).

The count printed on every run, in `scripts/land-direct`'s summary and in PR bodies: `trust ledger: N entries (... gaps)`.

Entry format: **What** it is; **Enters** where it enters (files, extern declarations); **Assumes** what the machine assumes of it (the contract); **Test** the conformance test that can fail; **Owner**; **Plan**.

## The C substrate and what it links

### T01. The journal's durable I/O and digest: `Lung.Durable` over the pinned library's shim table (was `substrate/journal.c`, deleted in the journal migration)
- **What:** `Lung.sha256Hex`, `Lung.appendDurable` (write, fsync, fsync of the directory) and `Lung.truncateDurable`, three Lean definitions over the library's `@[extern]` shims (`VbmJournal.realWrite`, `realFsync`, `realFsyncDir`, `realTruncate`, `sha256`; the C is the library's `native/vbm_journal.c`, T33). The journal itself is `Lung.Jnl` over the library's driver; lung has no C of its own for it. The 126 lines of `substrate/journal.c` are gone.
- **Enters:** `impl/Lung/Durable.lean`; used by `Lung.Store` (the reasoning log's files) and `Lung.sha256Hex`'s callers. The journal's records and signature go through `VbmJournal.driveSigned` (T33), not through here.
- **Assumes:** docs/trust-boundary.md A1-A11, stated in Lean as `spec/LungSpec/Substrate.lean` (`Appended`, proved over the file's bytes); the C meeting that contract is the library's (its ledger S1-S7, tested against its Lean models) and is *not* proved; `fsync` honesty is the kernel's (T12).
- **Test:** `lung-check` (impl/Lung/SubstrateCheck.lean: verbatim bytes, errors reported, truncate does not create, SHA-256 known answer, over the real shims); the library's own differential and crash tests; scripts/test_journal_sig.sh.
- **Owner:** captain (CODEOWNERS: `substrate/`, `docs/trust-boundary.md`).
- **Plan:** accept, because the library's SHA-256 and shims are its to verify (T33) and lung keeps no C of its own for them.
- **Covers:** `module:Lung.Durable`

### T02. http.c: HTTP/1.1 over TLS, the cancel eventfd, blocking DNS
- **What:** 396 lines of C23 that parse and frame HTTP (status, headers, chunked bodies, `Retry-After`), drive the OpenSSL handshake, poll a cancel eventfd and resolve names with `getaddrinfo`. It parses untrusted network data in C.
- **Enters:** `substrate/http.c`; `@[extern]` in `impl/Lung/Http.lean` (`lung_http_request`, a *private* extern the closure walk does not list, and `lung_cancel_new|fire|close`); the Lean side `Lung.Http` (`httpPost`, `classifyError`).
- **Assumes:** docs/trust-boundary.md H1-H5 (bounded 8 MiB response or an error, peer and host verified, cancel and deadline end the call, errors tagged for `classifyError`, CR/LF refused). H5 by inspection, H2 trusted (T03/T04), blocking DNS is outside the deadline. No Lean port states it yet.
- **Test:** `lung-check` (provider-error classification table against recorded substrate errors) and scripts/test_stream.sh, scripts/test_overflow.sh (offline mock, end to end). The response parser is not fuzzed; H5 has no test.
- **Owner:** captain (CODEOWNERS: `substrate/`).
- **Plan:** replace. Move framing and header and chunk parsing into Lean (a total, proved parser over bytes) so the C only moves bytes and handshakes; fuzz the parser meanwhile; asynchronous DNS. Verification of the remaining C is not a goal (OpenSSL, T03).
- **Covers:** `file:substrate/http.c` `extern:lung_http_request` `extern:lung_cancel_new` `extern:lung_cancel_fire` `extern:lung_cancel_close` `module:Lung.Http` `os:eventfd` `os:dns`

### T03. OpenSSL (libssl, libcrypto), linked statically from the Lean toolchain
- **What:** the TLS stack and the digests. Linked statically (`ldd` on `lung-agent` shows no libssl or libcrypto), so its version is whatever the pinned Lean release bundles.
- **Enters:** `lakefile.lean` (`-lssl -lcrypto` for `lung-agent`, `lung-sim`, `lung-check`); `substrate/http.c`.
- **Assumes:** docs/trust-boundary.md H2 (certificate chain and host name verified, TLS 1.2 or later) and A9 (SHA-256 and HMAC are what the standard says). **trusted**, nothing checks it at run time.
- **Test:** none for TLS verification (H2 is exercised only against the plain-HTTP mock).
- **Owner:** upstream OpenSSL, via the Lean release; captain pins it (`lean-toolchain`).
- **Plan:** accept, because no verified TLS stack is available to a Lean/C build today and a hand-written one would be worse; the exposure is bounded by T02's contract (one request, bounded response, no redirects or proxies) and credentials are sent only over verified TLS. Revisit when a verified implementation exists (HACL*-based).
- **Covers:** `lib:ssl` `lib:crypto`

### T04. The CA bundle and the system clock
- **What:** `/etc/ssl/certs/ca-certificates.crt` (or `SSL_CERT_FILE`) is the root of trust for every provider connection; certificate validity depends on the system clock; the call breaker, heartbeats, retry sleeps and Copilot token expiry read time (`Std.Time.Timestamp` through `impl/Lung/Clock.lean`, `time()` in the substrate).
- **Enters:** `substrate/http.c` (the CA path), `impl/Lung/Clock.lean` (`Lung.Clock.nowMs`, read by `Breaker` and `Copilot`), `substrate/http.c` deadlines.
- **Assumes:** docs/trust-boundary.md H2 (peer verified against the system bundle). A wrong clock or a planted CA breaks it silently. **trusted**.
- **Test:** none (the mock model runs over plain HTTP; no test presents a bad certificate or a skewed clock).
- **Owner:** the host (fleet-ops manages the CA bundle and time sync); captain.
- **Plan:** accept, because the bundle and clock are operating-system policy on every fleet host; add a TLS negative test (expired and wrong-host certificates must fail) so H2 is at least tested.
- **Covers:** `ca-bundle` `os:clock` `module:Lung.Clock`

### T05. libc (glibc) and the kernel's syscall surface
- **What:** the dynamic C library (`libc`, `libpthread`, `libdl`, `librt`, `libm`) every compiled piece links, including its allocator, `getaddrinfo` and stdio.
- **Enters:** every `.c` we emit or write; `lung-agent` links it dynamically.
- **Assumes:** docs/trusted-compiler.md and docs/trust-boundary.md (A10 for file semantics). Only the substrate is checked, and only by symbol: the denylist in scripts/symbols.deny forbids unbounded libc symbols (`strcpy`, `sprintf`, `system`, `fork`, ...) in `substrate/*.o`. The Lean runtime's own libc use is not gated.
- **Test:** the symbol gate (scripts/symbols.deny, Tier 1, with a negative self-test).
- **Owner:** the host OS (Arch); captain.
- **Plan:** replace. Bare metal (HANDOFF section 7, item 6): a link with no libc malloc, arenas and `io_uring`; until measured need asks for it, accept because the gate bounds what *we* call.
- **Covers:** `libc`

## The Lean toolchain

### T06. The Lean runtime and standard library
- **What:** `lean.h`, the reference-counting and allocation runtime, `Init`, `Std` and `Lean` (JSON parsing is `Lean.Json`). The closure reaches 1,842 toolchain definitions; they are not measured as ours.
- **Enters:** every compiled Lean module; `substrate/*.c` includes `<lean/lean.h>` and relies on its string and `IO` result layout.
- **Assumes:** docs/trusted-compiler.md (sound runtime, extraction preserves semantics). A runtime bug is outside every proof.
- **Test:** scripts/cgate.py (the emitted C reachable from the machine: allocation, indirect calls, refcounts, **no panic path**) and `lung-check` on the real header.
- **Owner:** Lean FRO (upstream); captain pins the release (`lean-toolchain`, `mise.toml`).
- **Plan:** accept, because rebuilding Lean's runtime is out of reach and it is pinned; shrink the exposure by reporting the toolchain-definition count in the closure gate and by the bare-metal item (T05) that replaces the allocator.
- **Covers:** `lean-runtime` `toolchain:Init` `toolchain:Std` `toolchain:Lean`

### T07. The Lean compiler, the C compiler and the build pins
- **What:** Lean's translation (term to LCNF to IR to C) of everything we proved, the C compiler (`cc`, `-std=c2x -O2`) for the substrate and the emitted C, `lake`, and the release tarball `mise` installs. Nothing proves the emitted C agrees with the specification.
- **Enters:** `lean-toolchain`, `mise.toml`, `lakefile.lean` (`buildO ... "cc"`).
- **Assumes:** docs/trusted-compiler.md (what is trusted, what the gates check, the four options to stop trusting it). `Lean.trustCompiler` is not used by our proofs (grep) but is permitted in nanoda's config (T08).
- **Test:** scripts/cgate.py and scripts/fbip.py (properties of the emitted C, not equivalence to the spec); the closure gate counts what executes.
- **Owner:** Lean FRO and the C toolchain upstream; captain.
- **Plan:** verify. Translation validation of the step functions (docs/trusted-compiler.md option 1, or differential testing, option 2, as the first step); drop `Lean.trustCompiler` from nanoda's list.
- **Covers:** `file:lean-toolchain` `file:mise.toml` `file:lakefile.lean` `tool:cc` `tool:lake` `tool:mise`

### T08. leanchecker and nanoda (the proof re-checkers, Tier 2)
- **What:** the independent kernel replay (`leanchecker --fresh`) and the external checker (nanoda) over the exported proofs. They check proofs; nothing here runs inside `lung-agent`, but "proved" depends on them.
- **Enters:** `scripts/tier2.sh`, run after every merge on main.
- **Assumes:** docs/trusted-compiler.md (nanoda's config permits `Lean.trustCompiler` with `unpermitted_axiom_hard_error: false`: wider than needed).
- **Test:** scripts/AxiomGate.lean (only `propext`, `Classical.choice`, `Quot.sound` in our constants) is the part of this that can fail; the checkers fail on a bad proof.
- **Owner:** Lean FRO (leanchecker), the nanoda authors; captain.
- **Plan:** accept, because two independent checkers are the point and a bug in one is caught by the other; tighten nanoda's permitted axioms (one-line follow-up in docs/trusted-compiler.md).
- **Covers:** `tool:leanchecker` `tool:nanoda`

## The guest, its jail and the processes we start

### T09. The Python guest (the agent's general-purpose hand)
- **What:** `guest.py` (about 540 lines of Python, including `par`: read-only helpers run in threads) and the `python3` it runs on execute model-written code. The agent writes the program; we neither proved nor wrote it.
- **Enters:** `impl/Lung/guest.py`; `Lung.Python` (`impl/Lung/Python.lean`) starts it under `bwrap` and frames the exchange.
- **Assumes:** docs/trust-boundary.md P1 (a call returns a bounded result or a failure, never both; a strike over the timeout kills the process group). The result is untrusted text; the machine decides nothing from it except through the proved turn.
- **Test:** `lung-check` (the Python suite, `Lung.Py.selfTest`) and `guest.py --selftest` run on the real jail (impl/Lung/guest.py).
- **What survives a restart** (`namespace.pkl`, format 2, one pickle per value): after every strike that names a variable, binds, imports, deletes or defines (`_may_change`), and at exit, the whole namespace as it then is (atomic temp file and rename; a value that cannot be pickled is dropped and said once; a value that no longer loads is dropped alone). Lost: what the strike in flight changed when the host killed the guest (as before); a change made behind a strike's back (a thread) after the last such strike, unless the guest exits cleanly; which parts of two *different* values were one shared object (two names for one object are kept as one).
- **Owner:** captain; `python3` is the host's.
- **Plan:** sandbox. Contained by T10; shrink by moving the framing and result bounding into Lean (the guest keeps only `exec`), and keep the workspace a throwaway worktree.
- **Covers:** `file:impl/Lung/guest.py` `module:Lung.Python` `tool:python3`

### T10. bubblewrap and the kernel's namespaces (the jail)
- **What:** `bwrap` 0.13 plus Linux user and mount namespaces: the host read-only, `$HOME` an empty tmpfs, a cleared environment, no network unless `LUNG_JAIL_NET` is set.
- **Enters:** `impl/Lung/Python.lean` (`bwrap`, with a startup probe); the CI workflow installs it.
- **Assumes:** docs/trust-boundary.md P2 (the jail hides credentials and the network as described). The strength of the jail is **trusted**: it is only as strong as bubblewrap and the kernel.
- **Test:** `guest.py --selftest` checks each property on the real jail (impl/Lung/guest.py); scripts/test_overflow.sh drives the python tool through it.
- **Owner:** upstream bubblewrap and the kernel; captain.
- **Plan:** sandbox. It *is* the sandbox; accept the residual, because a namespace escape is a kernel bug and every defence in depth we could add (seccomp, no shared uid) is a separate slice; the other half is not putting secrets in the workspace.
- **Covers:** `tool:bwrap`

### T11. Process spawning: members, crews, validators and the scripts they run
- **What:** a steward, crew, validator or deliver step is a separate OS process whose stdout and exit status are its whole report. `Lung.Members` starts `scripts/task`, `scripts/validate`, `scripts/validate_repo`, `scripts/deliver-pr`, `LUNG_CREW_CMD` or `LUNG_STEWARD_CMD`, and `bash -c` for the land step.
- **Enters:** `impl/Lung/Members.lean`, the verbs in `impl/Lung/Fleet.lean` and `impl/Lung/Chief.lean`; the OS process model; `bash`.
- **Assumes:** docs/trust-boundary.md P3 (a member is its own process; its journal is its own). Which command to run is chosen by handler code (T20), not by the spec.
- **Test:** `Members.selfTest` through `lung-check` (stub members: exit codes, timeouts, 64 concurrent), scripts/test_core_steward.sh, scripts/test_task.sh.
- **Owner:** captain; the commands are our own scripts (listed under T16 and T17).
- **Plan:** replace. A spawner port with a stated contract (P3) and the choice of command moved into the spec as data; the depth guard (`LUNG_DEPTH`, tested) stays until a proof replaces it.
- **Covers:** `module:Lung.Members` `os:process` `tool:bash`

### T12. The operating system's file semantics (`flock`, `rename`, `fsync`)
- **What:** the one-writer fence is an exclusive `flock` on `<journal>.lock`; the inbox, the signature, the heartbeat and the Copilot credential appear whole by `rename`; durability is the kernel's `fsync` (A1, A10).
- **Enters:** `impl/Lung/Jnl.lean` (`tryLock`), `impl/Lung/Inbox.lean`, `impl/Lung/InboxPort.lean`, `impl/Lung/Sign.lean`, `impl/Lung/Instances.lean`, `impl/Lung/Copilot.lean` (`IO.FS.rename`), the library's `vbm_fsync` and `vbm_replace` (T33).
- **Assumes:** docs/trust-boundary.md A8 and A10: a local file system, rename atomic, `flock` released when the holder dies, `fsync` success means durable; an NFS or rclone mount voids them. Liveness by lock: docs/decisions/0010-liveness-by-heartbeat.md.
- **Test:** `lung-check` (the journal suite: one live writer, torn tails), the library's crash test (T33) and scripts/test_heartbeat.sh (a killed, wedged or crashed writer is dead). Nothing refuses a journal path on a network file system.
- **Owner:** the host OS and file system; captain.
- **Plan:** accept, because the kernel is the only authority on file semantics and the fleet's journals live on local disk; add a startup refusal for network mounts (so the assumption is checked, not documented).
- **Covers:** `os:flock` `os:rename`

## Tools our code and our scripts call

### T13. Host utilities run by handler code: `stat` (with the retired `date` and `chmod`)
- **What:** the one coreutil run as a process by handler code: `stat -c %a` for the credential file's mode check (the Copilot suite). The clock is no longer a process (`Lung.Clock.nowMs` reads `Std.Time.Timestamp`: the `date +%s%3N` number, milliseconds since the epoch) and the ledger's test shims take their mode from `IO.setAccessRights`, so `date` and `chmod` left this entry: nothing under `impl/` spawns them any more (the checker requires no key for them), while the clock they read is still `os:clock` in T04, from `substrate/http.c`.
- **Enters:** `impl/Lung/Copilot.lean` (its suite).
- **Assumes:** no written contract: the output format (one `stat` octal mode) is parsed by handler code.
- **Test:** `lung-check` (the Copilot credential suite).
- **Owner:** the host (coreutils); captain.
- **Plan:** replace. A file-metadata read is an `IO` primitive Lean already has (`System.FilePath.metadata`; `IO.setAccessRights` replaced the two `chmod` spawns); spawning a process to read metadata is deciding by parsing a tool's text. Remove the last spawn.
- **Covers:** `tool:stat`

### T14. git and gh (forge, worktrees, the ask ledger)
- **What:** `git` (status of a worktree for the finish gate, `fetch`, worktrees, branches) and `gh` (read a PR's state, the GitHub ask ledger, open and merge PRs) as run by `Interp`, `Chief`, `Ledger` and the delivery and landing scripts. Their output decides when work is done or landed.
- **Enters:** `impl/Lung/Interp.lean` (`git status --porcelain`), `impl/Lung/Chief.lean` (`git fetch`, `gh pr view`), `impl/Lung/Ledger.lean` (`gh`), `scripts/land-direct`, `scripts/deliver-pr`, `scripts/task`.
- **Assumes:** docs/worktrees.md for the worktree discipline; no written contract for the output formats parsed (`--porcelain`, `--jq .state`).
- **Test:** `lung-check` (Ledger suite, with a `gh` shim), scripts/test_core_chief.sh, scripts/test_deliver_pr.sh (all against shims and local bare remotes; never the real forge).
- **Owner:** upstream git and the GitHub CLI; captain.
- **Plan:** replace. A forge port in the spec with a conformance suite (the ledger already is one port); until then accept, because landing is gated by Tier 1 and by branch protection, not by a tool's text.
- **Covers:** `tool:git` `tool:gh`

### T15. doppler (secrets)
- **What:** the fleet's secret store; `doppler run -p fleet -c dev_work --` injects provider keys into the agent's environment.
- **Enters:** `scripts/task`, `scripts/validate`, `scripts/validate_repo` (never read by `impl/`).
- **Assumes:** docs/trust-boundary.md (credentials; the jail clears the environment, P2). Secrets never enter the repo (AGENTS.md).
- **Test:** none for doppler itself (scripts/test_e2e_bootstrap.sh uses a pass-through shim and is Tier 2); the guest's `--selftest` checks the jail does not see keys (impl/Lung/guest.py).
- **Owner:** the fleet (secops); captain.
- **Plan:** accept, because it is the house secret store and the only one in use; the exposure is bounded by redaction (`Lung.Store` is the one door) and by the jail (T10).
- **Covers:** `tool:doppler`

### T16. Worktrunk (`wt`)
- **What:** the worktree manager every change goes through (`scripts/wt`, `scripts/land-direct`, the `pre-merge` hook that runs Tier 1).
- **Enters:** `scripts/wt`, `scripts/land-direct`, `scripts/githooks/pre-commit`, `Fleet.startLand` (`wt merge`).
- **Assumes:** docs/worktrees.md (rebase, Tier 1 as the pre-merge gate, merge, remove the worktree). Not installed by this repo (fleet-ops installs it).
- **Test:** scripts/test_land_direct.sh, scripts/test_githook.sh (scratch repos and shims).
- **Owner:** upstream Worktrunk; fleet-ops installs it; captain.
- **Plan:** accept, because the landing step is `scripts/land-direct`, which fixes the order (protected set, Tier 1, merge) and fails closed; a bug in `wt` cannot land a change that Tier 1 refused.
- **Covers:** `tool:wt`

### T17. Gate and build utilities: `nm`, `jq`, `flock` (command), `timeout`
- **What:** binutils `nm` (the substrate symbol gate), `jq` (e2e and landing scripts), the `flock` command (the landing and chief-run mutexes) and coreutils `timeout`. A wrong answer from them can make a gate pass.
- **Enters:** `scripts/tier1.sh` (`nm`), `scripts/land-direct`, `scripts/chief-run`, `scripts/tier2-revert.sh` (`flock`), `scripts/test_e2e_bootstrap.sh` (`jq`), `scripts/run-tests-parallel.sh` (`timeout`).
- **Assumes:** no written contract; the gates that use them have negative self-tests (the symbol gate rejects a denylist naming a symbol the objects really import), which is what keeps a broken `nm` from silently passing.
- **Test:** the symbol gate's own negative self-test in scripts/tier1.sh; scripts/test_run_parallel.sh.
- **Owner:** the host; captain.
- **Plan:** accept, because they are the host's standard tools and every gate that uses them proves it can fail; any new one is a new key and needs its own entry.
- **Covers:** `tool:nm` `tool:jq` `tool:flock` `tool:timeout`

## The model providers and credentials

### T18. Model provider APIs and the code that reads their replies
- **What:** OpenRouter (`openrouter.ai`) and GitHub Copilot's API (`api.individual.githubcopilot.com`, `api.enterprise.githubcopilot.com`) are remote, untrusted and paid. The codec, the request builder, retry and the model route are handler code that reads the provider's replies (`Native` alone is the largest parser of untrusted data we have).
- **Enters:** `impl/Lung/Native.lean`, `impl/Lung/Llm.lean`, `impl/Lung/ModelCall.lean`, `impl/Lung/Models.lean`, `impl/Lung/Limits.lean` (window discovery, `GET /models`), `impl/Lung/Breaker.lean`; hosts named in `impl/Lung/CoreMain.lean` and `impl/Lung/Copilot.lean`.
- **Assumes:** docs/limits.md (named limits; no invented `max_tokens`) and docs/trust-boundary.md (error classification: a misclassification changes retry-versus-stop, never safety). A provider's reply is never trusted for a decision outside the proved turn.
- **Test:** `lung-check` (stream folding, classification, the codec), scripts/test_stream.sh, scripts/test_overflow.sh, scripts/test_mock_models.sh, scripts/test_models.sh, scripts/test_limits.sh, scripts/test_breaker.sh (the mock model only; never a paid call).
- **Owner:** the providers; captain for the codec.
- **Plan:** replace. A total, proved reply parser over the closed alphabet (HANDOFF 7.3: `Native` is not a round trip, it stays a handler until then) and the model call as a port with a conformance suite; the call breaker and the spend cap bound the damage meanwhile (docs/limits.md).
- **Covers:** `host:openrouter.ai` `host:api.individual.githubcopilot.com` `host:api.enterprise.githubcopilot.com` `module:Lung.Native` `module:Lung.Llm` `module:Lung.ModelCall` `module:Lung.Models` `module:Lung.Limits` `module:Lung.Breaker`

### T19. GitHub OAuth for Copilot (the one UNVERIFIED code in the closure)
- **What:** the token exchange and the device login, which need the live GitHub service: `Lung.CopilotNet` (the six UNVERIFIED definitions, 2,602 nodes) and `Lung.Copilot` (the credential file, mode check, request headers). A long-lived GitHub token lives at `~/.lung/oauth/`.
- **Enters:** `impl/Lung/CopilotNet.lean`, `impl/Lung/Copilot.lean`; hosts `github.com` and `api.github.com`.
- **Assumes:** docs/trust-boundary.md (Copilot credential: created empty and restricted before the secret is written, never printed). Whether GitHub's terms allow a non-editor client to present an editor's identity is the owner's decision (rung's O18).
- **Test:** `lung-check` (the credential suite) for `Lung.Copilot`; **none** for `Lung.CopilotNet`: it cannot run offline.
- **Owner:** captain (the terms question); GitHub for the service.
- **Plan:** replace. Put the exchange behind a credentials port with a mock conformance suite so it becomes a tested handler, and replace the `date` and `stat` spawns (T13); drop it if OpenRouter is the only provider in use.
- **Covers:** `module:Lung.CopilotNet` `module:Lung.Copilot` `host:github.com` `host:api.github.com`

## Handler code (ours, outside the proofs, named and tested but **not verified**)

These three entries (T20-T22) are the largest unverified mass we execute. Each module is classed `handler` by the closure gate only because a conformance suite is recorded in
`scripts/closure-handlers.txt` and Tier 1 runs it; the gate does not check that the suite is good, and "handler" never means "verified". The plan for all three is the same:
move what *decides* into the specification with theorems over it (the journal codec and `LungSpec.Refusal` are the worked examples: handler mass fell, spec rose, with round-trip
theorems), leaving only I/O. Moving mass without a theorem is relabeling, not verification, and this gate does not credit it.

### T20. Fleet verbs: Chief and Fleet (the largest block)
- **What:** `Lung.Chief` and `Lung.Fleet`: argument parsing, which acts to perform, reading a member's output (`settle`), wording. About 36k nodes of this decided things outside the spec before the first extraction.
- **Enters:** `impl/Lung/Chief.lean`, `impl/Lung/Fleet.lean`; `LungSpec.Chief.verb` and `Steward.verb` are the proved decisions they perform.
- **Assumes:** docs/decisions/0007-system-proof-architecture.md (section 11: a port is a contract plus an implementation plus a suite); the verb handlers contain no decisions, but nothing proves that.
- **Test:** scripts/test_core_steward.sh, scripts/test_steer.sh, scripts/test_core_chief.sh (the closure gate requires every verb name to appear in the suite).
- **Owner:** captain; the lung caretaker.
- **Plan:** replace. HANDOFF section 7, item 3: move `call` (argument parsing, which acts to perform) and `settle` into the spec as total functions with theorems.
- **Covers:** `module:Lung.Chief` `module:Lung.Fleet`

### T21. Interpreter, CLI and configuration glue
- **What:** `Lung.Interp` (performs `hostStep`'s actions), `Lung.CoreMain` (the CLI), `Lung.Roles` (profiles by `LUNG_ROLE`), `Lung.Env`, `Lung.Instructions` (AGENTS.md discovery) and `Lung.Ports` (tool ports).
- **Enters:** `impl/Lung/Interp.lean`, `impl/Lung/CoreMain.lean`, `impl/Lung/Roles.lean`, `impl/Lung/Env.lean`, `impl/Lung/Instructions.lean`, `impl/Lung/Ports.lean`.
- **Assumes:** docs/decisions/0006-one-core.md (a role is a profile, data, never a code path; no new role-specific code in the driver) and docs/decisions/0008-goal-and-yardstick.md (the driver only performs I/O through ports).
- **Test:** scripts/test_core.sh, scripts/test_core_recover.sh, scripts/test_core_gate.sh, scripts/test_cli.sh, scripts/test_instructions.sh.
- **Owner:** captain; the lung caretaker.
- **Plan:** replace. Shrink the driver to I/O: command-line and environment parsing and profile selection become total spec functions; `Interp` keeps only the performing of acts.
- **Covers:** `module:Lung.Interp` `module:Lung.CoreMain` `module:Lung.Roles` `module:Lung.Env` `module:Lung.Instructions` `module:Lung.Ports`

### T22. Persistence and intake handlers: journal, signature, inbox, store, instances, ledger, verifier
- **What:** `Lung.Jnl` (the journal as a port over the pinned library: the writer's lock, the key, the records' codec; the chained, signed, fenced journal), `Lung.Sign`, `Lung.Inbox` and `Lung.InboxPort`, `Lung.Store` (out-of-line content and the one redaction door), `Lung.Instances` (index, heartbeat), `Lung.Ledger` (the ask ledger) and `Lung.Verifier` (the finish gate's checks).
- **Enters:** `impl/Lung/Jnl.lean`, `impl/Lung/Sign.lean`, `impl/Lung/Inbox.lean`, `impl/Lung/InboxPort.lean`, `impl/Lung/Store.lean`, `impl/Lung/Instances.lean`, `impl/Lung/Ledger.lean`, `impl/Lung/Verifier.lean`.
- **Assumes:** docs/trust-boundary.md (the journal file, the journal signature) and `spec/LungSpec/Persist.lean` (the journal as a port, replay, `recover_eq`) plus the codec round trips in `spec/LungSpec/Codec.lean`; these are the best-specified handlers (the policy is the machine's, the implementation is the port).
- **Test:** `lung-check` (journal, inbox, verifier, ledger, store and instances suites, each with broken backends that must be rejected), scripts/test_journal_sig.sh, scripts/test_heartbeat.sh.
- **Owner:** captain; the lung caretaker.
- **Plan:** verify. These are the ports with generic suites; the plan is theorems generic over every compliant implementation (decision 0007 section 11) and, for the file backends, the contracts of T01 and T12.
- **Covers:** `module:Lung.Jnl` `module:Lung.Sign` `module:Lung.Inbox` `module:Lung.InboxPort` `module:Lung.Store` `module:Lung.Instances` `module:Lung.Ledger` `module:Lung.Verifier`

## The platform that gates merges

### T23. GitHub Actions (the CI runner, `actions/*`, `jdx/mise-action`, `ubuntu-latest`)
- **What:** `ci.yml` runs Tier 1 on every push to main, on the self-hosted `[self-hosted, fleet]` runners of the lung host (a manual dispatch with `fallback_hosted` uses GitHub-hosted `ubuntu-latest`). The runner image, `actions/checkout@v4`, `actions/cache@v4` and `jdx/mise-action@v2` are third-party code with the repository's token; they are tag-pinned, not commit-pinned.
- **Enters:** `.github/workflows/ci.yml` (the owner's merge: a workflow change is never agent-mergeable).
- **Assumes:** no written contract: that the runner runs `scripts/tier1.sh` honestly and that a cache hit does not change the build's meaning (the key hashes `impl/**`, `spec/**`, `substrate/**`, the lakefile and the toolchain).
- **Test:** none: nothing checks the CI platform (Tier 1 is also run by `scripts/land-direct` locally, so a lying runner cannot land by itself).
- **Owner:** captain (CODEOWNERS and the protected set).
- **Plan:** sandbox. Pin every action by commit SHA and keep `permissions: contents: read`; accept the runner image, because landing is gated by `scripts/land-direct` running Tier 1 on a clean checkout as well.
- **Covers:** `file:.github/workflows/ci.yml`

## The measuring tool (never shipped)

### T24. The footprint probe's counting allocator (`scripts/fgate-shim.c`, `impl/Lung/Footprint.lean`)
- **What:** 57 lines of C23 that wrap Lean's allocator entry points (`--wrap` of `lean_alloc_small_object_core`, `mi_malloc`, `mi_free`) and count allocations and live bytes, plus three do-nothing externs the probe uses so the compiler cannot float or drop its measured work. It is linked into the `lung-footprint` executable and, by `scripts/fgate.sh`, into a scratch copy of `lung-agent` in a temp directory; no shipped binary contains it and `lung-agent` never reaches the probe module (the closure walk does not list it).
- **Enters:** `scripts/fgate-shim.c`; `@[extern]` in `impl/Lung/Footprint.lean` (`fp_stat`, `fp_touch`, `fp_zero`), which no module imports.
- **Assumes:** no written contract: that the counters are honest (they count the wrapped entry points; an allocation made inside the runtime's own object file is not seen, which the baseline absorbs because it is the same on every run). A lying shim can only make a footprint number wrong, never the agent: it is a measurement, not a guard.
- **Test:** `scripts/fgate.sh --selftest` (the gate fails on a fatter machine, a raised budget, a low baseline; the measured numbers are exact on repeated runs).
- **Owner:** captain (the protected set lists the shim, the probe, the gate and both baselines).
- **Plan:** accept, because it is test-only and cannot change what the agent does; replacing the wrapped-allocator count with the runtime's own heap statistics would remove it.
- **Covers:** `extern:fp_stat` `extern:fp_touch` `extern:fp_zero`

### T32. The revert watchdog (`land-revert.yml`: a workflow that can push to main with a bot token)
- **What:** `.github/workflows/land-revert.yml` runs `scripts/land-revert` on a fleet runner when the Tier 1 job of a push to main failed (workflow_run of `ci`, conclusion failure, event push). It re-runs the whole Tier 1 to find the first failing commit and lands a revert of it through `scripts/land-direct` (every gate, the lander's own-files refusal, Tier 1 on the rebased tree, no inherited red), with `LUNG_BOT_TOKEN` (a push token) in the environment. An alert (exit 3) opens an issue. OFF unless the repository variable `LUNG_REVERT` is `on`.
- **Enters:** `.github/workflows/land-revert.yml` (the owner's merge: a workflow change is protected), `scripts/land-revert`, `scripts/land-direct`; the checkout is main's own tip, never a PR.
- **Assumes:** (contract: docs/decisions/0021-land-revert.md) that `scripts/land-direct` judges the revert as any change (a revert of the lander's own files is refused, 12, and becomes an issue: the owner lands it by hand); that `LUNG_BOT_TOKEN` can push to main and is not otherwise used; that the pinned Lean and the fleet runner give the same Tier 1 as the push CI (a failure that does not reproduce is never reverted, an infra failure is not either).
- **Test:** `scripts/test_land_revert.sh` (a real bare remote and the real lander: bisect, dependents, generated-file conflict, flake, infra, revert of a revert, a second culprit, hold, a culprit in the lander's own files; each with a negative) and its structural cases for the workflow (off by default, one watchdog at a time, never a pull-request trigger). Not run on a GitHub runner by any test.
- **Owner:** captain (CODEOWNERS and the protected set).
- **Plan:** sandbox. Off by default; `scripts/land-revert --dry-run` first; switch off with `gh variable set LUNG_REVERT --body off`.
- **Covers:** `file:.github/workflows/land-revert.yml`

## Pinned libraries (specified by their own proofs, counted by lung only on a hash match)

### T26. vbm-json: the verified JSON parser lung links as a pinned library (decision 0015)
- **What:** `witt3rd/vbm-json`, a Lean library (`LeanJson`, imports `Init` only) whose parser is proved sound and complete against the RFC 8259 grammar and equal to its reference (`parseFast_eq_parse`). lung's closure gate counts its executed mass as **specified** only while the library on disk is exactly the one `scripts/pinned-libs.lock` names (the lake manifest's rev, the checkout's HEAD and the spec_hash of its spec files); any mismatch counts the same mass as UNVERIFIED glue and the ratchets fail.
- **Enters:** `scripts/pinned-libs.lock`, `scripts/pinned-lib.py`, `lakefile.lean` and `lake-manifest.json` (the dependency, fetched by lake from the public `https://github.com/witt3rd/vbm-json.git` at the locked rev: no credential of any kind); the closure gate reads the verdict (`scripts/ClosureGate.lean`, `pinClass`).
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** the library's proofs, which are re-checked by `leanchecker --fresh` and nanoda in the library's own Tier 2 (`scripts/tier2.sh` of vbm-json at the pinned rev) and summarised by its obligation ledger and scorecard card (the card is issued on the scorecard host: lung does not rebuild `LeanJsonProofs`); the Lean compiler's C for it (T07) and the lake checkout of the locked rev.
- **Test:** scripts/test_pinned_lib.sh (a stale rev, an edited spec file, a fork, an unlocked package and a malformed lock all fail); the closure gate's own self-tests (`pinClass`, `pinOleans`).
- **Owner:** captain (the lock is not a protected path: nothing needs approval to change it); upstream vbm-json is ours (`witt3rd/vbm-json`).
- **Plan:** verify. Add the library's proof modules to lung's Tier 2 (`leanchecker`, nanoda) so the recheck is lung's own rather than the library's; until then the pin is a trusted-by-hash claim and says so.
- **Covers:** `pin:vbm-json`

### T31. vbm-llm: the wire contract of the LLM provider conventions, a pinned library (decision 0015, lane R3)
- **What:** `witt3rd/vbm-llm`, a Lean library (`VbmLlm`, imports `Init` and the `vbm-json` pin only) that reads the provider's reply (`OpenAI.decode`), folds its stream (`OpenAI.foldEvents`), normalizes the usage report (`Usage.tokens`), classes the finish reason and the HTTP status of a failure, each with proofs in its own `VbmLlmProofs`. lung counts its executed mass as **specified** only while the library on disk is exactly the one `scripts/pinned-libs.lock` names (the manifest's rev, the checkout's HEAD and the spec_hash of its spec files); a mismatch counts the same mass as UNVERIFIED glue and the ratchets fail.
- **Enters:** `scripts/pinned-libs.lock`, `lakefile.lean` and `lake-manifest.json` (the dependency, fetched by lake from `https://github.com/witt3rd/vbm-llm.git` at the locked rev: no credential of any kind once the repository is public); the closure gate reads the verdict as for T26. Its own dependency is `vbm-json` at the rev T26 pins (no diamond).
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** the library's proofs (`leanchecker --fresh` and nanoda in its own Tier 2, its obligation ledger and scorecard card; lung does not rebuild `VbmLlmProofs`), the Lean compiler's C for it (T07) and the lake checkout of the locked rev. That the stream's events are split as the convention says is lung's own code (`LungSpec.WireReply.events`) until the library's event splitter (`vbm-sse`) is pinned.
- **Test:** scripts/test_pinned_lib.sh (each fails on a stale rev, an edited spec file, a fork, an unlocked package), the closure gate's own self-tests, and the model-call suites of lung (`Lung.WireReplyCheck`, the mock-model scripts).
- **Owner:** captain (the lock is not a protected path: nothing needs approval to change it); upstream vbm-llm is ours (`witt3rd/vbm-llm`).
- **Plan:** verify, as T26: add the library's proof modules to lung's Tier 2.
- **Covers:** `pin:vbm-llm`

### T33. vbm-journal: the verified journal (a model, a driver over six OS operations and SHA-256, proved equal step for step), a pinned library (decision 0015; journal migration, slice 3)
- **What:** `witt3rd/vbm-journal`, a Lean library (`VbmJournal`, `Init` only) with its own trusted C shim table `native/vbm_journal.c` (write, fsync, fsyncDir, truncate, readFile, replace, sha256), and `VbmJournalProofs` (`impl_step_eq`, `impl_run_eq`: the driver over the shims' models is the slice-1 model: append-only, chain integrity, crash consistency, fencing, recovery, the signed head). Pinned at `059ce82` (slice 3 of the library: a flat-buffer reader, proved equal to the list reader, and the JSON-lines format lung writes, `Params.jsonl`, proved lawful); lung counts its executed Lean mass as **specified** only while the checkout is the one `scripts/pinned-libs.lock` names. Imported by `Lung.JnlLib` only (the adapter over `driveSigned`/`readB`, unwired; `Lung.Jnl` is still the journal the agent runs): wiring it and the deletion of the old handler code are the following slices.
- **Enters:** `scripts/pinned-libs.lock`, `lakefile.lean`, `lake-manifest.json`; the library's C is built by lake with the dependency and linked into the executables that import it. Its C is the library's ledger (S1-S7, P1-P3 in its `docs/trust-ledger.md`), tested there against the Lean models.
- **Assumes:** docs/decisions/0015-pinned-library.md; the library's own `docs/trust-ledger.md` (S1-S7, P1-P3). **Trusted, not re-proved here:** its proofs (its own Tier 1 and Lean kernel), its C shims, the Lean compiler's C for it (T07).
- **Test:** scripts/test_pinned_lib.sh; the library's own differential and crash tests (its Tier 1).
- **Owner:** captain; upstream vbm-journal is ours (`witt3rd/vbm-journal`, the vbm-foundation lane).
- **Plan:** verify, as T26; replace T01's `substrate/journal.c` with this shim table.
- **Covers:** `pin:vbm-journal` `module:VbmJournal.Real` `module:VbmJournal.Sha256`

### T34. vbm-context: context reduction under fixed budgets (the pointer excerpt, old-block elision, the primary prompt, the typed state, the tail), a pinned library (decision 0015; the context lane)
- **What:** `witt3rd/vbm-context`, a Lean library (`VbmContext`, `Init` only, no dependency) with `VbmContextProofs`: the excerpt is a pure view of a text over a fixed byte budget (head, note, tail; the whole is the caller's to keep), elision replaces old bulky blocks by one-line placeholders naming a store handle in one counted batch and never touches the first block or the latest turns, and none of it reads a model's context window. Pinned at `47aa8f4`; lung counts its executed Lean mass as **specified** only while the checkout is the one `scripts/pinned-libs.lock` names. Imported by `Lung.Store` (`VbmContext.fits`, `excerpt`: the pointer excerpt of a tool output, whole text stored first) and `LungSpec.Context` (`VbmContext.elideOld`, through the adapter `Block.view` / `applyMarks`: old-block elision); lung's own `LungSpec.Excerpt`, `elideUntil`/`elideMid`/`elideFirst` and their proofs are deleted. Not imported: the primary prompt, the typed state, the tail, the request (lung's own preamble, handoff note and edit notice stay).
- **Enters:** `scripts/pinned-libs.lock`, `lakefile.lean`, `lake-manifest.json`. No C.
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** its proofs (its own Tier 1 and Lean kernel), the Lean compiler's C for it (T07).
- **Test:** scripts/test_pinned_lib.sh.
- **Owner:** captain; upstream vbm-context is ours (`witt3rd/vbm-context`).
- **Plan:** verify, as T26. The wired parts carry no proof of their own in lung: the excerpt's bound (`excerpt_len_le`) and head-and-tail theorems, the elision's idempotence, epoch and protected-block theorems are the library's (`VbmContextProofs`, not imported); lung proves the adapter's facts (`fit_keep`, `fit_noop`, `fit_unchanged_or_break`, `fit_admitted`) and the window-independence of the derived numbers (`ctxLimitOf_window_free`, `admit_window_free`).
- **Covers:** `pin:vbm-context`

### T35. vbm-simd: the bit-parallel kernels `vbm-json` is built on, a pinned library and one trusted C header (decision 0015)
- **What:** `witt3rd/vbm-simd` (`VbmSimd`, `Init` only), a dependency of `vbm-json` (from c0d7830) that lake pulls into lung's manifest as an inherited package at the rev `vbm-json` names. The parser and the printer of `vbm-json` run its compiled modules, and the generated C of `LeanJsonSimd` is compiled with its one trusted header `include/vbm_simd.h` (`-include`): about 100 lines of `static inline` C, the bodies of the `@[extern]` primitives whose Lean bodies are their specification (8-byte load, 4 and 8-byte stores, trailing-zero count, the CPU test, the AVX2 class masks, the short append). A wrong C body is a bug no Lean proof sees; the library's own ledger (T11, T12, T14 of vbm-json) carries the argument and its tests.
- **Enters:** `scripts/pinned-libs.lock`, `lake-manifest.json` (inherited), `.lake/packages/vbm-simd/include/vbm_simd.h`, and a build-time symlink: `vbm-json`'s lakefile names the header as `<its own dir>/.lake/packages/vbm-simd/include/vbm_simd.h`, but as a dependency lake puts vbm-simd beside it, so `scripts/tier1.sh` links that path to the real checkout (an upstream defect of vbm-json's lakefile, worked around the same way in vbm-llm).
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** the library's proofs and the header, the Lean compiler's C for it (T07) and the checkout of the locked rev; the lock's SPEC_PATHS for `vbm-json` also cover `LeanJsonSimd/` (the code that runs).
- **Test:** scripts/test_pinned_lib.sh; the model-call suites of lung and `Lung.WireReplyCheck` run the parser on every recorded reply.
- **Owner:** captain; upstream vbm-simd is ours (`witt3rd/vbm-simd`).
- **Plan:** verify, as T26.
- **Covers:** `pin:vbm-simd`

## The wake path today (what starts an agent, outside the proofs; decision 0016 replaces it slice by slice)

Four things decide when the chief runs and none is in the closure: a bash script with embedded Python, a systemd unit that fires it, a second host that watches it, and a directory the
principal writes to. Each is named here so the gate knows the wake path (0016 section 12). Their keys are derived from the tree (`scripts/trust-ledger-check.sh`): the script is a file,
the unit and the dead-man are derived from the script's own words (it says it is run from a timer and read by a dead-man), the resolutions directory from the driver's source. A key
vanishes only if that text is deleted, and then its entry covers nothing and fails: removing either is a protected edit.

### T27. scripts/chief-run: the tick (a mutex, the off switch, a liveness gate, a pre-check, four embedded Python blocks)
- **What:** 127 lines of bash with about 74 lines of embedded Python in four blocks. It takes a `flock` on the chief dir, honours the off switch, reads `lung-agent ls` by column position and the beat file by field position (the liveness gate, exit 3 when the chief is dead), then **decides whether a run is due**: the Python re-implements what a well-formed ask is (`Ledger.parseBody`), the chief's record (last item record per ask wins, read **without** verifying its chain) and the item cap. It then starts `lung-agent` under `timeout` and appends the outcome line. It has drifted from its spec twins twice (`d6d4d37`, `d2e4ee2`, both 2026-11-05).
- **Enters:** `scripts/chief-run` (a protected path); runs as the fleet-ops unit of T28 on chef, with `gh` (T14), `python3` (T09's interpreter), `flock` and `timeout` (T17).
- **Assumes:** docs/queue.md (the tick's contract: an idle tick costs zero model calls, a dead chief is refused, the off switch silences it) and docs/decisions/0010-liveness-by-heartbeat.md. The three duplicated decisions have proved twins in `spec/LungSpec` (`Asks.parseBody`, `Chief.open`, `State.inFlight`); nothing checks that the Python agrees with them except the tests below, and the column and field positions it parses are no written contract.
- **Test:** scripts/test_chief_run.sh (mock model, file and `gh`-shim ledgers: idle is zero calls, one ask is one run, a held ask is idle, a second runner leaves, a dead chief is refused, the off switch). No differential test against the spec yet (decision 0016 slice W2).
- **Owner:** captain; the lung caretaker.
- **Plan:** replace. **Proved: no** (nothing about this script is proved; its three decisions have proved twins elsewhere, the script is tested only). **Retired by slice T4** (delete the Python after the shadow soak of W3). Slice W3 adds a shadow (`LUNG_WAKE_SHADOW=1`, default off) that asks `lung-agent wake` the same question after each tick and logs `same|DIFF` to `wake-shadow.log`, changing nothing the tick does. Decision 0016: the decisions move into `LungSpec.Wake` as one proved function (`wants`, `wake_iff`, `idle_wake_free`, `off_never_wakes`, `dead_never_started`), `lung-agent wake` applies them, `chief-run` calls it in shadow behind a flag and is deleted after a clean soak (slices W1, W2, W3, T4).
- **Covers:** `file:scripts/chief-run`

### T28. The tick unit (fleet-ops `lung-chief-tick.service` and `.timer`, on chef)
- **What:** a systemd user oneshot that runs `scripts/chief-run` every 15 minutes (`OnUnitActiveSec=15min`) with `GH_TOKEN` minted per command from the witt3rd `gh` login and the whole run wrapped in `doppler run -p fleet -c dev_work`. It sets the caps (`LUNG_MAX_ITEMS`, `LUNG_CALLS_PER_HOUR`, `CHIEF_RUN_TIMEOUT`), the pinned binary and `LUNG_LEDGER_WRITE=1`. Disabled by default (`lung_chief_tick_enabled: false`). It lives in the fleet-ops repo, not here.
- **Enters:** `witt3rd/fleet-ops` `files/systemd/chef/lung-chief-tick.{service,timer}` and `inventory/group_vars/all.yml`; converged from roger by `bin/fleet apply`. The only thing in lung that names it is `scripts/chief-run`'s header ("run it from a timer").
- **Assumes:** docs/queue.md (the timer spec for fleet-ops). The unit file and the script's contract are two copies of the same facts (the caps, the chief dir, the ledger) and nothing here checks that they agree.
- **Test:** none in lung (fleet-ops's own converge checks and the idle-tick test of T27 are the nearest); decision 0016 slice T1 replaces this unit with a timer producer that calls the door.
- **Owner:** fleet-ops (captain applies from roger); the lung caretaker for the contract.
- **Plan:** replace. **Proved: no** (a unit file; outside lung and outside Lean). **Retired by slice T1** (fleet-ops: the unit calls the door and `lung-agent wake`; the old unit goes at T4). Slice T1 of decision 0016: the unit becomes `lung-agent wake` (a level `tick`), on et under a mock model first; chef stays disabled until the owner enables it.
- **Covers:** `outside:tick-unit`

### T29. The dead-man (fleet-ops `bin/lung-deadman` and its units on x and mcfeely, alert-only)
- **What:** `bin/lung-deadman`, a 120-line bash script outside lung's fleet, run every minute by x (`check`) and by mcfeely (`probe`, which also watches that x's check keeps running). It reads the chief's `status` file and the beat sidecar over `ssh` and alerts the owner (journal, firstmate's inbox, a desktop notice) when status says `refused`, is older than two ticks, or a live chief's beat is stale. It is a third reader of the beat file: fields by position (`awk`), a 120 s threshold where the spec says 30 s, no lock check. It never writes lung state.
- **Enters:** `witt3rd/fleet-ops` `bin/lung-deadman` and `files/systemd/{x,mcfeely}/lung-deadman*.{service,timer}`; reads what `scripts/chief-run` writes (`status`) and the beat file of `Lung.Instances` (T22).
- **Assumes:** docs/decisions/0010-liveness-by-heartbeat.md (a chief is alive iff its lock is held or its beat is fresh; the spec's `Heartbeat.state` is the one definition). The script does not compute it: `ssh` reachability, the remote clock and the file format are no written contract.
- **Test:** none in lung (`lung-deadman selftest` in fleet-ops sends one alert down every channel). A blind observer is not rejected by any test yet (decision 0016 section 15, attack 8).
- **Owner:** fleet-ops; the lung caretaker for what it reads.
- **Plan:** replace. **Proved: no** (a bash script outside lung; the spec's `Heartbeat.state` is proved but this reader does not compute it). **Retired by slice T2** (fleet-ops). Slice T2 of decision 0016: the dead-man runs `lung-agent ls --check` (the spec's `Heartbeat.state`, `ls_exit_zero_all_alive_or_retired`) plus the status age, replacing the awk reader; the two hosts that watch each other are the owner's call (chef and x).
- **Covers:** `outside:dead-man`

### T30. resolutions/KEY.txt: the principal's answers, a second wake source
- **What:** the files `$LUNG_CHIEF_DIR/resolutions/KEY.txt`, written by `lung-agent resolve KEY "answer"` (or by hand), are how the principal answers a held item; their existence **wakes the chief** (the pre-check of T27 counts a held or done item whose `hold_key` has a file as work) and their text is read by `Chief.resolutions` and decided by `LungSpec.ChiefEntry.resolutions`. Nobody wrote the directory down as a producer: any process of the user can drop a file in it, and the file name is the whole identity of the sender.
- **Enters:** `impl/Lung/Chief.lean` (`Chief.resolutions`, the `resolve` verb) and `scripts/chief-run` (the wake test); the file system (T12).
- **Assumes:** spec/LungSpec/ChiefEntry.lean (what a resolution changes) and docs/queue.md. Provenance is not stated anywhere: a file carries no signer or channel, so a resolution is trusted because of who can write the directory, not because of what it says (decision 0016 D2).
- **Test:** scripts/test_chief_run.sh (a resolution of a hold wakes exactly one more run) and scripts/test_core_chief.sh (`lung-agent resolve` reaches the chief).
- **Owner:** captain; the lung caretaker.
- **Plan:** replace. **Proved: no** (the answer's effect is proved in `ChiefEntry`; that a file is from the principal is not). **Retired by slice D2** (resolutions become owner `steer` items through the door; the directory poll goes at T4 with the pre-check). Slice D2 of decision 0016 puts resolutions behind the door as `steer` items from the owner channel, stamped by the door's registry, and the pre-check's directory poll is deleted at zero references.
- **Covers:** `fs:resolutions`

### T31. Lung.Wake: the reader of `lung-agent wake` (decision 0016, slice W2)
- **What:** the handler of `lung-agent wake` (`impl/Lung/Wake.lean`, one definition to read each thing): it reads the runner lock, the environment, the agent's beat and the instance index, the ledger (`Lung.Ledger`, `gh` for a charter), the chief's queue journal (read-only, its chain verified; a bad chain throws) and the resolutions directory into the spec's `Reads` and `Facts`, and prints what `LungSpec.Wake.Reads.report` returns. It starts nothing and writes nothing in W2. Every decision (gates, verdicts, the chief's wants, the refusal's wording, the exit code) is `LungSpec.Wake`; the deciding-code detector finds none in it.
- **Enters:** `impl/Lung/Wake.lean`, called from `impl/Lung/CoreMain.lean` for the `wake` command of `LungSpec.Cli`.
- **Assumes:** spec/LungSpec/Wake.lean (the contract: `wake_iff`, `facts_irrelevant`, `wants_new_iff_verb_takes`) and docs/decisions/0016-wake-and-work.md. Not proved: that the reads are what is on disk (the lock, the beat file, the index, the ledger's answer, the chain).
- **Test:** scripts/test_wake_diff.sh (the differential test: the old tick's pre-check against `lung-agent wake` over a seeded corpus, the two drifts of 2026-11-05 as cases, mutants that put each drift back and must differ, the liveness gate, the held lock and the off switch).
- **Owner:** captain; the lung caretaker.
- **Plan:** replace. **Proved: no** (reading only; the decisions are proved). Slice D3 moves the lock, the levels and the spool into the door's reads; `scripts/chief-run`'s Python is deleted at slice T4.
- **Covers:** `module:Lung.Wake`
