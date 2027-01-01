# The trust ledger

One file listing **everything outside our direct control that lung executes or depends on**: code we did not prove, code we did not write, and facilities we assume. It
exists because of `~/donald-azkg/lean4c.md` section 0 (verified by construction is the first priority; the size of the unverified base and the handling of its boundary is
the most critical measure) and decisions 0007/0008. A boundary with no entry here does not land (``land-lean trust` (`scripts/trust-keys-lung.sh` for the lung-specific keys), Tier 1).

**Snapshot at the commit that added this file** (closure gate, `lung-agent`): specified (`spec`) 342 definitions, 42,943 expression nodes; handler 400 definitions, 124,318 nodes;
UNVERIFIED 6 definitions, 2,602 nodes; boundary (our `@[extern]`s in the closure) 4. So **about 25% of the executed mass of our own code is specified; about 73% is handler code
that is only *named and tested*** (entries T20-T22 below, which are the largest item here and the one the plan is to shrink), and the C, the libraries, the compiler and the OS
come on top. A *handler* is not verified (`docs/verified-map.md`). The numbers move: `lake env lean --run scripts/ClosureGate.lean`.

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
- Not covered by the gate (say so rather than pretend): a tool called from a script that is not on the watch-list in ``land-lean trust` (`scripts/trust-keys-lung.sh` for the lung-specific keys), and the *quality* of an entry's prose
  (the Test it names is checked to exist, not to be good; that is review's job). The ledger is reviewed on a schedule for this weakness (lean4c.md 0.3 rule 4).

The count printed on every run, in `scripts/land-direct`'s summary and in PR bodies: `trust ledger: N entries (... gaps)`.

Entry format: **What** it is; **Enters** where it enters (files, extern declarations); **Assumes** what the machine assumes of it (the contract); **Test** the conformance test that can fail; **Owner**; **Plan**.

## The C substrate and what it links

### T01. The journal's durable I/O and digest: `Lung.Durable` over the pinned library's shim table (was `substrate/journal.c`, deleted in the journal migration)
- **What:** `Lung.sha256Hex`, `Lung.appendDurable` (write, fsync, fsync of the directory) and `Lung.truncateDurable`, three Lean definitions over the library's `@[extern]` shims (`VbmJournal.realWrite`, `realFsync`, `realFsyncDir`, `realTruncate`, `sha256`; the C is the library's `native/vbm_journal.c`, T33). The journal itself is `Lung.Jnl` over the library's driver; lung has no C of its own for it. The 126 lines of `substrate/journal.c` are gone.
- **Enters:** `impl/Lung/Durable.lean`; used by `Lung.Store` (the reasoning log's files) and `Lung.sha256Hex`'s callers. The journal's records and signature go through `VbmJournal.driveSigned` (T33), not through here.
- **Assumes:** docs/trust-boundary.md A1-A11 (the file-append contract that the retired Substrate spec once stated was retired as dead); the C meeting that contract is the library's (its ledger S1-S7, tested against its Lean models) and is *not* proved; `fsync` honesty is the kernel's (T12).
- **Test:** `lung-check` (impl/Lung/SubstrateCheck.lean: verbatim bytes, errors reported, truncate does not create, SHA-256 known answer, over the real shims); the library's own differential and crash tests; scripts/test_journal_sig.sh.
- **Owner:** captain (CODEOWNERS: `substrate/`, `docs/trust-boundary.md`).
- **Plan:** accept, because the library's SHA-256 and shims are its to verify (T33) and lung keeps no C of its own for them.
- **Covers:** `module:Lung.Durable`

### T02. http.c: HTTP/1.1 over TLS, the cancel eventfd, blocking DNS
- **What:** 396 lines of C23 that parse and frame HTTP (status, headers, chunked bodies, `Retry-After`), drive the OpenSSL handshake, poll a cancel eventfd and resolve names with `getaddrinfo`. It parses untrusted network data in C.
- **Enters:** `substrate/http.c`; `@[extern]` in `impl/Lung/Http.lean` (`lung_http_open|write|read|close` and `lung_cancel_new|fire|close`); the Lean side `Lung.Http` (`httpPost`, `httpRequest`, `classifyError`); `impl/Lung/PoolQueue.lean` (`lung-queue fleet-publish` makes one `PUT` of the fleet view with `Lung.httpRequest` to the edge ingest URL of the host profile, with `Authorization: Bearer <token>`: the token is read from the environment variable the profile NAMES and goes to the substrate and nowhere else; the substrate accepts the method `PUT` besides `GET` and `POST`; `LungSpec.FleetPublish` decides what the answer means).
- **Assumes:** docs/trust-boundary.md H1-H5 (bounded 8 MiB response or an error, peer and host verified, cancel and deadline end the call, errors tagged for `classifyError`, CR/LF refused). H5 by inspection, H2 trusted (T03/T04), blocking DNS is outside the deadline. No Lean port states it yet.
- **Test:** `lung-check` (provider-error classification table against recorded substrate errors) and scripts/test_stream.sh, scripts/test_overflow.sh (offline mock, end to end), and scripts/test_fleet_publish.sh (the `PUT` with a bearer token against the mock edge ingest: a 2xx, a 401, a 422, an unreachable edge; the token in no output). The response parser is not fuzzed; H5 has no test.
- **Owner:** captain (CODEOWNERS: `substrate/`).
- **Plan:** replace. Move framing and header and chunk parsing into Lean (a total, proved parser over bytes) so the C only moves bytes and handshakes; fuzz the parser meanwhile; asynchronous DNS. Verification of the remaining C is not a goal (OpenSSL, T03).
- **Covers:** `file:substrate/http.c` `extern:lung_http_open` `extern:lung_http_write` `extern:lung_http_read` `extern:lung_http_close` `extern:lung_cancel_new` `extern:lung_cancel_fire` `extern:lung_cancel_close` `module:Lung.Http` `os:eventfd` `os:dns`

### T03. OpenSSL (libssl, libcrypto), linked statically from the Lean toolchain
- **What:** the TLS stack and the digests. Linked statically (`ldd` on `lung-agent` shows no libssl or libcrypto), so its version is whatever the pinned Lean release bundles.
- **Headers (2026-11-16):** the C is compiled against the OpenSSL 3.6 headers VENDORED in `substrate/openssl-3.6/` (3.6.5, Apache-2.0), first on the include path, and not against the host's: the toolchain links 3.6.0, and a host whose system OpenSSL moved to 4.1 (chef, after an update) had been compiling against a different major ABI than it linked, and failed on a deprecation before anything could show whether it also ran wrongly. `substrate/http.c` asserts the headers are 3.6 at compile time and checks the linked library's major and minor against them at the first handshake (a mismatch refuses the call: "openssl header and library versions differ"). Headers 3.6.5 over a library 3.6.0 is the same series, a patch-level difference that every host already had.
- **Enters:** `lakefile.lean` (`-lssl -lcrypto` for `lung-agent`, `lung-sim`, `lung-check`); `substrate/http.c`.
- **Assumes:** docs/trust-boundary.md H2 (certificate chain and host name verified, TLS 1.2 or later) and A9 (SHA-256 and HMAC are what the standard says). **trusted**, nothing checks it at run time.
- **Test:** scripts/test_stream.sh and scripts/test_overflow.sh exercise `substrate/http.c` (statically linked with OpenSSL) end to end against the plain-HTTP mock, and `lung-check` (`impl/Lung/SubstrateCheck.lean`) checks SHA-256 and HMAC-SHA256 against FIPS 180-4 / RFC 4231 test vectors; compile-time `_Static_assert` and first-handshake version checks enforce 3.6 header/library agreement (live TLS peer/hostname verification H2 is exercised on real provider calls, with no offline bad-certificate test yet).
- **Owner:** upstream OpenSSL, via the Lean release; captain pins it (`lean-toolchain`) and replaces `substrate/openssl-3.6/` with the headers of whatever series the toolchain then links.
- **Plan:** accept, because no verified TLS stack is available to a Lean/C build today and a hand-written one would be worse; the exposure is bounded by T02's contract (one request, bounded response, no redirects or proxies) and credentials are sent only over verified TLS. Revisit when a verified implementation exists (HACL*-based).
- **Covers:** `lib:ssl` `lib:crypto`

### T04. The CA bundle and the system clock
- **What:** `/etc/ssl/certs/ca-certificates.crt` (or `SSL_CERT_FILE`) is the root of trust for every provider connection; certificate validity depends on the system clock; the call breaker, heartbeats, retry sleeps and Copilot token expiry read time (`Std.Time.Timestamp` through `impl/Lung/Clock.lean`, `time()` in the substrate).
- **Enters:** `substrate/http.c` (the CA path), `impl/Lung/Clock.lean` (`Lung.Clock.nowMs`, read by `Breaker` and `Copilot`), `substrate/http.c` deadlines; `impl/Lung/PoolQueue.lean` (`lung-queue fleet-view` reads `Std.Time.Timestamp.now` for `now`, and the host profile's and the charters' files; `LungSpec.FleetViewRun` decides what they mean; `lung-queue fleet-publish` reads the same, the environment variable that holds the edge token, `$LUNG_HOME/fleet-published.json` and writes it by a temp file and `rename`; `LungSpec.FleetPublish` decides).
- **Assumes:** docs/trust-boundary.md H2 (peer verified against the system bundle). A wrong clock or a planted CA breaks it silently. **trusted**.
- **Test:** scripts/test_breaker.sh exercises `Lung.Clock.nowMs` (via `Lung.Breaker`) at the process boundary, and scripts/test_fleet_view.sh and scripts/test_fleet_publish.sh exercise `Std.Time.Timestamp.now` in `lung-queue` against mocks (no offline test presents a bad TLS certificate or a skewed clock).
- **Owner:** the host (fleet-ops manages the CA bundle and time sync); captain.
- **Plan:** accept, because the bundle and clock are operating-system policy on every fleet host; add a TLS negative test (expired and wrong-host certificates must fail) so H2 is at least tested.
- **Covers:** `ca-bundle` `os:clock` `module:Lung.Clock`

### T05. libc (glibc) and the kernel's syscall surface
- **What:** the dynamic C library (`libc`, `libpthread`, `libdl`, `librt`, `libm`) every compiled piece links, including its allocator, `getaddrinfo` and stdio.
- **Enters:** every `.c` we emit or write; `lung-agent` links it dynamically.
- **Assumes:** docs/trusted-compiler.md and docs/trust-boundary.md (A10 for file semantics). Only the substrate is checked, and only by symbol: the denylist in scripts/symbols.deny forbids unbounded libc symbols (`strcpy`, `sprintf`, `system`, `fork`, ...) in `substrate/*.o`. The Lean runtime's own libc use is not gated.
- **Test:** the symbol gate (scripts/symbols.deny, Tier 1, with a negative self-test).
- **Owner:** the host OS (Arch); captain.
- **Plan:** replace. Bare metal (the roadmap): a link with no libc malloc, arenas and `io_uring`; until measured need asks for it, accept because the gate bounds what *we* call.
- **Covers:** `libc`

## The Lean toolchain

### T06. The Lean runtime and standard library
- **What:** `lean.h`, the reference-counting and allocation runtime, `Init`, `Std` and `Lean` (JSON parsing is `Lean.Json`). The closure reaches 1,842 toolchain definitions; they are not measured as ours.
- **Enters:** every compiled Lean module; `substrate/*.c` includes `<lean/lean.h>` and relies on its string and `IO` result layout.
- **Assumes:** docs/trusted-compiler.md (sound runtime, extraction preserves semantics). A runtime bug is outside every proof.
- **Test:** scripts/cgate.py (the emitted C reachable from the machine: allocation, indirect calls, refcounts, **no panic path**) and `lung-check` on the real header.
- **Owner:** Lean FRO (upstream); captain pins the release (`lean-toolchain`, `mise.toml`).
- **Plan:** accept, because rebuilding Lean's runtime is out of reach and it is pinned; shrink the exposure by reporting the toolchain-definition count in the closure gate and by the bare-metal item (T05) that replaces the allocator.
- **Covers:** `lean-runtime` `toolchain:Init` `toolchain:Std` `lean-compiler` `clang-lld`

### T07. The Lean compiler, the C compiler and the build pins
- **What:** Lean's translation (term to LCNF to IR to C) of everything we proved, the C compiler (`cc`, `-std=c2x -O2`) for the substrate and the emitted C, `lake`, and the release tarball `mise` installs. Nothing proves the emitted C agrees with the specification.
- **Enters:** `lean-toolchain`, `mise.toml`, `lakefile.lean` (`buildO ... "cc"`).
- **Assumes:** docs/trusted-compiler.md (what is trusted, what the gates check, the four options to stop trusting it). `Lean.trustCompiler` is not used by our proofs (grep) but is permitted in nanoda's config (T08).
- **Test:** scripts/cgate.py and scripts/fbip.py (properties of the emitted C, not equivalence to the spec); the closure gate counts what executes.
- **Owner:** Lean FRO and the C toolchain upstream; captain.
- **Plan:** verify. Translation validation of the step functions (docs/trusted-compiler.md option 1, or differential testing, option 2, as the first step); drop `Lean.trustCompiler` from nanoda's list.
- **Covers:** `file:lean-toolchain` `file:mise.toml` `file:lakefile.lean` `tool:cc` `tool:lake` `tool:mise`

## The guest, its jail and the processes we start

### T08. leanchecker (the proof replay, Tier 1)
- **What:** Lean's own `leanchecker --fresh`, run by `land-lean recheck` over `LungSpec` and `Lung` and everything they import (the vendored libraries and Lean's core included): every declaration goes through the kernel again, in a fresh process, from the compiled files. It checks proofs; nothing here runs inside `lung-agent`, but "proved" depends on it.
- **Enters:** `scripts/tier1.sh` (started in the background at the axiom gate, collected before `tier1: ok`); `.land/lean.conf` (`LAND_LEAN_RECHECK_MODULES`).
- **Assumes:** docs/trust-boundary.md (T08: `leanchecker --fresh` replays every declaration in `LungSpec`, `Lung`, and their transitive imports in a fresh kernel process, catching skipped kernel checks or unverified `.olean` files; a bug in the Lean kernel itself is shared and not caught, as T01 trusts the kernel).
- **Test:** `land-lean recheck --selftest`, run first in every Tier 1 (`.land/tool/lean/recheck-selftest.sh`): a true theorem is accepted, a false one added with the kernel check skipped is rejected, and a checker that accepts everything fails it.
- **Owner:** Lean FRO; the owner.
- **Plan:** accept because it is the toolchain's own tool (T01); a second, independent implementation (nanoda) is what would catch a kernel bug, and it needs an export step and its own pin: not wired.
- **Covers:** `tool:leanchecker`

### T09. The Python guest (the agent's general-purpose hand)
- **What:** `guest.py` (about 540 lines of Python, including `par`: read-only helpers run in threads) and the `python3` it runs on execute model-written code. The agent writes the program; we neither proved nor wrote it.
- **Enters:** `impl/Lung/guest.py`; `Lung.Python` (`impl/Lung/Python.lean`) starts it under `bwrap` and frames the exchange.
- **Assumes:** docs/trust-boundary.md P1 (a call returns a bounded result or a failure, never both; a strike over the timeout kills the process group). The result is untrusted text; the machine decides nothing from it except through the proved turn.
- **Test:** `lung-check` (the Python suite, `Lung.Py.selfTest`) and `guest.py --selftest` run on the real jail (impl/Lung/guest.py).
- **What survives a restart** (`namespace.pkl`, format 2, one pickle per value): after every strike that names a variable, binds, imports, deletes or defines (`_may_change`), and at exit, the whole namespace as it then is (atomic temp file and rename; a value that cannot be pickled is dropped and said once; a value that no longer loads is dropped alone). Lost: what the strike in flight changed when the host killed the guest (as before); a change made behind a strike's back (a thread) after the last such strike, unless the guest exits cleanly; which parts of two *different* values were one shared object (two names for one object are kept as one).
- **Owner:** captain; `python3` is the host's.
- **Plan:** sandbox. Contained by T10; shrink by moving the framing and result bounding into Lean (the guest keeps only `exec`), and keep the workspace a throwaway worktree.
- **Covers:** `file:impl/Lung/guest.py` `module:Lung.Python` `module:Lung.JailPort` `tool:python3`

### T10. bubblewrap and the kernel's namespaces (the jail)
- **What:** `bwrap` 0.13 plus Linux user and mount namespaces: the host read-only, `$HOME` an empty tmpfs, a cleared environment, no network unless `LUNG_JAIL_NET` is set.
- **Enters:** `impl/Lung/Python.lean` (`bwrap`, with a startup probe); the CI workflow installs it.
- **Assumes:** docs/trust-boundary.md P2 (the jail hides credentials and the network as described). The strength of the jail is **trusted**: it is only as strong as bubblewrap and the kernel.
- **Test:** `guest.py --selftest` checks each property on the real jail (impl/Lung/guest.py); scripts/test_overflow.sh drives the python tool through it.
- **Owner:** upstream bubblewrap and the kernel; captain.
- **Plan:** sandbox. It *is* the sandbox; accept the residual, because a namespace escape is a kernel bug and every defence in depth we could add (seccomp, no shared uid) is a separate slice; the other half is not putting secrets in the workspace.
- **Covers:** `tool:bwrap`

### T11. Process spawning: members, crews, validators and the scripts they run
- **What:** (retired 2026-11-17, decision 0049: `Lung.Members` started the steward's crew, validators and deliver step, and went with the steward and the chief.) What remains of process spawning is the interpreters' own: `lung-work`, `lung-serve` and the pool's tools, ledgered in T45, T47 and T48.
- **Enters:** none now; the OS process model; `bash`.
- **Assumes:** docs/trust-boundary.md P3 (a member is its own process; its journal is its own). Which command to run is chosen by handler code (T20), not by the spec.
- **Test:** scripts/test_task.sh.
- **Owner:** captain; the commands are our own scripts (listed under T16 and T17).
- **Plan:** replace. A spawner port with a stated contract (P3) and the choice of command moved into the spec as data; the depth guard (`LUNG_DEPTH`, tested) stays until a proof replaces it.
- **Covers:** `os:process` `tool:bash`

### T12. The operating system's file semantics (`flock`, `rename`, `fsync`)
- **What:** the one-writer fence is an exclusive `flock` on `<journal>.lock`; the inbox, the signature, the heartbeat and the Copilot credential appear whole by `rename`; durability is the kernel's `fsync` (A1, A10).
- **Enters:** `impl/Lung/Jnl.lean` (`tryLock`), `impl/Lung/Inbox.lean`, `impl/Lung/InboxPort.lean`, `impl/Lung/Sign.lean`, `impl/Lung/Instances.lean`, `impl/Lung/Copilot.lean` (`IO.FS.rename`), the library's `vbm_fsync` and `vbm_replace` (T33).
- **Assumes:** docs/trust-boundary.md A8 and A10: a local file system, rename atomic, `flock` released when the holder dies, `fsync` success means durable; an NFS or rclone mount voids them. Liveness by lock: docs/decisions/0010-liveness-by-heartbeat.md.
- **Test:** `lung-check` (the journal suite: one live writer, torn tails), the library's crash test (T33) and scripts/test_heartbeat.sh (a killed, wedged or crashed writer is dead). Nothing refuses a journal path on a network file system.
- **Owner:** the host OS and file system; captain.
- **Plan:** accept, because the kernel is the only authority on file semantics and the fleet's journals live on local disk; add a startup refusal for network mounts (so the assumption is checked, not documented).
- **Covers:** `os:flock` `os:rename`

## Tools our code and our scripts call

### T13. Host utilities run by handler code: `stat`, `df` and `nproc` (with the retired `date` and `chmod`)
- **What:** (`nproc` added 2026-11-16) the two coreutils run as processes by handler code, each answering one number: `stat -c %a` for the credential file's mode check (the Copilot suite), and `df --output=avail -BG DIR` for the free space of a directory (`Lung.DispatchHost.dfGb`, the dispatcher's host reading: the one data line of `df`'s answer, truncated to its digits). The clock is no longer a process (`Lung.Clock.nowMs` reads `Std.Time.Timestamp`: the `date +%s%3N` number, milliseconds since the epoch) and the ledger's test shims take their mode from `IO.setAccessRights`, so `date` and `chmod` left this entry: nothing under `impl/` spawns them any more (the checker requires no key for them), while the clock they read is still `os:clock` in T04, from `substrate/http.c`. `nproc` prints the machine's core count, which `Lung.Check.cores` reads to size the window of the parallel `lung-check` run (one suite per core at a time, each its own process): a figure it cannot read is 1, so the run goes one suite at a time; it never refuses and never changes what any suite checks.
- **Enters:** `impl/Lung/Copilot.lean` (its suite); `impl/Lung/DispatchHost.lean` (`dfOut`, unwired: nothing imports it yet); `impl/Lung/Check.lean` (`cores`, `slide`: the parallel runner).
- **Assumes:** docs/trust-boundary.md (T13: `stat -c %a` prints the octal mode; `df --output=avail -BG DIR` prints a header line and data line whose integer prefix before `G` is available GiB, with unreadable/malformed reading 0 so a host profile's disk floor fails closed; `nproc` prints the integer core count, defaulting to 1).
- **Test:** `lung-check` (the Copilot credential suite, `impl/Lung/CopilotLoginCheck.lean`; the dispatcher's host suite, `impl/Lung/DispatchHostCheck.lean`, which builds no fixture for `df` but reads the real directory and requires a positive figure, and reads `df`'s grammar through `dfGb` on its header alone, a missing size suffix and a whole number).
- **Owner:** the host (coreutils); captain.
- **Plan:** replace. A file-metadata read is an `IO` primitive Lean already has (`System.FilePath.metadata`; `IO.setAccessRights` replaced the two `chmod` spawns), and free space is `statvfs` on the same path (an `@[extern]` of our own, or `System.FilePath.metadata`'s file system statistics where the toolchain offers them): spawning a process to read a number is deciding by parsing a tool's text. The dispatcher's host port removes `df` as a spawn when it is wired.
- **Covers:** `tool:stat` `tool:df` `tool:nproc`

### T14. git and gh (forge, worktrees, the ask ledger)
- **What:** `git` (status of a worktree for the finish gate, `fetch`, worktrees, branches) and `gh` (read a PR's state, the GitHub ask ledger, open and merge PRs) as run by `Interp` and the landing scripts (the chief's and the ledger's use of them was retired with them: decision 0049). Their output decides when work is done or landed.
- **Enters:** `impl/Lung/Interp.lean` (`git status --porcelain`), `impl/Lung/WorkMain.lean` (worktrees), `scripts/land-direct`, `scripts/task`.
- **Assumes:** docs/worktrees.md (worktree discipline) and docs/trust-boundary.md (T14: `git status --porcelain` empty iff clean, `git` plumbing and `gh --jq` typed JSON output).
- **Test:** `lung-check`, scripts/test_work.sh.
- **Owner:** upstream git and the GitHub CLI; captain.
- **Plan:** replace. A forge port in the spec with a conformance suite (the ledger already is one port); until then accept, because landing is gated by Tier 1 and by branch protection, not by a tool's text.
- **Covers:** `tool:git` `tool:gh`

### T15. doppler (secrets)
- **What:** the fleet's secret store; `doppler run -p fleet -c dev_work --` injects provider keys into the agent's environment.
- **Enters:** `scripts/task`, `scripts/validate`, `scripts/validate_repo` (never read by `impl/`).
- **Assumes:** docs/trust-boundary.md (credentials; the jail clears the environment, P2). Secrets never enter the repo (AGENTS.md).
- **Test:** scripts/test_work.sh exercises the `doppler run -p fleet -c dev_work --` launch seam with a pass-through `doppler` shim at the process boundary, and `impl/Lung/guest.py` (`--selftest`) checks the jail clears secrets from the environment (no live Doppler call in offline Tier 1).
- **Owner:** the fleet (secops); captain.
- **Plan:** accept, because it is the house secret store and the only one in use; the exposure is bounded by redaction (`Lung.Store` is the one door) and by the jail (T10).
- **Covers:** `tool:doppler`

### T16. Worktrunk (`wt`)
- **What:** the worktree manager every change goes through (`scripts/wt`, `scripts/land-direct`, the `pre-merge` hook that runs Tier 1).
- **Enters:** `scripts/wt`, `scripts/land-direct`, `scripts/githooks/pre-commit`, `Fleet.startLand` (`wt merge`).
- **Assumes:** docs/worktrees.md (rebase, Tier 1 as the pre-merge gate, merge, remove the worktree). Not installed by this repo (fleet-ops installs it).
- **Test:** scripts/test_task.sh and scripts/test_work.sh exercise the `lung.wt/<branch>` worktree layout and cleanup at the process boundary using `git worktree` (direct `wt` CLI invocations in `scripts/wt` are not exercised in offline Tier 1 since `scripts/land-direct` uses `git worktree` directly).
- **Owner:** upstream Worktrunk; fleet-ops installs it; captain.
- **Plan:** accept, because the landing step is `scripts/land-direct`, which fixes the order (protected set, Tier 1, merge) and fails closed; a bug in `wt` cannot land a change that Tier 1 refused.
- **Covers:** `tool:wt`

### T17. Gate and build utilities: `nm`, `jq`, `flock` (command), `timeout`
- **What:** binutils `nm` (the substrate symbol gate), `jq` (e2e and landing scripts), the `flock` command (the landing and chief-run mutexes) and coreutils `timeout`. A wrong answer from them can make a gate pass.
- **Enters:** `scripts/tier1.sh` (`nm`), `scripts/land-direct`, `scripts/chief-run`, `.land/tool/bin/run-tests-parallel` (`timeout`).
- **Assumes:** docs/trust-boundary.md (T17: `nm`, `jq`, `flock`, `timeout` contracts); the gates that use them have negative self-tests (the symbol gate rejects a denylist naming a symbol the objects really import), which keeps a broken `nm` from silently passing.
- **Test:** the symbol gate's own negative self-test in scripts/tier1.sh.
- **Owner:** the host; captain.
- **Plan:** accept, because they are the host's standard tools and every gate that uses them proves it can fail; any new one is a new key and needs its own entry.
- **Covers:** `tool:nm` `tool:jq` `tool:flock` `tool:timeout`

## The model providers and credentials

### T18. Model provider APIs and the code that reads their replies
- **What:** OpenRouter (`openrouter.ai`) and GitHub Copilot's API (`api.individual.githubcopilot.com`, `api.enterprise.githubcopilot.com`) are remote, untrusted and paid. The codec, the request builder, retry and the model route are handler code that reads the provider's replies (`Native` alone is the largest parser of untrusted data we have).
- **Enters:** `impl/Lung/Native.lean`, `impl/Lung/Llm.lean`, `impl/Lung/ModelCall.lean`, `impl/Lung/Models.lean`, `impl/Lung/Limits.lean` (window discovery, `GET /models`), `impl/Lung/Breaker.lean` and `impl/Lung/Judge.lean` (the decisions endpoint, `openrouter.ai/api/alpha/decisions`); hosts named in `impl/Lung/CoreMain.lean` and `impl/Lung/Copilot.lean`.
- **Assumes:** docs/limits.md (named limits; no invented `max_tokens`; the judge call's transport bound) and docs/trust-boundary.md (error classification: a misclassification changes retry-versus-stop, never safety). A provider's reply is never trusted for a decision outside the proved turn: a judge reply is read only by `LungSpec.JudgeWire.decode`, and one that does not decode is `failed` for every question (`LungSpec.JudgeRun.set_judgments_failed`).
- **Test:** `lung-check` (stream folding, classification, the codec), scripts/test_stream.sh, scripts/test_overflow.sh, scripts/test_models.sh, scripts/test_limits.sh, scripts/test_breaker.sh, scripts/test_judge.sh (a mock endpoint only; never a paid call).
- **Owner:** the providers; captain for the codec.
- **Plan:** replace. A total, proved reply parser over the closed alphabet (`Native` is not a round trip, it stays a handler until then) and the model call as a port with a conformance suite; the call breaker and the spend cap bound the damage meanwhile (docs/limits.md).
- **Covers:** `host:openrouter.ai` `host:api.individual.githubcopilot.com` `host:api.enterprise.githubcopilot.com` `module:Lung.Native` `module:Lung.Llm` `module:Lung.ModelCall` `module:Lung.Models` `module:Lung.Limits` `module:Lung.Breaker`

### T19. GitHub OAuth for Copilot (the one UNVERIFIED code in the closure)
- **What:** the token exchange and the device login, which need the live GitHub service: `Lung.CopilotNet` (the six UNVERIFIED definitions, 2,602 nodes) and `Lung.Copilot` (the credential file, mode check, request headers). A long-lived GitHub token lives at `~/.lung/oauth/`.
- **Enters:** `impl/Lung/CopilotNet.lean`, `impl/Lung/Copilot.lean`; hosts `github.com` and `api.github.com`.
- **Assumes:** docs/trust-boundary.md (Copilot credential: created empty and restricted before the secret is written, never printed). Whether GitHub's terms allow a non-editor client to present an editor's identity is the owner's decision (rung's O18).
- **Test:** `lung-check` (the credential suite, `impl/Lung/CopilotLoginCheck.lean`) for `Lung.Copilot`; **none** for `Lung.CopilotNet`: it cannot run offline.
- **Owner:** captain (the terms question); GitHub for the service.
- **Plan:** replace. Put the exchange behind a credentials port with a mock conformance suite so it becomes a tested handler, and replace the `date` and `stat` spawns (T13); drop it if OpenRouter is the only provider in use.
- **Covers:** `module:Lung.CopilotNet` `module:Lung.Copilot` `host:github.com` `host:api.github.com`

## Handler code (ours, outside the proofs, named and tested but **not verified**)

These three entries (T20-T22) are the largest unverified mass we execute. Each module is classed `handler` by the closure gate only because a conformance suite is recorded in
`scripts/closure-handlers.txt` and Tier 1 runs it; the gate does not check that the suite is good, and "handler" never means "verified". The plan for all three is the same:
move what *decides* into the specification with theorems over it (the journal codec and `LungSpec.Refusal` are the worked examples: handler mass fell, spec rose, with round-trip
theorems), leaving only I/O. Moving mass without a theorem is relabeling, not verification, and this gate does not credit it.

### T21. Interpreter, CLI and configuration glue
- **What:** `Lung.Interp` (performs `hostStep`'s actions), `Lung.CoreMain` (the CLI), `Lung.Roles` (profiles by `LUNG_ROLE`), `Lung.Env`, `Lung.Instructions` (AGENTS.md discovery), `Lung.Ports` (tool ports) and `Lung.Judge` (the judge call: the state file, the one HTTP request, the audit trail).
- **Enters:** `impl/Lung/Interp.lean`, `impl/Lung/CoreMain.lean`, `impl/Lung/Roles.lean`, `impl/Lung/Env.lean`, `impl/Lung/Instructions.lean`, `impl/Lung/Ports.lean`, `impl/Lung/Judge.lean`.
- **Assumes:** docs/decisions/0006-one-core.md (a role is a profile, data, never a code path; no new role-specific code in the driver) and docs/decisions/0008-goal-and-yardstick.md (the driver only performs I/O through ports).
- **Test:** scripts/test_core.sh, scripts/test_core_recover.sh, scripts/test_core_gate.sh, scripts/test_cli.sh, scripts/test_instructions.sh, scripts/test_judge.sh.
- **Owner:** captain; the lung caretaker.
- **Plan:** replace. Shrink the driver to I/O: command-line and environment parsing and profile selection become total spec functions; `Interp` keeps only the performing of acts, and `Judge` only moves the bytes of one call (`LungSpec.JudgeRun` reads the reply and builds the record).
- **Covers:** `module:Lung.Interp` `module:Lung.CoreMain` `module:Lung.Roles` `module:Lung.Env` `module:Lung.Instructions` `module:Lung.Ports` `module:Lung.Judge`

### T22. Persistence and intake handlers: journal, signature, inbox, store, instances, ledger, verifier
- **What:** `Lung.Jnl` (the journal as a port over the pinned library: the writer's lock, the key, the records' codec; the chained, signed, fenced journal), `Lung.Sign`, `Lung.Inbox` and `Lung.InboxPort`, `Lung.Store` (out-of-line content and the one redaction door), `Lung.Instances` (index, heartbeat) and `Lung.Verifier` (the finish gate's checks).
- **Enters:** `impl/Lung/Jnl.lean`, `impl/Lung/Sign.lean`, `impl/Lung/Inbox.lean`, `impl/Lung/InboxPort.lean`, `impl/Lung/Store.lean`, `impl/Lung/Instances.lean`, `impl/Lung/Verifier.lean`.
- **Assumes:** docs/trust-boundary.md (the journal file, the journal signature) and `spec/LungSpec/Persist.lean` (the journal as a port, replay, `recover_eq`) plus the codec round trips in `spec/LungSpec/Codec.lean`; these are the best-specified handlers (the policy is the machine's, the implementation is the port).
- **Test:** `lung-check` (journal, inbox, verifier, store and instances suites, each with broken backends that must be rejected), scripts/test_journal_sig.sh, scripts/test_heartbeat.sh.
- **Owner:** captain; the lung caretaker.
- **Plan:** verify. These are the ports with generic suites; the plan is theorems generic over every compliant implementation (decision 0007 section 11) and, for the file backends, the contracts of T01 and T12.
- **Covers:** `module:Lung.Jnl` `module:Lung.Sign` `module:Lung.Inbox` `module:Lung.InboxPort` `module:Lung.Store` `module:Lung.Instances` `module:Lung.Verifier`

## The platform that gates merges

## The measuring tool (never shipped)

### T24. The footprint probe's counting allocator (`scripts/fgate-shim.c`, `impl/Lung/Footprint.lean`)
- **What:** 57 lines of C23 that wrap Lean's allocator entry points (`--wrap` of `lean_alloc_small_object_core`, `mi_malloc`, `mi_free`) and count allocations and live bytes, plus three do-nothing externs the probe uses so the compiler cannot float or drop its measured work. It is linked into the `lung-footprint` executable and, by `scripts/fgate.sh`, into a scratch copy of `lung-agent` in a temp directory; no shipped binary contains it and `lung-agent` never reaches the probe module (the closure walk does not list it).
- **Enters:** `scripts/fgate-shim.c`; `@[extern]` in `impl/Lung/Footprint.lean` (`fp_stat`, `fp_touch`, `fp_zero`), which no module imports.
- **Assumes:** docs/trust-boundary.md (T24: `--wrap` counters on `lean_alloc_small_object_core`, `mi_malloc`, and `mi_free` are honest for wrapped entry points; allocations inside the runtime's own object file are absorbed by the baseline). A lying shim can only make a footprint number wrong, never the agent: it is a measurement, not a guard.
- **Test:** `scripts/fgate.sh --selftest` (the gate fails on a fatter machine, a raised budget, a low baseline; the measured numbers are exact on repeated runs).
- **Owner:** captain (the protected set lists the shim, the probe, the gate and both baselines).
- **Plan:** accept, because it is test-only and cannot change what the agent does; replacing the wrapped-allocator count with the runtime's own heap statistics would remove it.
- **Covers:** `extern:fp_stat` `extern:fp_touch` `extern:fp_zero`

## Pinned libraries (specified by their own proofs, counted by lung only on a hash match)

### T26. vbm-json: the verified JSON parser lung links as a pinned library (decision 0015)
- **What:** `vbm-json` (`lib/vbm-json/` in the family repository `witt3rd/vbm`), a Lean library (`LeanJson`, imports `Init` only) whose parser is proved sound and complete against the RFC 8259 grammar and equal to its reference (`parseFast_eq_parse`). lung's closure gate counts its executed mass as **specified** only while the library on disk is exactly the one `.land/pins.lock` names (the lake manifest's rev, the checkout's HEAD and the spec_hash of its spec files); any mismatch counts the same mass as UNVERIFIED glue and the ratchets fail.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (`require ... from "vendor/vbm-json"`), `vendor/vbm-json/` (a signed release vendored whole and checked by `land-pin verify`; nothing is fetched at build, no credential of any kind); the closure gate reads the verdict (`scripts/ClosureGate.lean`, `pinClass`).
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** the library's proofs, which are re-checked by `leanchecker --fresh` and nanoda in the library's own Tier 2 job and summarised by its obligation ledger and scorecard card (the card is issued on the scorecard host: lung does not rebuild `LeanJsonProofs`); the Lean compiler's C for it (T07) and the vendored copy of the signed release.
- **Test:** `land-pin verify`, first in `scripts/tier1.sh` (an edited, added or deleted file, an unlocked library or a second copy of one fails it); the closure gate's own self-tests (`pinClass`, `pinOleans`).
- **Owner:** captain (the lock is not a protected path: nothing needs approval to change it); upstream vbm-json is ours (`witt3rd/vbm`, `lib/vbm-json/`).
- **Plan:** verify. Add the library's proof modules to lung's Tier 2 (`leanchecker`, nanoda) so the recheck is lung's own rather than the library's; until then the pin is a trusted-by-hash claim and says so.
- **Covers:** `pin:vbm-json` `dep:vbm-json/include/vbm_json.h` `extern:s1_ld64` `extern:s1_st64`

### T31. vbm-llm: the wire contract of the LLM provider conventions, a pinned library (decision 0015, lane R3)
- **What:** `vbm-llm` (`lib/vbm-llm/` in the family repository `witt3rd/vbm`), a Lean library (`VbmLlm`, imports `Init` and the `vbm-json` pin only) that reads the provider's reply (`OpenAI.decode`), folds its stream (`OpenAI.foldEvents`), normalizes the usage report (`Usage.tokens`), classes the finish reason and the HTTP status of a failure, each with proofs in its own `VbmLlmProofs`. lung counts its executed mass as **specified** only while the library on disk is exactly the one `.land/pins.lock` names (the manifest's rev, the checkout's HEAD and the spec_hash of its spec files); a mismatch counts the same mass as UNVERIFIED glue and the ratchets fail.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (`require ... from "vendor/vbm-llm"`), `vendor/vbm-llm/` (a signed release vendored whole and checked by `land-pin verify`; nothing is fetched at build, no credential of any kind); the closure gate reads the verdict as for T26. Its own dependency is `vbm-json` at the release T26 vendors (one copy of each in the closure).
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** the library's proofs (`leanchecker --fresh` and nanoda in its own Tier 2, its obligation ledger and scorecard card; lung does not rebuild `VbmLlmProofs`), the Lean compiler's C for it (T07) and the vendored copy of the signed release. That the stream's events are split as the convention says is lung's own code (`LungSpec.WireReply.events`) until the library's event splitter (`vbm-sse`) is pinned.
- **Test:** `land-pin verify`, first in `scripts/tier1.sh` (an edited, added or deleted file, an unlocked library or a second copy of one fails it); the closure gate's own self-tests, and the model-call suites of lung (`Lung.WireReplyCheck`, the mock-model scripts).
- **Owner:** captain (the lock is not a protected path: nothing needs approval to change it); upstream vbm-llm is ours (`witt3rd/vbm`, `lib/vbm-llm/`).
- **Plan:** verify, as T26: add the library's proof modules to lung's Tier 2.
- **Covers:** `pin:vbm-llm`

### T33. vbm-journal: the verified journal (a model, a driver over six OS operations and SHA-256, proved equal step for step), a pinned library (decision 0015; journal migration, slice 3)
- **What:** `vbm-journal` (`lib/vbm-journal/` in the family repository `witt3rd/vbm`), a Lean library (`VbmJournal`, `Init` only) with its own trusted C shim table `native/vbm_journal.c` (write, fsync, fsyncDir, truncate, readFile, replace, sha256), and `VbmJournalProofs` (`impl_step_eq`, `impl_run_eq`: the driver over the shims' models is the slice-1 model: append-only, chain integrity, crash consistency, fencing, recovery, the signed head). Pinned at `059ce82` (slice 3 of the library: a flat-buffer reader, proved equal to the list reader, and the JSON-lines format lung writes, `Params.jsonl`, proved lawful); lung counts its executed Lean mass as **specified** only while the checkout is the one `.land/pins.lock` names. Imported by `Lung.JnlLib` only (the adapter over `driveSigned`/`readB`, unwired; `Lung.Jnl` is still the journal the agent runs): wiring it and the deletion of the old handler code are the following slices.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (`require ... from "vendor/vbm-journal"`), `vendor/vbm-journal/` (a signed release vendored whole and checked by `land-pin verify`; nothing is fetched at build, no credential of any kind). Its C is built by lake with the dependency and linked into the executables that import it; that C is the library's own ledger (`docs/trust-ledger.md` of vbm-journal, T1 to T11), tested there against the Lean models.
- **Assumes:** docs/decisions/0015-pinned-library.md; the library's own `docs/trust-ledger.md` (S1-S7, P1-P3). **Trusted, not re-proved here:** its proofs (its own Tier 1 and Lean kernel), its C shims, the Lean compiler's C for it (T07).
- **Test:** `land-pin verify`, first in `scripts/tier1.sh` (an edited, added or deleted file, an unlocked library or a second copy of one fails it); the library's own differential and crash tests (its Tier 1).
- **Owner:** captain; upstream vbm-journal is ours (`witt3rd/vbm`, `lib/vbm-journal/`).
- **Plan:** verify, as T26; replace T01's `substrate/journal.c` with this shim table.
- **Covers:** `pin:vbm-journal` `module:VbmJournal.Real` `module:VbmJournal.Sha256` `extern:vbm_write` `extern:vbm_fsync` `extern:vbm_fsync_dir` `extern:vbm_truncate` `extern:vbm_read_file` `extern:vbm_replace` `extern:vbm_sha256`

### T34. vbm-context: context reduction under fixed budgets (the pointer excerpt, old-block elision, the primary prompt, the typed state, the tail), a pinned library (decision 0015; the context lane)
- **What:** `vbm-context` (`lib/vbm-context/` in the family repository `witt3rd/vbm`), a Lean library (`VbmContext`, `Init` only, no dependency) with `VbmContextProofs`: the excerpt is a pure view of a text over a fixed byte budget (head, note, tail; the whole is the caller's to keep), elision replaces old bulky blocks by one-line placeholders naming a store handle in one counted batch and never touches the first block or the latest turns, and none of it reads a model's context window. Pinned at `47aa8f4`; lung counts its executed Lean mass as **specified** only while the checkout is the one `.land/pins.lock` names. Imported by `Lung.Store` (`VbmContext.fits`, `excerpt`: the pointer excerpt of a tool output, whole text stored first) and `LungSpec.Context` (`VbmContext.elideOld`, through the adapter `Block.view` / `applyMarks`: old-block elision); lung's own `LungSpec.Excerpt`, `elideUntil`/`elideMid`/`elideFirst` and their proofs are deleted. Not imported: the primary prompt, the typed state, the tail, the request (lung's own preamble, handoff note and edit notice stay).
- **Enters:** `.land/pins.lock`, `lakefile.lean` (`require ... from "vendor/vbm-context"`), `vendor/vbm-context/` (a signed release vendored whole and checked by `land-pin verify`; nothing is fetched at build, no credential of any kind). No C.
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** its proofs (its own Tier 1 and Lean kernel), the Lean compiler's C for it (T07).
- **Test:** `land-pin verify`, first in `scripts/tier1.sh` (an edited, added or deleted file, an unlocked library or a second copy of one fails it).
- **Owner:** captain; upstream vbm-context is ours (`witt3rd/vbm`, `lib/vbm-context/`).
- **Plan:** verify, as T26. The wired parts carry no proof of their own in lung: the excerpt's bound (`excerpt_len_le`) and head-and-tail theorems, the elision's idempotence, epoch and protected-block theorems are the library's (`VbmContextProofs`, not imported); lung proves the adapter's facts (`fit_keep`, `fit_noop`, `fit_unchanged_or_break`, `fit_admitted`) and the window-independence of the derived numbers (`ctxLimitOf_window_free`, `admit_window_free`).
- **Covers:** `pin:vbm-context`

### T35. vbm-simd: the bit-parallel kernels `vbm-json` is built on, a pinned library and one trusted C header (decision 0015)
- **What:** `vbm-simd` (`lib/vbm-simd/` in the family repository `witt3rd/vbm`), (`VbmSimd`, `Init` only), a dependency of `vbm-json` (from c0d7830) that lake pulls into lung's manifest as an inherited package at the rev `vbm-json` names. The parser and the printer of `vbm-json` run its compiled modules, and the generated C of `LeanJsonSimd` is compiled with its one trusted header `include/vbm_simd.h` (`-include`): about 100 lines of `static inline` C, the bodies of the `@[extern]` primitives whose Lean bodies are their specification (8-byte load, 4 and 8-byte stores, trailing-zero count, the CPU test, the AVX2 class masks, the short append). A wrong C body is a bug no Lean proof sees; the library's own ledger (T11, T12, T14 of vbm-json) carries the argument and its tests.
- **Enters:** `.land/pins.lock`, `vendor/vbm-simd/include/vbm_simd.h` (the trusted shim header, vendored beside `vbm-json` which builds on it: one copy in the closure), `vendor/vbm-simd/`.
- **Assumes:** docs/decisions/0015-pinned-library.md. **Trusted, not re-proved here:** the library's proofs and the header, the Lean compiler's C for it (T07) and the vendored copy of the signed release.
- **Test:** `land-pin verify`, first in `scripts/tier1.sh` (an edited, added or deleted file, an unlocked library or a second copy of one fails it); the model-call suites of lung and `Lung.WireReplyCheck` run the parser on every recorded reply.
- **Owner:** captain; upstream vbm-simd is ours (`witt3rd/vbm`, `lib/vbm-simd/`).
- **Plan:** verify, as T26.
- **Covers:** `module:VbmSimd.Find` `module:VbmSimd.Shims` `pin:vbm-simd` `dep:vbm-simd/include/vbm_simd.h` `extern:vbm_simd_append` `extern:vbm_simd_classify64` `extern:vbm_simd_ctz` `extern:vbm_simd_find_avx2` `extern:vbm_simd_find_neon` `extern:vbm_simd_has_avx2` `extern:vbm_simd_has_neon` `extern:vbm_simd_inset64` `extern:vbm_simd_ld64` `extern:vbm_simd_st32` `extern:vbm_simd_st64`

## The wake path today (what starts an agent, outside the proofs; decision 0016 replaces it slice by slice)

Four things decide when the chief runs and none is in the closure: a bash script with embedded Python, a systemd unit that fires it, a second host that watches it, and a directory the
principal writes to. Each is named here so the gate knows the wake path (0016 section 12). Their keys are derived from the tree (``land-lean trust` (`scripts/trust-keys-lung.sh` for the lung-specific keys)): the script is a file,
the unit and the dead-man are derived from the script's own words (it says it is run from a timer and read by a dead-man), the resolutions directory from the driver's source. A key
vanishes only if that text is deleted, and then its entry covers nothing and fails: removing either is a protected edit.

### T37. Lung.Spend: the run's money, enforced (decision 0032, part 3)
- **What:** the handler of the money step (`impl/Lung/Spend.lean`): it reads the world (the reported cost of a reply, the clock, the spend journal) and performs what the spec says. Every decision (the account, the allowance, the fuse, the stop) is a function of `LungSpec.Spend`, `LungSpec.Money` and `LungSpec.SpendRun`.
- **Enters:** `impl/Lung/Spend.lean`, called after each model reply and at each checkpoint.
- **Assumes:** spec/LungSpec/Spend.lean (the contract) and docs/decisions/0032-money.md. Not proved: that the reads are what the provider reported and what is on disk.
- **Test:** scripts/test_spend.sh.
- **Owner:** the owner.
- **Plan:** accept because every decision is a specified function and this module only reads and performs; the handler mass is measured and printed on every Tier 1 run (docs/verified-map.md).
- **Covers:** `module:Lung.Spend`

### T38. Lung.Vars: the run's knobs, read once, first
- **What:** the reader of a run's settings (`impl/Lung/Vars.lean`): the environment first (an explicit override), then the deployment's mesh (`LUNG_MESH`, else `mesh.json` in lung's home), by `LungSpec.Mesh.pick`.
- **Enters:** `impl/Lung/Vars.lean`, read at the start of every run.
- **Assumes:** spec/LungSpec/MeshPlan.lean (the contract: boot, pick). Not proved: that the environment and the file are what the operator wrote.
- **Test:** scripts/test_mesh_boot.sh.
- **Owner:** the owner.
- **Plan:** accept because the choice of a knob is a specified function (`LungSpec.Mesh.pick`) and this module only reads the environment and the file.
- **Covers:** `module:Lung.Vars`

### T39. Lung.Route: the router at claim time (decisions 0030 section 4 and 0034)
- **What:** `lung-agent route ITEM-JSON-FILE` (`impl/Lung/Route.lean`): reads the item and the host profile, sends the two routing questions to the judge through the one HTTP path, and prints the one line. Every decision is the spec's: the state of the item, its explicit fields, the questions on the wire, the reading of the reply, the host's registry, the decision and the route (`LungSpec.RouteRun`, `LungSpec.RouteQuestions`, through `Route.decide` and `Route.plan`).
- **Enters:** `impl/Lung/Route.lean`, run by the pool's claim step before an item is given to an instance.
- **Assumes:** spec/LungSpec/RouteRun.lean (the contract) and docs/decisions/0034-orientation.md. Not proved: that the reads are what is on disk and that the judge's reply is what the provider sent.
- **Test:** scripts/test_route.sh.
- **Owner:** the owner.
- **Plan:** accept because every decision is a specified function and this module only moves bytes; the handler mass is measured and printed on every Tier 1 run (docs/verified-map.md).
- **Covers:** `module:Lung.Route`

### T40. vbm-work: the vocabulary of work, a pinned library (decision 0037)
- **What:** the library `vbm-work` (`lib/vbm-work/` in https://github.com/witt3rd/vbm, tag `vbm-work/vX.Y.Z`), vendored at a signed release (`vendor/vbm-work/`, locked in `.land/pins.lock`). `LungSpec.Outcome` takes its `Tag` and `Kind` from it: the alphabet of the typed outcome (four tags, eighteen kinds of block, their journal words), with the library's own proofs that the alphabets are closed and the words one to one. Its code runs in every decode that names a tag or a kind.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (the `require`), `vendor/vbm-work/`; `spec/LungSpec/Outcome.lean` (`open VbmWork (Tag Kind)`) and the modules that open it. No C.
- **Assumes:** docs/decisions/0037-vbm-work.md. **Trusted, not re-proved here:** the library's proofs (its own Tier 1, proof replay and Lean kernel), the Lean compiler's C for it (T07) and the vendored copy of the signed release. The words are the journal's, unchanged: the outcome codec's own tests read records that carry them.
- **Test:** `land-pin verify`, first in `scripts/tier1.sh` (an edited, added or deleted file, an unlocked library or a second copy of one fails it); scripts/test_outcome.sh.
- **Owner:** the owner (the lock is `.land/pins.lock`); upstream vbm-work is the same owner's.
- **Plan:** verify. As T26.
- **Covers:** `pin:vbm-work`

### T41. vbm-orchestrator: the task cycle as a pure state machine, a pinned library (decisions 0039, 0040)
- **What:** the library `vbm-orchestrator` (`lib/vbm-orchestrator/` in https://github.com/witt3rd/vbm, tag `vbm-orchestrator/vX.Y.Z`), vendored at a signed release (`vendor/vbm-orchestrator/`, locked in `.land/pins.lock`): the machine (`step`), its data, its wire (JSON both ways) and its conformance vectors. The interpreter `Lung.Orchestrate` drives it. No C.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (the `require`), `vendor/vbm-orchestrator/`; `impl/Lung/Orchestrate.lean`, `impl/Lung/OrchestrateLander.lean` and their checks import it (not wired into `lung-agent` yet).
- **Assumes:** the library's own proofs (a task reports at most once, cleans up exactly once, lands only a done-type outcome after validation, the worker runs at most `fuse` times, control never depends on prose) and its independent re-check; this repository does **not** re-prove them: the gate checks that the bytes are the bytes of the signed release (`land-pin verify`), never that they were proved. The contract the interpreter relies on is vendor/vbm-orchestrator/docs/vectors.md. What it relies on, outside the proofs: the wire decodes what the vectors say (the library's `--roundtrip` test), and the interpreter meets the vectors (`Lung.OrchestrateCheck`).
- **Test:** `land-pin verify`, first in `scripts/tier1.sh`; `lung-check` (the suite `Lung.OrchestrateCheck`: the real loop over all 30 scenarios, and three mutants that must fail; `Lung.OrchestrateLanderCheck`: the lander port against the lander's real summaries).
- **Owner:** the owner (the lock is `.land/pins.lock`); upstream vbm-orchestrator is the same owner's.
- **Plan:** verify, as T26.
- **Covers:** `pin:vbm-orchestrator`

### T42. sh (the POSIX shell that starts the orchestrator's agent)
- **What:** the host's `sh`. `Lung.OrchestrateAgent.runProcess` starts the agent as `sh -c 'exec "$@" 2>&1' sh LAUNCHER BIN ARGS...`, so the agent's stderr arrives merged into its stdout in the order it wrote and one reader keeps it in `agent.out`. The shell `exec`s the agent (it is not its parent, so the exit code is the agent's) and interprets nothing else: every argument reaches the agent as one word.
- **Enters:** `impl/Lung/OrchestrateAgent.lean` (the runtime port); `impl/Lung/OrchestrateWorkspaceCheck.lean` and `impl/Lung/OrchestrateAgentCheck.lean` (test fixtures only). Not wired into `lung-agent`.
- **Assumes:** docs/trust-boundary.md (T42: POSIX.1 `sh`, `exec`, and `"$@"` in `sh -c 'exec "$@" 2>&1' sh ...` run arguments verbatim without word splitting, merge stderr into stdout, and exit with the child's code).
- **Test:** `impl/Lung/OrchestrateAgentCheck.lean` runs the port through it: the agent's arguments arrive one per word (a prompt with spaces and a newline-bearing feedback path), both streams reach `agent.out`, and the agent's exit code is the port's.
- **Owner:** the host's operating system (Arch: dash or bash as `/bin/sh`); captain.
- **Plan:** accept, because it is POSIX and on every host; the exposure is the one line above, and a spawn that merges the streams without a shell would remove it (the toolchain's `IO.Process` cannot redirect stderr into stdout).
- **Covers:** `tool:sh`

### T43. The loopback mock decision server (a test fixture)
- **What:** `scripts/mock-decisions.py` on `127.0.0.1`, a port of its own, started by `impl/Lung/OrchestrateJudgeCheck.lean` to play a scripted decision model: a confident answer, an answer in the band between, an HTTP 500, a body that is not JSON. It is a mock of a PROVIDER; it decides nothing, and the port's reading of its reply is the spec's.
- **Enters:** `impl/Lung/OrchestrateJudgeCheck.lean` only (test code; `lung-agent` and `lung-orchestrate` never start it, and nothing reaches 127.0.0.1 in production: the judge's URL is the provider's).
- **Assumes:** scripts/mock-decisions.py (its own header is the written contract: `PORT 0` binds a free port and prints `PORT <n>` once listening; the script is a list of replies served in order; `answers` build the reply for exactly the questions asked).
- **Test:** `impl/Lung/OrchestrateJudgeCheck.lean` is the test; scripts/test_judge.sh and scripts/test_spend.sh use the same server at the process boundary.
- **Owner:** this repository; captain.
- **Plan:** accept, because it is a loopback fixture for tests and no product code depends on it.
- **Covers:** `host:127.0.0.1`

### T44. vbm-dispatcher: the work dispatcher as a pinned library (decision 0042)
- **What:** the library `vbm-dispatcher` (`lib/vbm-dispatcher/` in https://github.com/witt3rd/vbm, tag `vbm-dispatcher/vX.Y.Z`), vendored at a signed release (`vendor/vbm-dispatcher/`, locked in `.land/pins.lock`): the pool's guard and chooser with the store's port laws (`VbmDispatcher.Pool`, moved here from `LungSpec.Pool`, which is deleted) and the host's two machines, a tick and a claimed item's run, with their proofs, reference models and conformance vectors.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (the `require`), `vendor/vbm-dispatcher/`. The machines are not wired yet: the interpreter is the next slice.
- **Assumes:** vendor/vbm-dispatcher/docs/proof-ledger.md and vendor/vbm-dispatcher/docs/decisions/0001-vbm-dispatcher.md: the library's own proofs and independent re-check; lung does **not** re-prove them: the gate checks that the bytes are the bytes of the signed release (`land-pin verify`).
- **Test:** `land-pin verify`, first in `scripts/tier1.sh`.
- **Owner:** the owner (the lock is `.land/pins.lock`); upstream vbm-dispatcher is the same owner's.
- **Plan:** verify, as T26.
- **Covers:** `pin:vbm-dispatcher`

### T45. setsid, kill and systemd-run (the dispatcher's worker supervision)
- **What:** `setsid` starts the claimed item's worker in a session of its own, and `kill` signals that whole session (`kill -TERM -- -PID`, then `-KILL` after the host's grace). `Lung.DispatchRun` starts the worker as `setsid sh -c 'echo $$ > PIDFILE; exec "$@"' sh PIDFILE COMMAND...`, so the session leader writes its pid and then becomes the worker. 2026-11-17: `systemd-run --user --scope --slice=S` puts each worker in its own scope under the pool's slice when the host profile names `scope_slice`, so that systemd-oomd kills the offending worker and not every worker of the host; LungSpec.ServePlan composes it, the supervisor runs it, and the serve test pins it with a fake. It replaces itself with the command: the pid and the process group are the worker's. Assumed: the user manager's bus is reachable from the pool service, which is why it is opt-in by host data.
- **Enters:** `impl/Lung/DispatchRun.lean` (the runtime port); `impl/Lung/DispatchRunCheck.lean` (the suite). Not wired into `lung-agent`.
- **Assumes:** docs/trust-boundary.md (T45: `setsid` starts the worker in a new session/process group, `kill -TERM/-KILL -- -PID` signals the whole group, and `systemd-run --user --scope --slice=S` places it in its own scope and `exec`s it directly).
- **Test:** impl/Lung/DispatchRunCheck.lean starts a worker that would run for a minute and requires that a refused renewal and the deadline each end it within seconds, with no finish made and one cleanup.
- **Owner:** the host's operating system (util-linux, coreutils or procps); captain.
- **Plan:** accept, because both are standard on every host and the exposure is the one line above; a spawn that could signal a process group directly would remove the pid file (the toolchain's `IO.Process.Child` offers no pid and only SIGKILL).
- **Covers:** `tool:setsid` `tool:kill` `tool:systemd-run`

### T46. The kernel's pressure files (the dispatcher's guard)
- **What:** `Lung.DispatchHost.readLocal` reads `/proc/pressure/cpu` (the `some` line) and `/proc/pressure/memory` (the `full` line): how much of the last 10 seconds some task of the WHOLE machine waited for a CPU, and every task was stalled on memory, as an integer permille (`avg10` times ten, truncated). Those two numbers are inputs of `VbmDispatcher.Pool.ready`, which decides whether this host may claim work, so a wrong reading lets a host claim onto a machine that someone else is drowning (a fleet host at load 304 that then ran out of memory) or keeps a healthy host idle.
- **Enters:** `impl/Lung/DispatchHost.lean` (`pressureLine`, `readLocal`); `impl/Lung/DispatchHostCheck.lean` (the suite). Not wired into `lung-agent`.
- **Assumes:** docs/trust-boundary.md (T46: Linux kernel PSI format `some avg10=X ...` / `full avg10=X ...` from `Documentation/accounting/psi.rst`; a missing or unreadable file reads as 0 by the module's rule).
- **Test:** impl/Lung/DispatchHostCheck.lean reads fixture files in the kernel's format (a drowning box: 45.18% CPU, 10.52% memory `full` beside a 14.44% `some`), requires the CPU figure from the `some` line and the memory figure from the `full` line (not the line beside it), truncation like the shell's, a missing line, a malformed figure and a kernel with no pressure files; the guard's ceilings are proved in vbm-dispatcher (`ready_machine_cpu_busy`, `ready_machine_memory_stalled`).
- **Owner:** the host's kernel; captain.
- **Plan:** accept, because the interface is the kernel's own and is what the pool's slice limits already use. Measured against load average on the fleet: a host at load 27 had no CPU pressure at all, so load average (which this deliberately does not read) would have refused it; a host at load 304 had 45% and 10%. If a host ran a kernel without PSI the guard would have no machine signal, which the per-host profile ceilings (`sysCpuCeil`, `sysMemCeil`, no defaults) cannot detect; a kernel without it is a defect to fix, not to tolerate.
- **Covers:** `os:psi`

### T47. File and process utilities run by the pool's interpreters: `rm`, `cp`, `rmdir`, `mktemp`, `test`, `env` and `date`
- **What:** (2026-11-17) the plain coreutils `lung-work` and `lung-dispatch serve` run as processes, each by its exit code: `rm -rf` and `rmdir` destroy what a run made (scratch, run record, a pruned evidence directory), `cp -a` keeps the evidence, `mktemp -d` makes the run's scratch, `test -x` asks whether a file is executable, `env -0` lists the worker's own variable names (to strip the agent's), `date -u` stamps a log line. They were already run by the shell `pool/claim`; they are named here because the Lean programs that replace it spell them through a helper (`sh "rm"`), which the gate's derivation now reads (`scripts/trust-keys-lung.sh`).
- **Enters:** `impl/Lung/WorkMain.lean` (`finish`, `keepEvidence`, `pruneKept`, `run`, `executable?`); `impl/Lung/ServeMain.lean` (`say`).
- **Assumes:** docs/trust-boundary.md (T47: coreutils contracts for `rm`, `cp`, `rmdir`, `mktemp`, `test`, `env`, `date`, and `hostname`). A failed removal is tolerated (each step is tried on its own, and the next tick's re-attach reaps what is left); a failed `mktemp` leaves an empty scratch path, which the run then refuses at its first write.
- **Test:** `scripts/test_work.sh` (a landed run leaves no worktree, scratch or run record; `reap` keeps and destroys a killed worker's leavings) and `scripts/test_serve.sh` (a dead worker's record is reaped).
- **Owner:** the host (coreutils); captain.
- **Plan:** replace. Lean's own file primitives do each of these without a process (`IO.FS.removeDirAll`, `IO.FS.createTempDir`, `System.FilePath.metadata`, a copy by read and write): spawning a process to move a file is a boundary we do not need. Until then the interpreters hold no decision about them.
- **Covers:** `tool:rm` `tool:cp` `tool:rmdir` `tool:mktemp` `tool:test` `tool:env` `tool:date` `tool:hostname`

### T48. lung-work, our own binary, run by `lung-serve`
- **What:** (2026-11-17) `lung-serve` runs `lung-work reap ID` as a process (with `LUNG_HOST_PROFILE` set to the profile it holds) for each run record whose worker is dead, and the supervised run's worker command is `lung-work run` (composed by `LungSpec.ServePlan`, started by the supervisor). The binary is built from this tree and installed in `~/.lung/pool/bin/` on each host.
- **Enters:** `impl/Lung/ServeMain.lean` (`reattach`); `spec/LungSpec/ServePlan.lean` (`runSpec`: the worker command); `~/.lung/pool/bin/lung-work` (the installed copy).
- **Assumes:** the installed `lung-work` is the one this tree built (the roll of a host is `scripts/build-all.sh` and a copy: nothing checks it at run time), and `reap` is idempotent and safe on a record whose worker is alive (its supervisor decides that first: `LungSpec.Reattach`).
- **Test:** `scripts/test_serve.sh` (a dead worker's record is handed to `reap` with the host profile; a live one is not) and `scripts/test_work.sh` (`reap` keeps and destroys a killed worker's leavings).
- **Owner:** this repository; captain.
- **Plan:** accept, because it is our own binary built from the same tree under the same gates, and the alternative (linking the worker into the dispatcher) put the interpreter's decisions into a second binary's closure (measured: lung-dispatch 2,521 to 8,398 deciding nodes, which is also why `serve` is its own binary). The installed copy's agreement with the tree is the roll's job; a marker string check per host is how it is verified today.
- **Covers:** `tool:lung-work`

### T52. lung-steward, our own binary, run by `lung-serve`
- **What:** `lung-serve` claims steward wake items (`kind` in `outcome_wake`, `timer_wake`, `ask_answered`, `wake_hint`) alongside regular work items and runs `lung-steward --wake-file <path>`, then finishes the wake item in `lung.finish`.
- **Enters:** `impl/Lung/ServeMain.lean` (`serve`); `spec/LungSpec/ServeRead.lean` (`isStewardWakeBody`); `~/.lung/pool/bin/lung-steward`.
- **Assumes:** docs/trust-boundary.md (T52) and `spec/LungSpec/StewardRun.lean`: the installed `lung-steward` is built from this tree under the same gates and writes its proposals and reports to Postgres.
- **Test:** `scripts/test_serve.sh` (a steward wake item is claimed, handed to `lung-steward --wake-file`, and finished).
- **Owner:** this repository; captain.
- **Plan:** accept, because it is our own binary built from the same tree under the same gates.
- **Covers:** `tool:lung-steward`

### T49. systemctl, run by `lung-serve` to stop a worker's scope and sweep the pool slice
- **What:** (2026-11-19) `lung-serve` runs `systemctl --user stop UNIT` for the scope of an orphan or dead worker (the unit named by the starter and recorded in the run directory's `scope` file) and, when the host profile names `orphan_scope_grace_s`, `systemctl --user show '*.scope' --timestamp=unix -p Id -p Slice -p ActiveState -p ActiveEnterTimestamp` to find the scopes of the pool slice that no run record claims. Stopping the scope kills every process in it, including the `lean` processes `lake` started in sessions of their own, which the process-group stop never reached.
- **Enters:** `impl/Lung/ServeMain.lean` (`systemctl`, `stopScope`, `sweep`); the decisions are `spec/LungSpec/ScopeSweep.lean` and `spec/LungSpec/ServeReattach.lean`.
- **Assumes:** docs/trust-boundary.md (T49: `systemctl --user stop` exits 0 or 5 when not loaded; `systemctl --user show` prints `Key=value` stanzas with `@SECONDS` timestamps for `LungSpec.ScopeSweep.parseShow`, failing closed on error).
- **Test:** `scripts/test_serve.sh` runs the binary against a fake `systemctl` that records its arguments (an orphan's scope is stopped after the group, a held worker's is not, a record with no scope behaves as before, exit 5 is success, a sweep stops only the old unclaimed scope of the slice and is off without the key); `LungSpec.ScopeSweep.parseShow_witness` pins the format.
- **Owner:** the host's systemd; captain.
- **Plan:** accept, because the user manager is already the owner of the scopes (decision 0051) and no other call stops every process of a unit.
- **Covers:** `tool:systemctl`

### T50. vbm-memory: verified agent memory as a pinned library (decision 0028)
- **What:** the library `vbm-memory` (`lib/vbm-memory/` in https://github.com/witt3rd/vbm, tag `vbm-memory/vX.Y.Z`), vendored at a signed release (`vendor/vbm-memory/`, locked in `.land/pins.lock`): the scopes of memory, the note, the append-only bank with recall's eligibility and derived notes, and an instance's attachment, with their proofs.
- **Enters:** `.land/pins.lock`, `lakefile.lean` (the `require`), `vendor/vbm-memory/`; `spec/LungSpec/MemoryPort.lean` and `spec/LungSpec/Identity.lean` import `VbmMemory` (the duplicate scope, note and store definitions are deleted). Not wired: no `impl/` module imports it.
- **Assumes:** vendor/vbm-memory/docs/decisions/0001-vbm-memory.md: the library's own proofs; lung does **not** re-prove them: the gate checks that the bytes are the bytes of the signed release (`land-pin verify`).
- **Test:** `land-pin verify`, first in `scripts/tier1.sh`.
- **Owner:** the owner (the lock is `.land/pins.lock`); upstream vbm-memory is the same owner's.
- **Plan:** verify, as T26.
- **Covers:** `pin:vbm-memory`

### T51. The memory provider (`lung-memory/1`) and `Lung.Memory`, the handler that posts to it (Prospecta-as-lung-memory, slices 6, 7, 8, 9, and Zero-Disk Docs I-23)
- **What:** (2026-11-21) a remote, untrusted service that holds notes and versioned documents in banks and answers a recall for a task. The run asks it ONCE per commission or session round, when `LUNG_MEMORY=1` and a bank is attached (`LungSpec.MemoryWiring.due`; off by default), over the one HTTP request lung has (`Lung.httpPost`: T02, no new C, no new extern). The provider's address is DATA, the host profile's `memory_url` (read from `LUNG_MEMORY_PROFILE`), so no `host:` key can name it, and the bearer is read from the environment variable the profile NAMES (never printed, never in a body or a journal). Its reply is read only by the spec's decoder (`LungSpec.MemoryWire.decode`): garbage, a bad record, a failed call, a silence deadline and a bank that is not attached are each `unavailable` with a typed reason, one fixed line in the context, never a refusal of the turn; a found block enters the context once, as a fenced quotation of data (`MemoryWire.fence_unforgeable`) that cannot prompt (`memory_cannot_prompt`), is journaled before the first model call and is never asked again by a replay or `--recover` (`MemoryPlan.replay_never_calls`). **Slice 8 adds the retain**: after the run's one typed outcome, and only when the profile names a `memory_write_bank` (one of the attached banks), the brief, the outcome (tag and kind) and the report are posted as three notes under `lung:<run id>:<brief|outcome|report>` (`LungSpec.MemoryRetain`); each intent is journaled before the first post (`memory.retain`), each result after it (`memory.retained` or `memory.unretained` with a typed reason), `--recover` resends only a key with no terminal record, and a failure (a provider that is down, a deployment that requires zero data retention and a provider that does not attest it, an unknown bank) is loud and never blocks or fails the run. What leaves the machine is the brief and the report, to the provider. **Slice 9 adds the two tools** (`LungSpec.MemoryTools`; `LUNG_MEMORY=1`, and `memory_retain` only with a write bank): `memory_search` asks the attached banks through the same requests, scope and ZDR check and fence as the recall (a record of an unattached bank makes the whole call `unavailable scope`; the result is the fenced block, or one fixed typed line), and `memory_retain(text)` keeps a note in the write bank only, under `lung:<run id>:note:<n>`, its text naming the run and the note (redacted as every stored text is), the text stored and `memory.note` journaled before the post, one terminal record after, and `--recover` resending an intent with no terminal record (the run's own retain and a tool's note do not hide each other: `MemoryRetain.planOf`). Both are ordinary tool ports: the doom-loop guard and the call breaker apply; with the switch off neither exists and the request bytes and the journal are today's. **Zero-Disk Docs (I-23) adds `doc_*` wire ops, `static_docs`/`dynamic_docs` profile hydration, and `doc_read`/`doc_write`/`doc_list` tools**: `doc_get`, `doc_put`, `doc_list`, and `doc_history` (`MemoryWire.DocRequest`, `settleDocGet`/`Put`/`List`/`History`) enforce attached-bank scope (`DocRequest.permitted` and returned `DocRecord`/`DocMeta` bank check), ZDR attestation, and optimistic-concurrency `conflict` replies on `doc_put`. When `static_docs` or `dynamic_docs` is configured in `LUNG_MEMORY_PROFILE` (`MemoryBanks.Rule`, `MemoryWiring.docHydrationOf`), `static_docs` hydrates once at `.commission` into the KV prefix-cached head before recall and brief (`hydrateStartQueue`), and `dynamic_docs` hydrates at `.commission` and `.round` (never `.call`) into the tail (`hydrateStartQueue`/`hydrateContQueue`), quotation-fenced (`renderDocs`) and fail-open (`not_found` skipped; failures logged and journaled as `memory.doc_unavailable`); when both are absent/`null`/empty, queues are byte-for-byte unchanged (`hydrateStartQueue_none`, `hydrateContQueue_none`). With `LUNG_MEMORY=1`, attached banks, and `static_docs` or `dynamic_docs` configured, `docPortsFor` exposes `doc_read`, `doc_write`, and `doc_list` (`MemoryTools.docReadPortM`, `docWritePortM`, `docListPortM`): `doc_read`/`doc_list` return quotation-fenced data or typed lines, and `doc_write` redacts content (`Policy.redactText`), stores the body and appends a `doc.write` intent (`doc:<runId>:<n>`) before posting `doc_put`, appends `doc.written` or `doc.unwritten` (including `conflict`), and `--recover` replays unsettled `doc.write` intents via `pendingDocWrites`/`resendDocWrites`.
- **Enters:** `impl/Lung/Memory.lean` (the post, the bearer's read, `docGet`/`docPut`/`docList`/`docHistory`, `docHydrationOfEnv`/`hydrateStaticDocs`/`hydrateDynamicDocs`/`hydrateStartQueue`/`hydrateContQueue`, `docPortsOf`/`docPortsFor`/`allPortsOf`, `docResendOwed`/`resendDocWrites`); `impl/Lung/CoreMain.lean` (`recallFront`: the one call, the store of the block, the event put first; `retainFront`, `resendEnded`: the journal read, the stores and records, the posts); `impl/Lung/Roles.lean` (`buildEnv`: reads `docHydrationOfEnv` and wires `allPortsOf`, appended after `python` and `recall` and counted by `ReviewTool.toolCountFor`/`endSlot`); the decisions are the spec's: `spec/LungSpec/MemoryRun.lean`, `MemoryWire.lean`, `MemoryPlan.lean`, `MemoryWiring.lean`, `MemoryBanks.lean`, `MemoryRetain.lean`, `MemoryBlock.lean`, `MemoryTools.lean`, `CoreMainRead.lean`.
- **Assumes:** H1-H5 of the C client (docs/trust-boundary.md: one response, bounded, TLS verified, a silence deadline, classified errors, CR/LF refused), and two claims of the PROVIDER that lung cannot check: that it **reports a record's bank truthfully** (the scope check compares the bank the provider SAYS: a provider that mislabels a record leaks another scope's text into this run's context) and that it **tells the truth about retention** (the zero-data-retention attestation is its claim, required only where the profile says `memory_zdr: true`). Not assumed for safety: that it ranks well, that its records are true, that it answers at all, that its text is harmless (a model can be persuaded by quoted text; the jail, the verifier, the lander and Tier 1 still judge every change). Egress of briefs, search queries, and—when Zero-Disk Docs is active—doc paths/prefixes and redacted `doc_write` contents to the provider is an operator decision (what leaves the machine: to the provider and onward to its own model providers).
- **Test:** `Lung.MemoryCheck` in `lung-check` (an in-process fake provider and five mutants, each of which must fail its clause: another scope's record, a retried key written twice, garbage, a hang, unredacted text; the handler's clauses: no bearer sends nothing, the bearer is never in a body, an unattached bank is not sent, the profile's deadline is the transport's, ZDR, typed failures, the real transport to a closed port; and Zero-Disk Docs `docOpClauses`, `docHydrationClauses`, `docToolClauses` covering `doc_*` HTTP ops, `static_docs` head / `dynamic_docs` tail ordering, `memory.doc_unavailable`, `doc_read`/`doc_write`/`doc_list` tools, `conflict` reply, `--recover` replay, gating, ZDR refusal, and foreign-scope mutant refusal) and `scripts/test_core_recover.sh` cases E-I against the mock provider of `scripts/mock_llm.py` (the block is journaled before the call; recovery never asks the provider; a provider that is down is one fixed line and the turn goes on; the switch off is today's request bytes and journal records; a switch that cannot be run is refused before any effect), cases J-P (the retain: three notes with the keys, the intents before the first post, a crash between the intents and the post resent once by `--recover`, a duplicate replay held once by the provider, a provider that is down or refuses is `unretained` and the run ends as it would have, zero data retention with an unattested provider, off is today's journal and request bytes, an unknown bank is loud), and cases Z-Z4 (Zero-Disk Docs: tool gating, `doc_write` -> `doc_read` -> `doc_list` round-trip, intent-before-post `doc.write` -> `doc.written`, `expected_version` conflict, `--recover` with unsettled `doc.write` intent, ZDR unattested refusal, and foreign-scope mutant refusal).
- **Owner:** the provider's operator (Prospecta's service); the captain for the decisions to send briefs to it (ZDR eligibility, where the service runs).
- **Plan:** accept, because the safety argument does not rest on the provider (it is treated like the model provider: remote, possibly wrong, a data source and never an authority), and what is assumed of it is confidentiality only (a truthful bank, a truthful retention claim), written here and not checkable from our side.
- **Operations:** what a deployment must provide and pass: `docs/memory-operations.md`.
- **Covers:** `module:Lung.Memory`

### T53. docker, run by `lung-queue doctor` to verify and pull pinned Postgres images
- **What:** `lung-queue doctor` invokes `docker info`, `docker image inspect`, and `docker pull -q` on the pinned Postgres image references read from `pool/PGIMAGE` and `pool/PGIMAGE.plain`.
- **Enters:** `impl/Lung/PoolQueue.lean` (`probeDoctorDockerImages`), `spec/LungSpec/Doctor.lean` (`checkDockerImages`).
- **Assumes:** docs/trust-boundary.md (T53: Docker CLI exit codes for `docker info`, `docker image inspect`, and `docker pull -q` as used by `LungSpec.Doctor.checkDockerImages`).
- **Test:** `scripts/test_doctor.sh` (offline fake `docker` checking present images, self-healing pull on missing images, and fail-closed on pull failure).
- **Owner:** the host (Docker engine); captain.
- **Plan:** accept, because pinned Postgres images are container artifacts managed by the host's Docker daemon and pulled by digest/tag during preflight.
- **Covers:** `tool:docker`

### T54. `Lung.McpPort`: external MCP server stdio and HTTP/bearer JSON-RPC 2.0 client
- **What:** `Lung.McpPort` (`impl/Lung/McpPort.lean`) implements stdio (`IO.Process.spawn` newline-delimited JSON-RPC 2.0) and HTTP/bearer (`Lung.httpPost`) transport for external MCP servers configured via `LUNG_MCP_SERVERS`, discovering tools via `initialize` -> `notifications/initialized` -> `tools/list` and binding qualified `mcp__<server>__<tool>` `ToolPort`s via `LungSpec.McpClient.mcpToolPortM`.
- **Enters:** `impl/Lung/McpPort.lean`, wired into `impl/Lung/Roles.lean` (`buildEnv` -> `Lung.McpPort.discoverPorts`).
- **Assumes:** `spec/LungSpec/McpClient.lean` (typed config, JSON-RPC 2.0 codecs, fail-closed qualification and refusal) and T02 (`Lung.httpPost` HTTP/1.1 + TLS framing) / `IO.Process.spawn` stdio pipe framing.
- **Test:** `lung-check Lung.McpPort` (stdio subprocess, loopback HTTP/bearer, qualification, and fail-closed JSON-RPC checks) and `scripts/test_mcp.sh` (end-to-end `lung-agent` process-boundary tests).
- **Owner:** captain; the lung caretaker.
- **Plan:** accept, because `Lung.McpPort` is a thin I/O boundary over `LungSpec.McpClient` and `Lung.httpPost`, with all config parsing, JSON-RPC validation, and tool-name qualification in the Lean specification.
- **Covers:** `module:Lung.McpPort`

### T55. `Lung.AcpPort`: ACP v1 JSON-RPC 2.0 stdio server adapter
- **What:** `Lung.AcpPort` (`impl/Lung/AcpPort.lean`) implements the newline-delimited JSON-RPC 2.0 stdio server (`serveWith`, `serveStdio`) for `lung-agent --acp`, dispatching `initialize`, `session/new`, `session/prompt`, and `session/cancel` over injectable session/prompt/cancel callbacks and streaming `session/update` notifications to stdout.
- **Enters:** `impl/Lung/AcpPort.lean`, wired into `impl/Lung/CoreMain.lean` (`runAcpServer` -> `Lung.AcpPort.serveStdio`).
- **Assumes:** `spec/LungSpec/AcpV1.lean` (JSON-RPC 2.0 envelope and ACP v1 method codecs, fail-closed protocol version/method/params validation, `AcpSessionState`, and `ChatTrace.ChatEvent` / `VbmWork.Outcome` -> `session/update` & `StopReason` mapping) and OS `stdin`/`stdout` line framing.
- **Cancellation (3.2.1):** `LungSpec.AcpCancel` fences one active prompt. The reader accepts `session/cancel` requests and notifications while the writer runs. A request reply `{}` is not evidence of a halt. Wait for the original prompt's `stopReason: cancelled`; if process exit matters, close stdin and verify exit separately. A cancellation that wins before normal terminal commitment ends the signed journal, not just a round. A subsequent prompt needs a fresh session. Previously admitted effects are not rolled back; reconcile uncertain external effects at the recipient. Cancellation cannot interrupt every boundary (e.g. blocking DNS, external tool transports, setup, backpressured stdout). Do not presume a halt on timeout or bare exit. The mutex orders admission and output; timing and OS interruption are not proved. The concrete terminal codec witness uses `native_decide`.
- **Test:** `lung-check Lung.AcpPort` (offline stdio protocol) and `scripts/test_acp.sh` (delayed ordinary and watched HTTP, retry backoff, a resumed turn, a sleeping Python guest, no second tool or retry, journal readback, reattachment refusal and a fresh session).
- **Owner:** captain; the lung caretaker.
- **Plan:** accept, because `Lung.AcpPort` is a thin I/O boundary over `LungSpec.AcpV1` and `LungSpec.ChatTrace`, with all JSON-RPC decoding, validation, session state transitions, and event/outcome mapping in the Lean specification.
- **Covers:** `module:Lung.AcpPort`

### T56. SSE framing and dispatch progress
- **What:** The pinned stream reader and its native export header. The agent uses the Lean API, not the standalone C ABI.
- **Enters:** `VbmLlm.splitEvents` and `LungSpec.HttpProgress.observe` use the reference and array machines respectively. The array scanner uses T13-style native SIMD operations covered by the SIMD entry above.
- **Assumes:** `docs/trust-boundary.md`: CPU dispatch and native byte search agree with their models; decoded HTTP chunks preserve the original body bytes. Parser proofs do not establish provider completion.
- **Test:** `scripts/test_openresponses.sh`, `scripts/test_provider_stall.sh`, `scripts/test_stream.sh` and `Lung.SubstrateCheck` exercise fragmentation, silent peers, and dispatch.
- **Owner:** Lung transport maintainers.
- **Plan:** accept because the reader is pinned and both paths have executable conformance checks; repeat them on upgrades.
- **Covers:** `pin:vbm-sse` `dep:vbm-sse/include/vbm_sse.h`

### T57. Shared freestanding runtime
- **What:** The pinned single-threaded C23 runtime and native/WASM extraction tools, not the hosted agent allocator.
- **Enters:** Freestanding builds of the JSON and SSE dependencies.
- **Assumes:** `vendor/vbm-rt/README.md`: The allocator, object layout and initialization match the pinned Lean toolchain; no unsupported operation is reached.
- **Test:** `vendor/vbm-rt/tests/test_rt.sh` and the upstream runtime smoke, native and WASM suites exercise the exported closures. `land-pin verify` checks the source identity here, not runtime semantics.
- **Owner:** VBM runtime maintainers.
- **Plan:** verify closure and initialization checks for each new extraction root.
- **Covers:** `pin:vbm-rt`

### T58. URI parsing fixture
- **What:** `example.org` is a reserved example domain used as input data only.
- **Enters:** `LungSpec.HttpEndpoint` compile-time examples.
- **Assumes:** `spec/LungSpec/HttpEndpoint.lean`: No DNS, network service or third-party availability is required.
- **Test:** `spec/LungSpec/HttpEndpoint.lean`: The parser examples check default HTTPS port and refusal of user information without opening a socket.
- **Owner:** Lung transport maintainers.
- **Plan:** accept because the fixture is parsed locally and never resolved.
- **Covers:** `host:example.org`

### T59. Agent process shutdown
- **What:** `substrate/agent_exit.c` wraps only the generated agent main at link time.
- **Enters:** `lakefile.lean`, `lung-agent` target.
- **Assumes:** `docs/trust-boundary.md`: the generated main finishes application cleanup and task finalization before returning. No required effect depends on an exit handler.
- **Test:** `scripts/test_cli.sh` checks output and exit status; `scripts/test_session.sh` reopens the signed journal after exit.
- **Owner:** Lung runtime maintainers.
- **Plan:** replace when the hosted runtime joins libuv activity before process-global signal teardown.
- **Covers:** `file:substrate/agent_exit.c`
