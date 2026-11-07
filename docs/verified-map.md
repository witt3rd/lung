# Where the unverified mass is

The short, current answer to "where is the unverified mass", for the whole of `lung-agent`.
Read this with `docs/trust-ledger.md` (the per-entry contracts and keys) and `docs/trust-boundary.md`
(the boundary contracts); this page is the map, those are the details.

**Measured** on 2026-11-07 at commit `92d3eac` (the worktree `agent/lung-map-a7-w3`) with:

```
lake build Lung.CoreMain
mise exec -- lake env lean --run scripts/ClosureGate.lean --handlers --top
```

**On `d26028c` (2026-11-06), the commit this item was written against, the gate printed:** spec 247,539;
handler 76,339; unverified 1,860; total 325,738; specified share 75.99 %. The numbers below are the run
above (19 commits later): spec 247,571; handler 76,235; unverified 1,939; total 325,745; share 76.00 % —
the handler mass fell by 1,230 while the unverified mass rose by 79 (`Lung.Clock.nowMs` is new unverified code, and
`Lung.CopilotNet` is 1,860 of the 1,939). Re-run the command, do not trust this page: it is a snapshot.

Mass is expression nodes (a count of definitions can be moved by merging or splitting, the node mass cannot).
"Executed" means reachable from `Lung.CoreMain`; the Lean toolchain's 792,048 nodes are outside every
number here.

## The table: handler and unverified mass by component

Size 100 % = the 78,174 unverified nodes the gate counts (handler 76,235 + UNVERIFIED 1,939): the code we
execute and have not proved. "Of total" is of the 325,745 executed nodes (everything of ours the machine
reaches). The `Lung.*` modules are the gate's own `--handlers` rows, grouped: all 28 of them are in the
table, and the group masses sum exactly to the 76,235 handler mass the gate prints. The group percentages
are arithmetic on those rows, not gate output; the gate's own printed figures for the whole tree are the
share (76.00 %) and the deciding mass (0.71 %).

| Component (gate modules) | Nodes | % of unverified | % of total | Trust ledger |
|---|---:|---:|---:|---|
| **Harness**: loop, CLI, interpreter, profiles (`CoreMain` 7,951; `Interp` 7,634; `Roles` 5,143) | 20,728 | 26.52 | 6.36 | T21 |
| **Other I/O**: instances, model call, wake, members, limits, instructions, ledger, inbox, breaker, env (`Instances` 5,215; `ModelCall` 5,161; `Wake` 2,724; `Members` 2,399; `Limits` 2,331; `Instructions` 2,306; `Ledger` 1,890; `Inbox` 927; `Breaker` 733; `InboxPort` 447; `Env` 428; `Http` 74) | 24,635 | 31.51 | 7.56 | T22, T18, T31, T11 |
| **Fleet verbs** (`Chief` 8,454; `Fleet` 6,709) | 15,163 | 19.40 | 4.65 | T20 |
| **Journals/store** (`Jnl` 3,380; `Store` 1,843; `Sign` 1,347; `JournalIO` 3) | 6,573 | 8.41 | 2.02 | T22, T01, T12 |
| **Jail/executor** (`Python`) | 3,431 | 4.39 | 1.05 | T09, T10 |
| **Parsers/codecs/renderers** (`Llm` 1,245; `Native` 845; `Models` 396; `Verifier` 361) | 2,847 | 3.64 | 0.87 | T18 |
| **OAuth** (`Copilot`) | 1,745 | 2.23 | 0.54 | T19 |
| **Tools** (`Ports`) | 1,113 | 1.42 | 0.34 | T21 |
| **UNVERIFIED** (`CopilotNet` 1,860; `Clock` 79): no conformance suite claims these | 1,939 | 2.48 | 0.60 | T19, T04 |
| **Total unverified** | 78,174 | 100.00 | 24.00 | |
| — of which: handler mass (named, tested, not verified) | 76,235 | 97.52 | 23.40 | |
| — of which: spec, proved (not unverified; for the share) | 247,571 | — | 76.00 | |

Two rows of context the same run prints: handler mass is 76,235, **5,082 above** the recorded target
71,153 (`scripts/closure-baseline.txt`), and the specified share 76.00 % is **below** its 76.05 % floor,
so the ratchet reports both (it never refuses, decision 0022).

**Not in the table, because the gate does not count them:**
JSON-RPC has no code in the tree (grep finds the words only in `docs/studies/codex-agent-loop.md`) and the
C substrate and the Python guest are outside Lean: they are the carve-out table below.

## After the journal migration (commit `f995d98`: `Lung.Jnl` runs on the pinned `vbm-journal`)

Measured with the same two commands on `23fb0e6` (the parent) and `f995d98` (reported, not gated; the table above is the older snapshot):

| | before (`23fb0e6`) | after (`f995d98`) |
|---|---:|---:|
| spec (specified) | 247,439 | 276,465 |
| handler | 75,355 | 74,816 |
| boundary (the library's extern shims) | 0 | 9 |
| unverified (`Lung.Durable` is 77) | 1,939 | 2,016 |
| specified share | 76.19 % | 78.25 % |
| journal handlers: `Jnl` + `Sign` + `JournalIO` | 4,730 (3,380 + 1,347 + 3) | 4,273 (3,668 + 605) |
| `substrate/journal.c` | 126 lines | deleted (the library's C is the shim table) |

The handler mass fell by 539, of which the journal's 457: the protocol (recovery, append, the chain, the signature, the torn tail) is the library's now, but `Journal.open`'s sequence
(1,364 nodes: take the lock, reset, drop the signature, load the key, recover, read, print the note) is still handler code. Most of the share rise (+2.06 points) is the library's
30,454 reached nodes being counted as specified (its rev and spec_hash match the lock) and `LungSpec.JournalDrive`; lung's own proof effort is `JournalDrive` (about 120 lines).
The library's `@[extern]` shims are counted as boundary items now (`scripts/ClosureGate.lean`: an extern of a pinned library is a boundary item, not spec).

## The carve-out table: executed, outside Lean, unverified

Every row is an entry of `docs/trust-ledger.md`; the key column is its `Covers:` key, so the gate
(`scripts/trust-ledger-check.sh`, Tier 1) derives the required set from the tree and a new boundary with no
entry fails.

| Carve-out | Why it cannot be proved here | Ledger entry | Key |
|---|---|---|---|
| The journal's shims: `native/vbm_journal.c` of the pinned `vbm-journal` (write, fsync, fsyncDir, truncate, readFile, replace, SHA-256; lung's own `substrate/journal.c` was deleted) | durable append is a syscall contract; the library proves its driver equal to its model over these (`impl_step_eq`), the C meeting its model is tested, not proved | T01, T33 | `module:Lung.Durable`, `module:VbmJournal.Real`, `module:VbmJournal.Sha256`, `pin:vbm-journal` |
| `substrate/http.c` socket + TLS (417 lines) | no machine-checked model of the TLS stack exists here; only its assumed contract is stated | T02 | `file:substrate/http.c`, `extern:lung_http_request`, `os:eventfd`, `os:dns` |
| OpenSSL (libssl, libcrypto) | linked statically from the Lean toolchain; remote and unmodelled | T03 | `lib:ssl`, `lib:crypto` |
| libc and the kernel's syscall surface | glibc and the syscall surface are outside the proofs | T05 | `libc` |
| The Lean runtime and standard library | emitted C, refcounting, the compiler's reset/reuse | T06 | `lean-runtime`, `toolchain:Init`, `toolchain:Std`, `toolchain:Lean` |
| The Lean compiler, C compiler, build pins | translation to C is trusted (docs/trusted-compiler.md) | T07 | `file:lean-toolchain`, `file:mise.toml`, `file:lakefile.lean`, `tool:cc`, `tool:lake`, `tool:mise` |
| CPython and the Python guest (`impl/Lung/guest.py`, 643 lines) | the interpreter is a stock CPython; the guest source is data to us | T09 | `file:impl/Lung/guest.py`, `module:Lung.Python`, `tool:python3` |
| bubblewrap and the kernel's namespaces | containment is enforced by bwrap, not by a proof | T10 | `tool:bwrap` |
| Process spawning (members, crews, validators) | a child process is opaque | T11 | `module:Lung.Members`, `os:process`, `tool:bash` |
| Host tools: `stat`, `git`, `gh`, `doppler`, `wt`, `nm`, `jq`, `flock`, `timeout`, `python3` | each is another program's behaviour | T13-T17 | `tool:stat`, `tool:git`, `tool:gh`, `tool:doppler`, `tool:wt`, `tool:nm`, `tool:jq`, `tool:flock`, `tool:timeout` |
| The OS file semantics (`flock`, `rename`) | the journal's one-live-writer and atomic rename are the kernel's | T12 | `os:flock`, `os:rename` |
| The model providers and the CA bundle/clock | remote and untrusted; replies are parsed by handler code | T18, T04 | `host:openrouter.ai`, `host:api.individual.githubcopilot.com`, `host:api.enterprise.githubcopilot.com`; `ca-bundle`, `os:clock` |
| GitHub OAuth for Copilot | needs the live GitHub service; no offline suite | T19 | `module:Lung.CopilotNet`, `host:github.com`, `host:api.github.com` |
| GitHub Actions, the wake path outside the proofs | third-party YAML with a token; `chief-run` and its units | T23, T27-T30 | `file:.github/workflows/ci.yml`, `file:scripts/chief-run`, `outside:tick-unit`, `fs:resolutions` |

The handler rows of the table above (`Chief`, `Fleet`, `Interp`, ...) are ledger entries too — T20, T21,
T22 and T19 name them under `module:` — because a module the gate classes `handler` is named and tested,
never verified.

## The rule: new behaviour is plan-first

**A handler performs; the spec decides.** New behaviour lands as a plan: a total `LungSpec` function that
returns a *plan record* (what to do), with theorems over it, and a handler that only executes the plan
(I/O, in order). If a different correct implementation of the handler could change what the system does,
the decision is in the wrong place and belongs in `spec/` (AGENTS.md, "A boundary never decides").

What un-planned features cost: **0.28 handler nodes per spec node**. That is the figure to hold against
the measured ratio today, 76,235 handler nodes over 247,571 spec nodes (**0.31**): un-planned features —
a feature written straight into a handler and moved into the spec afterwards — are what put those handler
nodes there (HANDOFF section 7 item 3 records 50,565 nodes moved out so far). The recorded target is
71,153 and the ratchet reports every node above it (5,082 today); the road down is the `vbm-*`
conversions, never a relabel, and 0.28 is the ratio to watch fall as they land.
