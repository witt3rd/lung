# 0045: footprints are regions, supplied per ecosystem by a provider

Status: proposed 2026-11-15 (the owner: "a coverage map should itself reduce what tests are needed per change; tightly bound, to minimize latency and maximize landing throughput; this must be done per project and per codebase: a C project, Python, TypeScript, Lean: coverage varies greatly"). Builds on 0044 (a stage is reused when what it reads is byte-identical).

## What 0044 left open
0044 decides, for a stage, whether an earlier verdict may be reused, and says nothing about **how fine a stage is** or **where its read-set comes from**. The proved function takes opaque paths and digests, so it is already correct at any granularity; the work is to produce a *fine* read-set for each kind of project. A whole suite as one stage reuses nothing the moment any file it reads changes (spire-venue: about 3,900 test files, 25,000 tests, a change to one page reruns all of it). The target is the opposite: **the unit of validation is the single test, the unit of dependency is the region it executed, and a change reruns exactly the tests whose executed regions changed.**

## Decision
1. **A test is a stage.** The smallest independently runnable, independently memoized unit: a test file where the runner cannot do better (node `--test` runs a file per process), a single test where it can (pytest, a theorem). Its verdict is recorded under the digests of what it read.
2. **A footprint is a set of regions.** A *region* is the smallest span of a source file that has its own identity and digest: a function, a class, a theorem, a table definition, a SQL statement; a whole file where nothing finer is available. Lines are never the unit (they shift under unrelated edits; a region's digest does not). The footprint also holds the non-code reads of the run (data files, fixtures, configuration, the schema), at file granularity.
3. **The spec does not change.** `LungSpec.ValidateMemo`'s `Path` is an opaque key: a region is the key `path#region-id` and its digest is the digest of the region's content. A test is reused exactly when every region in its footprint has the same digest in the combined tree; selection is that rule, not a second one.
4. **The two ecosystem-specific pieces are a provider (a boundary, one per ecosystem, each with a ledger entry and a conformance suite):**
   - `regions(path, content) -> [(region id, digest)]`: how a file is cut into regions and each digested (a compiler's or parser's own definition of "function": clang for C, `ast` for Python, the TypeScript compiler for TS, declarations and kernel terms for Lean, statements for SQL; the whole file as one region when there is none). The same function runs on the base and on the new tree: a **changed region** is one whose digest differs.
   - `record(test) -> footprint`: run the test under the ecosystem's own coverage instrument and return the regions it executed and the files it opened.
   Conformance (each can fail): replaying a test with **only its footprint visible** (the 0044 sandbox) gives the same verdict (the footprint is complete); changing code **inside** a recorded region changes its digest and outside it does not; a formatting-only edit does not change a digest where the language can say so.
5. **A universal floor, then refinement.** A file-level tracer (the files a process opens: `fanotify` or `strace` inside the 0044 sandbox) works for any language and any build, at file granularity. Each ecosystem's provider refines it to regions where the language has a coverage instrument. A project with no provider is as sound as today and as fast as its file-level footprints allow.
6. **The map maintains itself.** Every run that executes a test refreshes its footprint; a test with no footprint runs and records one; a test marked flaky never reuses; a footprint that no longer matches (a region id that has gone) is a miss. The release candidate (vbm-land 0.19, `LAND_RC_CMD`) runs everything uncached and is the audit: a test that fails at the candidate while the map said "unaffected" is an **escape**, counted per project, and a map that escapes is quarantined to always-run until it records again.
7. **Where granularity bottoms out is the test, not the tool.** An end-to-end test that boots the whole application executes most regions and is reused almost never; no coverage map can change that. The report names such **wide tests** (those whose footprint exceeds a share of the code) and the score is **selectivity**: the mean fraction of tests run per change, per project. The remedy is test design (more tests that exercise little: unit tests, and in this family specifications and proofs), not more instrumentation.

## Providers, by ecosystem (what each can give and the first thing to build)
| Ecosystem | Regions | Footprint source | Notes |
|---|---|---|---|
| **Lean** | declarations (name plus the hash of its kernel term) | exact: the constants each theorem's term mentions (the closure gate already walks them); lake's import closure for modules | the best case: dependencies are exact by construction, not measured. A change to a definition invalidates only the declarations that mention it, transitively. Not built; the walker exists |
| **TypeScript / JS** (spire-venue) | top-level declarations (TS compiler) | V8 coverage per test file (`c8`, `node --experimental-test-coverage`), plus the module graph | the largest immediate target: about 3,900 test files, each one process, so a file is the natural test unit |
| **Python** | functions and classes (`ast`) | `coverage.py` dynamic contexts per test (what `pytest-testmon` does) | data files and fixtures need the file-level tracer |
| **C / C++** | functions (clang) | `llvm-cov` / `gcov` per test binary; build dependencies from the compiler's own depfiles (`-MMD`) | macros and headers: a changed header invalidates every test whose objects include it (the depfile says which) |
| **Rust / Go** | functions | the toolchain's own coverage and package graph | later |
| **Databases** | tables and migrations | the tables each test's queries touched (query log) plus the schema digest | 5,000 DB tests need this; a migration invalidates the tests that touch its tables. Start coarse (schema digest), refine from the log |
| **Any** | the file | the file-level tracer | the floor |

## What is measured first (before any provider is built)
A cheap experiment decides how much this buys on a real codebase: instrument a sample of spire-venue's test files with V8 coverage, build the footprint map, and replay its last N merged changes through "which test files does this diff touch?". The number is the selectivity. If a typical change touches a few percent of the test files, the plan is worth building for TypeScript first; if it touches most, the codebase has wide tests and the work is test design, not tooling.

## Slices (each lands alone and says what it deletes)
1. **The provider interface and its conformance harness** (the replay-with-only-the-footprint check, the digest-stability checks), in the family's library when the second consumer needs it.
2. **The selectivity experiment** on spire-venue (above); decides the order of the rest.
3. **The Lean provider** (exact dependencies from kernel terms), first in lung, where the walker exists. Deletes: `scripts/tests-map.txt` and its generator for the tests that depend on `bin:lung-agent` only through Lean modules.
4. **The file-level tracer** (universal floor), inside the 0044 sandbox.
5. **The TypeScript provider** for spire-venue, then Python and C as projects need them.
6. **The map store and the escape metric**, in the scoreboard (docs/roadmap-to-vbm.md section 9).

## Limits (stated, not hidden)
- A footprint is only as complete as its recorder: a read through a mechanism the instrument cannot see (a subprocess, a network call, generated code) is missing until the replay-with-only-the-footprint check fails; such a test is marked always-run.
- Coverage instruments slow a run (commonly 1.2 to 3 times); recording runs only on first sight, on the release candidate and on a schedule, never on every change.
- Dynamic languages resolve names at run time; a region executed only on a rare path is recorded only when a test takes it. The release candidate is the backstop for exactly this.
- Per-region digests need a parser per language; a language without one keeps file granularity, which is still sound.
