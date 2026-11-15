# 0044: a validation stage is reused when what it reads is byte-identical (any project)

Update 2026-11-15: lung now uses the inert-path form of this rule (vbm-land 0.19.1: `LAND_INERT`, a documentation change skips Tier 1) and the release candidate (`LAND_RC_CMD`); the general memo (slices 2 to 6) is still to build.

Status: accepted 2026-11-15 (the owner: "re-validation isn't necessary unless the rebase touched what the work touches... this must work in the general case, across any kind of software project"). Slice 1 (the spec) lands with this record.

## Context
When `main` moves while a commit is being landed, the lander rebases and validates the whole commit again. Measured 2026-11-15 (`docs/roadmap-to-vbm.md` section 9): six disjoint one-line items cost ten validations, one item paid 47 minutes for a file; each repeat costs build (about 130 s), the global gates (about 105 s) and the tests (30-90 s). Two partial mechanisms exist and neither is general: test selection (0011, `scripts/tests-map.txt`, file names and lung's own import closures) and the gate cache (0014, a list of inputs per gate, lung's own gates). "The rebase changed none of the same files" is the right instinct but unsound as a rule on file names: a change to a definition in one file breaks a caller in another, and global gates (specified share, the ledger, generated aggregates) can fail on a combination of two changes that each pass alone.

## Decision
A validation is a set of **stages**; each stage is a command that reads files. **A stage's result is a function of the content of what it reads, so it is reused exactly when that content, and the set of files its patterns match, is byte-identical to a previous green run of the same stage under the same command and tools.** Otherwise it runs. This is stated over paths and content digests only: no language, build system or test framework is named, so it holds for any project. `LungSpec.ValidateMemo` is the decision, proved:
- `answer_sound`: under `Faithful` (the verdict depends only on the paths the stage expands to and their contents) and a store of honest records, a reuse answer is the verdict a fresh run gives;
- `answer_complete`: nothing it reads changed, so a record is found (no needless rerun);
- `impure_runs`, `no_record_runs`: a stage that is not pure never reuses; no record means run (fail closed);
- `verdict_eq_full`: the verdict of a plan that reuses where it may equals the verdict of running every stage. A memoized Tier 1 changes how much runs, never what lands.

**The assumption is enforced, not trusted.** `Faithful` is a property of how a stage is run: in a sandbox that mounts only the paths the stage declares (the lander's jail machinery, `bwrap`), with no clock fixed to wall time and no network. A stage that reads an undeclared file fails loudly instead of silently returning an answer that depends on it. A stage that cannot be run that way is `pure = false` and always runs (a test with a timer, a flaky test, anything needing the network).

**What a project writes:** a stage manifest in the repository (`.land/stages`): for each stage its name, command, read patterns and tool identity. Finer stages reuse more (a test per file with its own patterns beats one `make test`), a single stage for the whole suite is still sound (it reuses only when nothing at all it reads changed). Where a project's own build tool is already content-addressed and incremental (lake, cargo, bazel, nix), the build stage keeps using its cache; the tool's own soundness is a ledger entry, not a premise of this decision.

**Digests** are git blob and tree ids (`git ls-files -s`, `git ls-tree`): no file is hashed again. The environment digest names the command and the tools (the tool binaries and libraries are among the stage's declared, mounted inputs, so a toolchain change changes the key).

**Where it lives.** The spec is general; it is lung's first and the lander family's second consumer (`vbm-land` is vendored by every repository of the family), so it is extracted as a library when slice 4 needs it there. The record store (a content-addressed table shared by every host, Postgres, which the pool already has) and the sandbox runner are boundaries, each with a contract, a conformance suite and a ledger entry.

## Slices (each lands alone, each says what it deletes)
1. **The spec and its vectors** (this landing): `LungSpec.ValidateMemo`, `Lung.ValidateMemoCheck` (12 cases, 3 mutants).
2. **The stage manifest and the sandbox runner**: run one stage with only its declared inputs mounted; conformance: a stage that reads an undeclared file fails, and a recorded run followed by a reuse equals a fresh run on a corpus of real lung stages.
3. **The record store**: put/get by key, shared across hosts; conformance suite like `pool/conformance.sh`.
4. **The lander**: `vbm-land` plans each validation from the manifest and the store and runs only the stages with no matching record; the typed summary says which stages were reused. A release of vbm-land; every repository that vendors it may adopt the manifest, none must.
5. **Lung's Tier 1 as stages** (build, self-tests, one stage per test script with its patterns, the global gates). Deletes: test selection (0011) and `scripts/tests-map.txt` generation, and the gate cache script (0014): their job is this.
6. **Measure**: validations per landing and seconds saved, in the scoreboard.

## Limits (stated, not hidden)
- Reuse of a **red** verdict on identical inputs is allowed (the same inputs give the same answer); the lander still refuses a landing that has a red stage.
- A project whose validation is one opaque command with no declared inputs reuses nothing, and is exactly as sound as today.
- The sandbox is Linux (`bwrap`); the spec is not: another platform needs only another way of showing a stage a view.
- Reviews by a model are stages whose inputs are the diff and the files read; reusing them is a later slice and needs the same discipline.
- It does not remove the serial landing at the tip of `main`; the validation train (docs/roadmap-to-vbm.md section 9) is the other half and composes with this.
