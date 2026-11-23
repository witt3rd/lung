# 0075: Flags, shadows, and unwired modules have exits

Status: **superseded** (by `0081-no-feature-flags.md` for feature flags, and by **evidence-gated exits** on 2026-11-23). Documents only: no spec, no code, and no profile changes with this decision. Synthesis and inventory: `docs/studies/flags-audit/README.md` and `docs/studies/flags-audit/slices.md`.

> **Note (2026-11-23, Owner's Ruling):** Every calendar exit in this document (`by <YYYY-MM-DD>`, `wire-by: <YYYY-MM-DD>`, and the 14-day / `2026-12-20` shadow window below) is **superseded by evidence-gated exits** (`docs/studies/shadow-gates.md`). A shadow stage runs continuously, a typed function over recorded evidence computes the comparison, and the system raises a Decision Card to the owner the moment the evidence is decisive (or clearly never will be); silence is never approval.

## Why (measured 2026-11-22)

The audit (`docs/studies/flags-audit/`) scanned the repository (`spec/`, `impl/`, `pool/`, `scripts/`, `docs/`) and found:

- **32 environment switches** (`LUNG_*` turning behaviour on or off, out of 164 distinct `LUNG_*` names): 4 ready to promote (already on in pool runs), **16 to delete** (10 dead/retired, 5 live stale toggles, 1 test hook reclassified), and 12 kept with an exit.
- **21 host-profile switches** (`host.json`, absent = off): 3 ready to promote, **6 dead keys** still documented with zero code readers, and 12 kept with an exit (including permanent capability ports misfiled beside rollout flags).
- **1 live shadow mode** (`judge_shadow_model`, in 7 files) with **zero recorded comparison runs** in the repository, 1 retired shadow (`LUNG_WAKE_SHADOW`) still in prose, and 5 designed shadows waiting behind it.
- **58 unwired spec modules** (17,265 lines, out of 251 `spec/` modules): **36 to delete** (9,020 lines of spec + ~1,400 lines of suites), 21 kept with a wiring deadline, plus `Ledger`. Crucially, the hand-written `UNWIRED` docstring label was wrong in both directions: **37 of 64 labelled modules are wired**, and **32 unwired modules carry no label**.

A flag without an exit is permanent; a shadow without a comparison proves nothing; an unwired module without a clock rots while still compiling and linking its initialisers into every shipped binary.

## Decisions

1. **Reversible and bounded changes land ON by default.**
   A change that is reversible (one `git revert`, or a profile key that restores today's bytes) and bounded (its cost is a named limit in `docs/limits.md`, or a recorded per-call spend) lands **ON** by default. "Default off" is reserved for changes that are **irreversible** (deleting data or history), **unbounded** (spending without a fuse or breaker), or a **cross-host protocol hazard** (e.g., mesh `send` before `addressed` is deployed on all hosts); and then the change must state which hazard requires off-by-default.

2. **Every flag is born with its exit criterion and date.**
   Any change that adds a switch (an env var `LUNG_*` turning behaviour on/off, a host-profile rollout key, or a multi-state `mode`) must include, in the same commit and in the flag's own definition, an exit annotation:
   `exit: <measurement or condition that flips/deletes it> by <YYYY-MM-DD>`
   with the date **at most 8 weeks** from introduction. Permanent host-capability ports (e.g., `scope_slice`, `oauth_dir`, `telemetry`) and CLI operational flags are annotated `port:` (not rollout flags) so they do not accumulate as pending flags.

3. **A flag is deleted in the change that flips it.**
   Promoting a flag ON is one change that deletes the flag, its off-branch, its profile key, and its flag documentation; retiring it is the same. There is no state "on everywhere and still a flag".

4. **A shadow mode lands WITH its comparison.**
   A change that introduces a shadow mode must land, in the same change or before any host enables it, the typed join/comparison command that pairs shadow records with task outcomes and prints the promotion measurement (as `lung-judge-report` does for `judge_shadow_model`), and must name the hosts that will record it. A shadow without a comparison is refused; a shadow with zero recorded comparisons after its exit date is deleted.

5. **An unwired spec module has a wiring clock.**
   A spec module added without an importer in a shipped executable must carry in its module header:
   `wire-by: <YYYY-MM-DD> item: <backlog-id>`
   with the date **at most 6 weeks** out and the item present in `docs/backlog/`. If not wired by that date, it is deleted in the next change together with its test suite and ledger claims (`git log` preserves history; `docs/proof-ledger.md` is regenerated). Theorem-only modules over already-wired specs (`Laws`, `Liveness`) are annotated `proofs-of: <Module>` and are not counted as unwired.

6. **The register of live flags, shadows, and unwired modules is derived from the tree.**
   No hand-kept `UNWIRED` docstring or markdown table is trusted. One generator in the family of `scripts/gen-aggregates.sh` derives from `spec/`, `impl/`, `pool/`, `scripts/`:
   - (a) every env switch and host-profile switch read by code, its default, and its `exit:` (or `port:`) annotation;
   - (b) every `spec/LungSpec/**` module not in the import closure of any shipped binary root (**excluding** the generated umbrella `LungSpec.lean` and `proofs-of:` theorem-only modules), with its `wire-by:` annotation;
   - (c) every shadow record kind emitted and the reader/comparison command for it.
   Hand-written `UNWIRED` docstring tags are deleted and not replaced.

7. **Tier 1 enforces the clock (`--check`).**
   `scripts/tier1.sh` runs the register generator with `--check` and fails when:
   - a live switch lacks `exit:` or `port:`, or has an `exit:` date in the past;
   - an unwired spec module lacks `wire-by:` or `proofs-of:`, or has a `wire-by:` date in the past;
   - a shadow record kind has no comparison reader.
   Initial dates come from `docs/studies/flags-audit/README.md`, so the first check passes; when a date passes, Tier 1 turns red until the owner or a worker flips or deletes the item—making the deadline self-enforcing without human review.

## Consequences

- `AGENTS.md` ("Features") is updated once this decision is accepted to replace unconditional "behind a flag defaulting OFF" with rule 1–5 above.
- Workers can execute every promotion or deletion slice in `docs/studies/flags-audit/slices.md` without asking: each slice is bounded, disjoint, and deletes the flag/module it settles.
- Permanent capability ports (`scope_slice`, `oauth_dir`, `telemetry`) and CLI modes (`--reviewer`, `--reply-ends-round`) stop masquerading as rollout flags.

## Not decided here

- The exact syntax of the generator script (`scripts/gen-flags-register.sh` or subcommand of `lung-check`), left to Slice G1 after the stale-label cleanup.
- Whether the owner wants a missed-rescue live arm for the decision-model progress judge (`judge_shadow_model`), decided by the owner when `lung-judge-report` evidence is decisive (see `docs/studies/shadow-gates.md`; calendar window superseded 2026-11-23).
