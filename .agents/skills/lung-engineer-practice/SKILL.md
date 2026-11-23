---
name: lung-engineer-practice
description: >-
  Engineering workflow for specs, proofs, tests, areas, and reporting in this repository. Use when writing Lean specs or proofs, refactoring, adding tests, or preparing changes that touch areas or gate rules.
---

# lung-engineer-practice

Follow `AGENTS.md` for core invariants, proof rules, and Lean 4.35.0 gotchas. This procedure covers how to sequence, measure, test, and report engineering work.

## When to use

Use when authoring or refactoring Lean specs/proofs, adding binary tests, changing files across areas, or reporting verification results.

## Steps

1. **Split proof-heavy work.** Land definitions first and theorems in later items so workers do not hit their money fuse mid-proof ([measured]: 6 of 11 fuse kills in one day were 900-1,700 line items). Never leave `sorry`: prove the smaller true statement and state what remains.
2. **Measure before multi-module refactors.** Benchmark the suspected cause on ONE module before refactoring others ([measured]: an inferred-cause refactor slowed 3 of 4 modules and was reverted).
3. **Add non-vacuity witnesses.** Beside every conditional theorem (`AGENTS.md`), write a concrete `decide` or `simp` example showing its hypothesis can hold.
4. **Watch Lean 4.35 gotchas.** Beyond `AGENTS.md` ("Lean 4.35.0 gotchas"): `show` is reserved; `String.splitOn` and `toNat?` do not reduce under `decide`; never stack two doc comments; and the forbidden-construct scan is a text match, so mark any intentional comment mention per `scripts/tier1.sh`.
5. **Test only the boundary.** Per `AGENTS.md` ("Proofs, not tests"), test only what Lean cannot see: process boundaries, disk files, sockets, clocks, signals, and the jail.
6. **Avoid shared-file contention.** Do not make every change edit a shared aggregate (registries, generated indexes, exact-size baselines, running logs). Add one file per change and derive aggregates at read time.
7. **Keep areas disjoint and land additive-first.** A path in two areas triggers both; an unmapped path triggers everything. Factor changes into disjoint areas. Because `land-a-change` judges a commit by the **base's** rules, land new area/gate additions first and deletions in a follow-up commit.
8. **Report honestly.** Separate what you measured, what you inferred, and what you did not check. Correct a wrong claim in the next message rather than defending it.

## Verify

- Conditional theorems build with their non-vacuity witnesses and zero warnings.
- New tests exercise only process/IO boundaries and pass under Tier 1.
- Area audits run their own steps without needing unowned paths.

## Do NOT

- Do not bundle definitions and all proofs into one large item.
- Do not re-assert proved Lean decisions through binary tests ([measured]: was 67% of gate time).
- Do not refactor multiple modules on an unmeasured hypothesis.
- Do not delete old area/gate scripts in the same commit that introduces new area rules.
