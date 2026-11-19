# 0062: where code lives, in order: core, then the family, then the product (and the rule of two)

Status: accepted (2026-11-18; the owner: "keep an eye on general purpose and value `vbm-*` libraries versus those that are really specific Lean specs to a product or any project"). Extends 0056 (one product, many deployments) and the placement rule of the first product's plan (`docs/plan/01-decisions.md`).

## What the sweep found (2026-11-18, after one afternoon of parallel workers)
71 names are defined in more than one repository. The commodity ones: `Ratio` in three places (a forecast library, the first product's units module, lung's metrics), `Prob` in two, `Sorted`, `insertE`, `mean`, `normalize` and `quantile` in lung and the first product alike; lung alone has TEN hand-written insertion sorts (Backlog, BlockDigest, Flow, Health, RiskOrder, Schedule, ScoreboardFormat, Spawn, WorkLaunch, WorkRun), each with its own sortedness and permutation proofs. And Lean 4.35's CORE already ships `Rat` (`Init.Data.Rat`, with a lemmas file), `List.mergeSort` with `List.mergeSort_perm`, and the standard library ships `Std.Time` (calendar dates): the hand-built `Ratio`, the sorts and the first product's `Date` reinvent them. Independent workers reinvent the same small utilities because nothing told them not to; nothing in a gate can see it.

## The rule (three questions, in order)
1. **Does Lean's core or `Std` already provide it?** Then USE it and prove only what is missing on top. Never reimplement: `Rat` for exact rationals, `List.mergeSort` and its lemmas for sorting, `Std.Time` for civil dates and durations, `List.*` lemmas for lists. A production `vbm-*` library imports `Init` and itself only, so for it `Init` is the whole core; its PROOFS and a product's specifications may import `Std`.
2. **Is it GENERAL** (useful, unchanged, to another product)? Then it belongs to the public `vbm-*` family under the owner's account, NOT to the product. Look first (the family's registry; the product's `docs/plan/70-components.md`): if it exists, DEPEND on it (vendored, pinned). If it does not, a product may INCUBATE it locally, marked in its docstring `incubating: candidate vbm-NAME`, until the first stable point, then it is extracted (as the scoreboard was extracted from lung).
3. **Otherwise it is SPECIFIC** to this product and stays in the product, factored into specification and theory.

## The rule of two
A general thing defined in a SECOND repository is a defect on arrival: the second definition is the moment to extract (or to use core, if question 1 now answers). The sweep above is exactly that check, run by hand; it becomes a standing steward duty (0053) and a family card metric (`duplicated-definitions`).

## Who decides what is general
Generality is a JUDGMENT (the judgmental kind of decision): a person decides, or a decision model is asked "is this module free of anything specific to a product?" in SHADOW and its answers are recorded and compared with the person's. The decidable part is a gate: no private name in a library (the public lint), no import of a product module, the same top-level name defined in two repositories (the sweep).

## The first consolidation (queued, 2026-11-18)
Lung: one proved sorting adapter over core (`SortCore`), then the ten hand-written sorts replaced by it and deleted (statements unchanged: the theorems keep their names and meaning); the local `Ratio` and `quantile` moved onto core. The first product and the libraries: after the current waves land (their in-flight specifications use the duplicated types, so changing the base mid-flight would break them): `Ratio` onto `Rat` everywhere; the first product's `Date` onto `Std.Time` unless a gap is shown; the sorts onto core; then the rule of two for what remains (`Prob` shared by the decision and the product's units; the discrete distributions of the product's belief and of the forecast library).

## Not decided here
Whether a micro-library is worth it for an adapter of a few theorems over core (`SortCore`): lung adopts it locally first; a second repository using it makes it a family library by the rule of two.
