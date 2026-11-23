# 0063: a cohesive family: the placement battery, the rules against a dumping ground, and what other ecosystems teach

Status: proposed (2026-11-18; the owner: "consolidation is key"; judgment needs "a litmus test: a small battery of questions with a combined, weighted score: generality is one, consolidation another"; "we don't want MANY vbm-* libraries, we want a cohesive family"; "`core` is good, but we shouldn't have a dumping ground"; look at "other ecosystem approaches to library design"). Builds on 0062 (core, then the family, then the product; the rule of two) and the hub's decision kinds.

## The first finding, as proof the battery is needed
Within hours of being created, the three new libraries overlap: `vbm-decision` and `vbm-forecast` each specified a CALIBRATION module (the first: per-model thresholds from a labelled sample; the second: reliability and calibration error), and the first product's belief module defines discrete distributions the forecast library also needs and the random library will sample from. A battery asked of each module at birth would have said: "this belongs to the library that already owns calibration"; and "exact probabilities and discrete distributions are one concept with four consumers".

## The placement battery (typed questions; the kind of each in brackets)
Each question has a typed answer. The DECIDABLE ones are computed by code; the JUDGMENTAL ones are answered by a person or by a decision model whose typed answer (a probability) a truth table turns into a score; the weights and thresholds are the owner's data.
- **K, core.** K1 [decidable] does a name or function in Lean's core or `Std` cover it (a search)? K2 [judgmental, yes/no] does core cover the substance under other names? A yes stops the battery: USE core.
- **G, generality.** G1 [judgmental, yes/no] would another product use it unchanged? G2 [judgmental, a score 0 to 3] how free is it of product vocabulary (names, units, types)? G3 [decidable] how many repositories need it now (the rule of two)? G4 [decidable] the public lint passes and it imports no product module.
- **C, consolidation (cohesion).** C1 [judgmental, a choice] which existing family library's ONE-SENTENCE purpose already includes it, or none? C2 [decidable] does it import only what that library already imports? C3 [judgmental, yes/no] does adding it keep that library's purpose sentence true, without a new "and"? C4 [judgmental, a score] does it change together with that library?
- **D, the dumping-ground guard.** D1 [decidable] its name denotes a CONCEPT, not a role (`util`, `common`, `base`, `core`, `misc`, `helpers`, `shared`, `lib` are refused). D2 [decidable] its purpose is one sentence with no conjunction. D3 [decidable] every module is imported by another module of its library or is an entry point (no orphans).
- **S, stability.** S1 [judgmental, a score] will its interface still change weekly? An unstable general thing is INCUBATED in its first consumer, not extracted.
THE DECISION (a truth table, fail closed): K stops with `use-core`; else a high C with a library named by C1 gives `extend C1` (a new module, not a new repository); else a high G with G3 at two or more (or a named second consumer), D1 to D3 passing and C1 `none` gives `new library`; else a high G with an unstable S1 gives `incubate`; else `specific`. A missing, malformed or middling answer is `abstain`: a person decides. Default is the SMALLEST family: extend before create.

## The rules against a dumping ground
1. A library is named for a CONCEPT and has ONE purpose sentence without "and"; a role name is refused.
2. No grab-bag: a thing that fits no library's purpose is not "put in core": it is specific (stays in its product) or it is a new concept (the battery decides).
3. `vbm-rt` is the family's FOUNDATION and stays a runtime shim: its scope is closed by its purpose sentence; the numerics, protocols and algorithms are NOT "core" because they are general.
4. Additions to a library answer C3 in the commit that adds them; a library whose purpose sentence stops being true is split or its sentence is honestly rewritten by the owner.
5. Retirement: a library with no consumer for a period the owner sets is a retirement candidate (a steward duty), with its repository archived, not deleted.
6. Tiers, so that dependencies point one way: FOUNDATION (the runtime shim, the vector model) below EXACT NUMERICS AND PROBABILITY (rationals come from core; probabilities and discrete distributions in one library) below CODECS AND PROTOCOLS (JSON, SSE, HTTP, URI, base64, JSON-RPC, OAuth) and ALGORITHMS (random streams, forecast verification, typed decision models) below the HARNESS (work, dispatcher, orchestrator, journal, memory, context, the LLM contract, the lander, the scoreboard). A library may depend only on a lower tier or its own.

## What other ecosystems teach (from memory: every specific is to be verified by the study this decision commissions)
- **Python.** A broad standard library ("batteries included") froze quality and slowed change: modules were later removed as "dead batteries", and the third-party ecosystem (for example HTTP clients) overtook the standard module. Lesson: a broad core decays; curate hard and keep the core stable and small.
- **Rust.** A deliberately small `std`; the rest is crates, with team-blessed crates (random, regex, serialisation) and feature flags for optional parts. Lesson: granularity multiplies dependency trees and supply-chain exposure; curation by blessing is the answer; optional dependencies belong behind flags in one crate, not in many.
- **Haskell.** `base` grew into a dumping ground and was split (containers, text, bytestring); the answer to coherence was a CURATED SET (the Platform, then Stackage snapshots: versions known to work together). Lesson: curate and version the SET, not only the pieces.
- **Go.** A strong standard library, an explicit incubator tier with weaker compatibility promises (the `x` repositories), and the proverb that a little copying is better than a little dependency. Lesson: an incubator tier with its own, weaker contract; do not extract a library for three functions.
- **Node.** Micro-packages (the "left-pad" incident). Lesson: nano-libraries are fragile and costly; granularity follows cohesion and maintenance cost, not size.
- **C++.** Boost as the incubator the standard draws from, through review. Lesson: incubate then standardise: exactly our habit (a library is born in its first consumer and extracted when stable).
- **Java.** "Commons"/"utils" libraries became grab-bags; modules and a tiered JDK added boundaries. Lesson: the name `commons` is the failure; boundaries must be enforceable.
- **Clojure.** A small core and focused "contrib" libraries, each with a single purpose. Lesson: one concept per library, a small core.
- **Distribution releases.** A coherent set with a policy, released together. Lesson: a FAMILY RELEASE is a manifest of mutually compatible pins that a consumer vendors as a set.
For us: a SET (a versioned manifest of compatible pins, vendored as one) in the hub's registry; an incubator tier (the first consumer, marked); the battery as the gate to a new repository.

## A labelled sample to calibrate against (the owner corrects the labels; ground truth is the owner's judgment)
| case | label |
|---|---|
| exact rationals written three times | use core (`Rat`) |
| ten hand-written insertion sorts | use core (`List.mergeSort`) |
| a civil date type in a product's units | use core (`Std.Time`) unless a gap is shown |
| the scoreboard, born in lung | new library (extracted: done) |
| a deterministic random stream | new library |
| forecast verification | new library |
| a typed decision-model layer | new library |
| the decision library's calibration module | extend the forecast library (it owns calibration), or depend on it |
| exact probabilities and discrete distributions (four consumers) | new library, ONE (probability), not two |
| the product's position, actions, margin, policy, shocks | specific |
| the product's guardrail patterns (consent, human approval, audit) | specific until a second product needs them |
| a module called `Utils` | refused (D1) |
The sample grows with every real decision; the truth table's thresholds are chosen from it, as every judge's are.

## Order of work
1. The study of other ecosystems and the hub guideline `library-design` (a public guideline; the earlier `code-placement` is its first part). 2. The battery as a MODULE of `vbm-decision` (it is a weighted combination of typed answers: extend the existing library, as the battery itself says), then run in SHADOW beside the owner's calls. 3. The consolidation of the three new libraries and the product's numerics (one probability library; calibration owned once), after the current waves land. 4. The family set (a manifest) in the hub registry.

## Not decided here
The weights and thresholds (the owner's, calibrated on the sample); whether the family set is a file of the registry or a repository of its own; the retirement period.

**Note (2026-11-23):** The `vbm-*` family libraries moved into the family repository `witt3rd/vbm` under `lib/<name>/` with signed tags `<name>/vX.Y.Z` (and `.land/pins.lock` seven-field lines via `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`); the old per-library repositories are archived (read-only).
