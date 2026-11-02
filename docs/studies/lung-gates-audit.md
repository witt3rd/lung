# Lung's own gates, against the four questions

Source: `docs/studies/check-failure-modes.md` (Augur, from the f21z bench). The four questions: (1) what is the population,
(2) what would falsify it, (3) in what window is it proved, (4) what reading produced the numbers. Applied to lung's gates on
2026-11-02. A check that cannot fail is a label, not a gate.

| Gate | 1 Population | 2 Falsifiable? | 3 Window | 4 Reading | Finding and action |
|---|---|---|---|---|---|
| **Closure gate** (Tier 2) | Lean *definitions* reachable from `main`; **not** the executed population | Yes: a new unverified module raises the count. But the count could also fall by *merging* definitions or by *moving code into `LungSpec`* | Walks `value?`; missed `partial def` bodies until the same day (fixed) | "spec" = defined in `LungSpec`, not "proved" | **Case 1 and 5.** The count said 31% proved; by code mass (expression nodes) `lung-agent` is **9% proved** (21.9k vs 232k) and `lung-core` 24% (12.5k vs 38.6k). The gate now reports mass, ratchets mass, and lists spec definitions that no theorem statement mentions (40 of 168, 17 of 99). The C substrate (522 lines) and the Python guest (427 lines) execute outside Lean and are named as outside the counts. A negative self-test (Tier 2) shows the gate fails against an empty baseline |
| **Ledger gate** (Tier 1) | The claims listed in `Ledger.lean`: 61 | Weak: a `proved` entry names theorems **by assertion**; nothing checks that those theorems state the claim | The window of a theorem (`Reach` over arbitrary events) is stated in `System.lean` | The English claim is the reading | **Case 2.** The mapping claim-to-theorem is reviewed, not checked: `proved` means "named theorems exist and are axiom-clean", not "verified". Mitigation: spec-diff review by the council; the report may not say "verified" for anything else. Added: non-vacuity witnesses (`turn_nonvacuous`: a well-formed profile exists, the initial state satisfies the invariant and is reachable) and a negative self-test (a baseline claiming 9999 proved must fail) |
| **Axiom gate** (Tier 2) | Every constant in `LungSpec` and `Lung` | Yes: adding an axiom is constructible and fails | Whole environment | `collectAxioms`, the kernel's own | Sound. Not a text grep |
| **Forbidden-construct grep** (Tier 1) | Text of `spec/` and `impl/` | Yes, but `-- tier1-allow` exempts a line, and a grep reads comments and strings | n/a | Text, not syntax | **Case 4.** A reading that can be fooled both ways. The axiom gate is the real check for `sorry`/axioms; the grep stays as a fast first pass and is not counted as a guarantee |
| **Allocation ratchet** (Tier 2) | Allocation *sites* in the C IR of the hot functions it finds | Yes (a new site raises the count; a function it cannot find fails) | C IR text, not run-time allocations | Sites, not bytes or frequency | **Case 1 and 3.** A count of sites is not a count of allocations, and it says nothing outside the named functions. It is labelled "a ratchet, not a proof" and the zero-allocation claim is not made |
| **Symbol gate** (Tier 2) | Symbols in the linked binary | Yes (a banned symbol fails) | The deny list | `nm` | Sound within the list; the list is the window |
| **Mock tests** (Tier 1) | The scripted replies the author wrote | Yes | Only the behaviours the author thought of | The mock's reply format | **Case 3.** They show the machinery works on the cases scripted; they are not evidence about a real provider (the `arguments: ""` bug was found live, not by a mock) |
| **Commit-on-main rule** | "Every change goes through a worktree" was a sentence in `AGENTS.md` | Not until now: an agent that read the rule committed to the primary clone anyway | n/a | A convention | **Case 2** (the guard agreed with itself). Now a `pre-commit` hook refuses a commit on `main`, installed by `scripts/wt`, with a Tier 1 test that shows it refusing and shows it configured |

## What changed with this audit
- Closure gate: mass reported and ratcheted; uncovered spec definitions listed; outside-Lean code named; a negative test.
- Ledger gate: a negative test; non-vacuity witnesses for the system theorem.
- Commit-on-main guard: hook, installer, test.
- Wording: "verified" is reserved for `proved` ledger entries; counts of definitions are never quoted without the mass beside them.
