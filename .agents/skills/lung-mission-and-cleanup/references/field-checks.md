# Field checks for product audits

Based on the Co-opt captain's report (assessment `b083103`, source `f9fa910`, Lung `fb5968b7`). These lessons are not an independent reproduction or a production finding.

## Before discovery

Prepare a standalone packet for a fresh reviewer: purpose and authority, dated promises with source locators and qualifications, constraints, authorized interviews and incidents, affected people, disputed facts, omissions and questions. Strip implementation names, feature inventories, prior objectives, verdicts and proposed solutions. Keep a restricted source key for reconciliation. Record preparer, reviewer, packet revision and prior exposure. A caretaker cannot unsee the implementation; report separated passes honestly.

## Before reporting acceptance

For each check record **not authorized**, **not attempted**, **attempted but unavailable**, **observed and failed**, or **observed and passed**, with revision and boundary. Never seek live access just to complete an audit. Separate an observed result from a disputed interpretation: if an unknown fact passes a decision, record that result and ask whether explicit clearance is required. Do not silently decide policy.

Put a failed-case register above the scorecard, including when a story is Partial. Report material restrictions in the brief. A required failed case precludes Satisfied. Scope any withholding recommendation to the affected claim, not every feature. Keep suspected analogues separate until exercised.

| Case / story | Input varied and control | Expected vs observed | Consequence | Permitted reliance / authority | Evidence, owner, retest |
|---|---|---|---|---|---|
| Illustrative F1 / S02 | Missing ID vs known ID | Explicit absence vs different record | Wrong decision subject | Recommend withholding identity assurance | Local fixture; retest missing and withdrawn IDs |

Retain original failures when superseded. Link the correction and fresh positive and negative controls through the actual reader before lifting the restriction.

For formal claims record separately: declaration located; statement inspected; build or replay succeeded; axiom dependencies inspected; assumptions matched to authoritative requirement; actual consumer invokes that decision without a conflicting fallback; warranted result observed by the beneficiary. Give each its own locator and check status. A build is not an exercise of the decision. Vary unknown, explicit negative and affirmative inputs while holding other evidence fixed.

## Recount and delivery

Derive objective and overall totals from individual rows, not prose. For new records use the [recount helper](../scripts/recount.awk) with the format below; adapt to existing formats rather than rewriting a product record to fit. Compare output to published counts before landing. It checks literal ID coverage, not substantive support or table semantics.

```sh
awk -F'|' -f "$skill/scripts/recount.awk" USER_STORIES.md docs/product-reconciliation.md
```

Story rows start `| S01 | O1 | Partial | …`; reconciliation rows start `| S01 | …` (repeat for each obligation; list each ID explicitly, never ranges). Reserve these first-column IDs for those tables.

Record separately: repository landing, inclusion in the intended delivery surface, and owner access. Where an application is the agreed reader, exercise navigation to all three records from its normal entry point, check title and revision, links, missing IDs and denied access. Root Markdown and `docs/` may have different discovery rules. If unavailable, supply repository permalinks and report the delivery gap; do not change the application under an audit commission.
