## Evidence is a profile, not a ladder

For each consequential claim mark each relevant kind **required or not applicable (why)**, then **supported, contradicted or unknown**, with locator, revision, environment, assumptions and reviewer independence. Keep the story verdict and engineering diagnosis separate. Never total the marks.

| Kind | Question answered |
|---|---|
| Intent | Who authorized the obligation and its scope? |
| Specification | Does the representation preserve the claim and distinctions? |
| Proof | What property follows under which assumptions? |
| Implementation | What executable behavior exists? |
| Integration | Does the intended consumer invoke it with the right inputs? |
| Deployment | Which assessed build and configuration are running? |
| Observation | What actually happened at the relevant boundary? |
| Independent validation | What separate reference or reviewer checked the result, without sharing the same error source? |
| Beneficiary acceptance | Did a representative person accomplish the intended task? |

For a label, a representative usability observation may suffice. For money, identity, privacy, authority or irreversible effects, trace the [conclusion](correspondence.md). Where required, invoke `lean4-spec-auditor` and `vbm-system-auditor` from the approved review environment; record whether either actually ran. Missing required review blocks approval. A reference to a skill is not a review.
