# Changes

## 0.11.0

- Reject missing and extra review answers before push or repair. Strengthen `push_origin` and add three conformance scenarios.
- Add `Council.receive` and `Council.push_iff` for distinct, non-author reviewers bound to the expected roles, task, base, policy, round and validated candidate. Applications must select the roster, authenticate identities and use this interface. Raw events do not establish provenance; an empty roster still skips review.
- Use the shared sibling `vbm-work` and Lean 4.37.0 modules.
