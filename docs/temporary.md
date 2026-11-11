# Temporary patches (decision 0035)

Each entry: what it is, why it exists, what replaces it, and the step that deletes it. An entry with no
replacement is a defect. Reviewers read this list.

| patch | why | replaced by | deleted when |
|---|---|---|---|
| frontier class parked (`classes_parked` in host.json) | it ran uncached and cost ~18x too much | prompt cache breakpoints (landed 5d706ce; un-park after the first cached frontier run is measured) | the key is removed after that run |
| `usd_cap` 10 in host.json | the old fixed limit killed productive runs | money enforcement: allowance, judge, fuse (decision 0032, item 3ad58e) | the money step lands |
| `LUNG_BUDGET` units | the old per-run budget | the same money step | the same |
| per-host `prep` commands for vbm-* repos | a nested dependency layout broke clean builds | a vendored, offline closure (family design M1) | M1 succeeds |
| `review_enforce` flag and the reviewer seams in `pool/claim` | the hook placement was wrong (0035) | the orchestrator runs reviewers | the orchestrator lands |
| `pool/claim`, `scripts/task` as logic-bearing scripts | they predate the rule | the dispatcher and the orchestrator | M4 and M5 |
