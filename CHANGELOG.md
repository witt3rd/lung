# Changelog

## 0.1.0

Initial lung framework release surface (`0.1.0`, pre-1.0 SemVer).

### Versioning & Compatibility Rules
- Before `1.0.0`, any consumer-visible change to the surface below is a minor bump (`0.X.0`) with a changelog entry; internal fixes that preserve the consumer-visible surface are patch bumps (`0.X.Y`).
- Queue schema compatibility uses `[min, max]` `schema_version` (`lung.meta`, `lung.schema_version()`) with two-release expand-and-contract overlap.

### Consumer-Visible Surface Baseline
- **Binaries (CLI verbs & exit codes):** `lung-agent`, `lung-serve`, `lung-work`, `lung-dispatch`, `lung-queue`, `lung-orchestrate`, `lung-protected`.
- **Host profile keys (`host.json`):** absent-means-off switch idiom for optional capabilities.
- **Environment variables:** `LUNG_*` configuration and control-plane knobs.
- **Pool SQL & item schema (`pool/sql/lung.sql`):** `lung.send`, `lung.claim`, `lung.renew`, `lung.finish`, `lung.snapshot`, `lung.outcomes`, `lung.meta` (`schema_version = 1`), `lung.schema_version()`, and queue item JSON keys.
- **Typed outcome alphabet (`vbm-work`):** `done`, `done_with_assumptions`, `blocked`, and `needs_clarification` with their closed `Kind` vocabulary.
