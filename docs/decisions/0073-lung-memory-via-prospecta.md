# 0073: Lung memory via Prospecta

Status: decided (owner, via firstmate, 2026-11). Builds on 0028 (identity is a name for a memory) and 0007 §11 (everything outside the core is a port); implements it with the slices named below.

## Decisions

1. **The provider is Prospecta's own HTTP service, extended** (a bank per request, a retain endpoint, each record reporting its bank). One tailnet service, no new sidecar. **Prospecta stays on roger for all memory services until the personal fleet moves to Supabase**; then only `DATABASE_URL` and the bind change. Lung reaches it by host-profile data (`memory_url`, `memory_token_env` by NAME, `memory_timeout_ms`; no default of ours).
2. **Banks are three scopes attached per run**: class (`lung-class-<profile>`), domain (`lung-domain-<project>`) and identity. Recall is one lookup per attached bank, in parallel, merged by the provider's score; **no compound bank**, and no judgement of ours in the ranking. Identity banks of Cookie, Augur and Forge are untouched.
3. **What is retained**: the brief, the typed outcome and the report, never raw tool output or reasoning, with the idempotent key `lung:<run_id>:<outcome|brief|report>` (a resend after a crash writes once).
4. **Zero data retention (ZDR) is a typed per-deployment parameter** (`memory_zdr`), not a constant. Personal work may not need it; Microsoft and Loamis work does. Where required, verify the provider's model endpoints before a live slice; a provider that does not attest it is rejected (MemoryWire has the rule).
5. **The writer-class model is `deepseek/deepseek-v4.1-flash-1017`** (gemini is out).
6. **Money**: Prospecta's cost is recorded separately as typed numbers (per recall, per retain), not counted against the run's fuse at first.
7. **Default OFF behind `LUNG_MEMORY=1`.** Off is today's request bytes and journal. **Nothing is turned on for Cookie, Augur or Forge until the owner has seen a first live run.**
8. **The named re-bank** (scoreboard floors only move toward better; this was allowed once, for vbm-memory and `Lung.Memory`). The true numbers, from git history:
   - slice 2 (`66e78f1`): +3,008 B of initialisers in the exe floors of six binaries (lung-agent 82451496 to 82454504; the rest in the commit);
   - slice 5 (`f47a385`): exe-floor re-bank of the same kind, six floors up by 320 to 3,072 B (lung-agent 82454504 to 82457576);
   - slice 7 (`f7424cb`): lung-agent only, +1,131 unspecified mass (all handler; 62,994 to 64,125) and +51,584 B exe (82,457,576 to 82,509,160).
   **Any further re-bank needs the owner's word.**

## What is spec-proved, tested, trusted

- **Proved** (`spec/`): the wire (`MemoryWire`: round trips, a decoder that fails closed, scope check, quote fence, ZDR rule); the lifecycle (`MemoryPlan`: when to recall, block placement, journal order, `off_is_today`); the machine (`memory_cannot_prompt`: recalled text cannot start, steer or stop work); the program and switch (`MemoryWiring`, `MemoryRun`: nothing is sent to an unattached bank, `replay_never_calls`, a failed lookup is `unavailable`); the port over `vbm-memory` v0.1.0.
- **Tested, not proved**: the handler `Lung.Memory` against an in-process fake provider with four mutants (`MemoryCheck`, in `lung-check`), and the product binary at its process boundary (`scripts/test_core_recover.sh` cases E-I, a stand-in provider). No live provider, no network.
- **Trusted**: T50 (`vbm-memory`) and T51 (`Lung.Memory`: the provider reports a record's bank truthfully and tells the truth about retention) in `docs/trust-ledger.md`; the memory deadline in `docs/limits.md`.

## State

Landed: slices 1, 2, 4, 5, 6, 7 (recall behind the switch). Left: the first live run, retain wiring (slice 8), the tools (9), host profile keys and a capped trial (10), the class and domain banks, and the service side on the janus-runtime side (PRs 100 and 101).
