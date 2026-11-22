# Modular factoring, study 2 of 3 (part 4: clusters K11 to K41): placement and target architecture

Scope: **only** clusters 11 to 41 of `docs/studies/modular-factoring/inventory.json` (`K11`–`K31`, `HUB`, `land-ledger`, and the eight vendored `vbm-*` clusters `vbm-context` through `vbm-work`: 31 clusters, 120 modules, 20,380 lines). Placement of `K01`–`K10` is in parts 1–3; the synthesis is left to the last part.

**Source state and unread external inputs.**
- `docs/plan/70-components.md` does not exist in this checkout.
- `gh` is unauthenticated in this sandbox and outbound HTTPS to `api.github.com` is blocked (`curl` exit 7), so `witt3rd/vbm/contents/guidelines/{library-design,code-placement,factor-for-disjointness}.md` and `witt3rd/vbm/contents/registry` could not be fetched directly.
- All local evidence was read: `AGENTS.md`, `docs/decisions/0058-vbm-scoreboard.md`, `0062-core-first-general-then-specific.md`, `0063-cohesive-family-and-the-placement-battery.md`, `0067-disjoint-by-design.md`, `docs/studies/modular-factoring/{README.md,inventory.json}`, the `vendor/*/README.md` and `Vbm*/*.lean` headers, and the headers of every module in `K11`–`K31` and `HUB`.

**Owner's structural frame (2026-11-22).**
- The `vbm-*` libraries live as directories `lib/<name>/` in one public hub repository (`witt3rd/vbm`), each validated as its own area (overlap = declared in-repo dependency).
- Products (`lung` and the owner's others) stay separate private repositories; `vbm-land` stays its own repository.
- A "new library" means a new `lib/<name>/` directory in the hub (not a new repo); extending an existing library means adding to its `lib/<name>/` directory in the hub.
- Nothing is added without deleting something; tests exist only at process boundaries, never for proved decisions.

---

## 1. Placement table (clusters K11 to K41)

Verdict vocabulary:
- `exists-and-duplicated`: already exists in a `vbm-*` library (or Lean core / `Std`); delete the lung duplicate.
- `upstream`: general, fits an existing `lib/<name>/` directory in the hub without breaking its one-sentence purpose; move to that library and delete from lung.
- `new library lib/<name>`: general, fits no existing library's one-sentence purpose, has a second consumer (or mark `incubating` until one exists).
- `private`: specific to lung's host profile, CLI wiring, binaries, or product glue.
- `vendored`: already a `vbm-*` / `land-ledger` cluster in `inventory.json` (included for completeness across all 31 clusters).

| Cluster | Modules | Verdict | Evidence & 3-question justification (core / family / private) |
|---|---|---|---|
| **K11** (7 mods, 908L) | `LungSpec.ShellGlob`, `LungSpec.JailProtect`, `LungSpec.ProtectedPlan`, `Lung.ProtectedMain`, `Lung.ProtectedExe`, `Lung.ShellGlobCheck`, `Lung.JailProtectCheck` | **split: `upstream` (`lib/vbm-land` or `vbm-land` repo) + `private` (thin binary)** | **(a)** Core has no POSIX `case` glob matcher (`ShellGlob`). **(b)** `ShellGlob` + `JailProtect` compute a repository's read-only path list from `scripts/protected-paths.txt`, `land.conf`, and `*.pub`/`*.signers`—that is `vbm-land`'s own protected-set contract (replaced `scripts/protected-jail.sh`, decision 0043). Moving `ShellGlob` + `JailProtect` to `vbm-land` (or `lib/land` if `vbm-land` consumes it) removes lung's copy; `ShellGlobCheck` and `JailProtectCheck` are process-boundary differential tests against `bash` and `git` and stay as boundary checks beside the binary. **(c)** `ProtectedPlan`, `ProtectedMain`, `ProtectedExe` are lung's `lung-protected` CLI wrapper (private until `vbm-land` ships the binary directly). **Delete from lung:** `LungSpec.ShellGlob`, `LungSpec.JailProtect` once `vbm-land` provides them. |
| **K12** (2 mods, 294L) | `LungSpec.JournalOpen`, `LungSpec.JnlRead` | **exists-and-duplicated** | **(a)** Not in core. **(b)** `vbm-journal` (`VbmJournal.Driver`, `Sig`, `Json`, `Basic`) already specifies and proves journal opening, hash-chain verification, signature verification, and error messages; `Lung.Jnl` already uses `VbmJournal.driveSigned`. `JournalOpen` (unwired) and `JnlRead` (only imported by `Lung.Jnl` and `JournalOpenCheck`) duplicate `VbmJournal`'s state/refusal logic, except `lockPath` (`flock` path) and `LUNG_REQUIRE_SIG` env name. **(c)** Keep only the 2-line env/lock-path binding in `Lung.Jnl`; **delete** `LungSpec.JournalOpen`, `LungSpec.JnlRead`, and `Lung.JournalOpenCheck` (which tests proved/legacy chain wording). |
| **K13** (1 mod, 5L) | `Lung.Basic` | **private** (or **delete**) | **(a)** N/A. **(b)** 5-line smoke target importing the `LungSpec` umbrella to prove `LungSpec.Placeholder`. Not general. **(c)** Private build smoke; **candidate for deletion** once `lake build` and `LungSpec` umbrella removal (decision 0067) land. |
| **K14** (1 mod, 35L) | `Lung.Sign` | **private** | **(a)** Not in core. **(b)** Only `keyPath` (`LUNG_HOME`/`HOME/.lung/journal.key`) and `loadKey` (mode 0600 random hex key); signing/MAC/verdict are already in `VbmJournal.Sig`. **(c)** Private host filesystem/env binding for `Lung.Jnl`. |
| **K15** (1 mod, 563L) | `LungSpec.Deployment` | **split: `upstream` (`lib/vbm-work` or `lib/vbm-host`) / `incubating` + `private` (port list)** | **(a)** Core has `Lean.Data.Json`, not port/adapter/secret-ref validation. **(b)** Typed port-to-adapter bindings with `secretRef` validation (`validate_no_plain_secret`, `validate_complete_ports`) are general to any multi-adapter `vbm-*` product (e.g., Loamis / cloud console, decision 0056). However, `Port` enumerates lung's 14 specific ports (`queue`, `eventSink`, `gateway`, `signer`, etc.). Factoring `Deployment` over a generic `[DecidableEq Port]` parameter belongs in the family (e.g. `lib/vbm-work` or a new `lib/vbm-deploy` once a second product binds it; **incubating** until then). **(c)** Lung's concrete 14-port enum stays private. |
| **K16** (1 mod, 155L) | `LungSpec.JournalSig` | **exists-and-duplicated** | **(a)** Not in core. **(b)** `VbmJournal.Sig` (`vendor/vbm-journal/VbmJournal/Sig.lean`) explicitly cites `LungSpec.JournalSig` and implements the exact same `macInput`, `Verdict` (`unsigned` / `signed index unsignedTail`), `macMsg`, `cutMsg`, `rewrittenMsg`, and fail-closed verification, with proofs in `VbmJournalProofs.Sig`. **(c)** Nothing private here; **delete** `LungSpec.JournalSig` and `Lung.SignCheck` (differential test against old `Lung.Sign.verify`). |
| **K17** (1 mod, 257L) | `LungSpec.Lander` | **exists-and-duplicated** (`vbm-land` / `vbm-orchestrator`) | **(a)** Not in core. **(b)** Pure `step : State → Event → State × Action` for single-writer landing (`never_two_writers`, `never_land_onto_red`, `delta_empty_fast_forward_sound`) is general to any repository using `vbm-land` (it is the spec of `vbm-land` itself, and `Lung.LanderCheck` replays `land.decisions.jsonl`). **(c)** Nothing lung-specific. Move/upstream into `vbm-land` (or `lib/vbm-orchestrator` if `vbm-land` does not carry Lean specs) and **delete** `LungSpec.Lander` from lung. |
| **K18** (1 mod, 259L) | `LungSpec.Lanes` | **upstream (`lib/vbm-dispatcher`)** | **(a)** Core has `Nat` arithmetic. **(b)** Reserved-capacity lane admission (`Lane`, `Host`, `free`, `admits`) is pure host-capacity scheduling with zero host/vendor/work names (decision 0057). `vbm-dispatcher` already owns host headroom, capacity, and admission (`VbmDispatcher.Pool`); adding `Lanes` to `lib/vbm-dispatcher` keeps its one-sentence purpose intact. **(c)** Concrete lane names/numbers are data in host profiles. **Delete** `LungSpec.Lanes` from lung once upstreamed. |
| **K19** (1 mod, 124L) | `LungSpec.Ledger` | **private** | **(a)** Uses `LandLedger`. **(b)** Maps lung's own `docs/rung-fleet-props.md` and `LungSpec.*` theorems to `Land.Ledger.Obligation`. **(c)** Strictly private product proof ledger. (Note: imports `LungSpec` umbrella—factor to import only the cited spec modules to avoid aggregate overlap.) |
| **K20** (1 mod, 43L) | `LungSpec.LogFile` | **exists-and-duplicated** | **(a)** Uses `String.splitOn`. **(b)** Complete-line splitting and torn-tail detection (`completeLines`, `tornBytes`, `tornAt`) are already proved in `VbmJournal.Basic` / `VbmJournal.Scan` (`Params.jsonl`). `LungSpec.LogFile` is only used by `Lung.Jnl` and `Lung.InterpPlanCheck`. **(c)** **Delete** `LungSpec.LogFile` and wire `Lung.Jnl` directly to `VbmJournal`'s torn-tail handling. |
| **K21** (1 mod, 125L) | `LungSpec.Mandate` | **upstream (`lib/vbm-work` or `lib/vbm-dispatcher`)** (or **retire**) | **(a)** Not in core. **(b)** Append-only parent-to-child budget grant ledger (`Grant`, `granted`, subtree budget invariant) is generic over `ActorId` and `Nat` (standing design since 2026-11-03, unwired). If kept, it belongs in `lib/vbm-work` (task/budget vocabulary) or `lib/vbm-dispatcher` (admission/budget); **retire/delete** if superseded by `Charter` + `Spend`. |
| **K22** (1 mod, 568L) | `LungSpec.Parallel` | **new library `lib/vbm-schedule`** (or **`upstream` `lib/vbm-dispatcher`**) | **(a)** Not in core. **(b)** Pure makespan lower bounds (`makespan_ge_criticalPath`, `makespan_ge_work_div`, `chain_binds`, `parallel_binds`) over generic `Task` (`id`, `p`, `deps`) and `m` machines. Zero product vocabulary. Together with `K26` (`RiskOrder`) and `K27` (`Schedule`), forms a cohesive scheduling-theory cluster. Can live in `lib/vbm-schedule` (second consumer: any project planner / Loamis) or extend `lib/vbm-dispatcher` if dispatcher owns multi-machine scheduling. Prefer `lib/vbm-schedule` (incubate until second consumer if `vbm-dispatcher` stays single-host). **Delete** from lung on extraction. |
| **K23** (1 mod, 59L) | `LungSpec.ReasoningTier` | **private** (or **upstream `lib/vbm-journal`** if tiered archive is shared) | **(a)** Not in core. **(b)** Encodes lung's specific lifecycle policy: newest 100 runs hot, 30-day stranger / 180-day owner cold-to-expired horizon (decision 0021). Generic tier enum (`hot`/`cold`/`expired`) is trivial; the 100/30/180 policy is lung's retention policy. **(c)** Keep in lung as product policy (or parameterise thresholds if another agent product adopts tiered reasoning logs). |
| **K24** (1 mod, 53L) | `LungSpec.Redact` | **upstream (`lib/vbm-context` or `lib/vbm-memory`)** | **(a)** `List.map` is in core, but the proved redaction contract (`redact_length`, `redact_clean`, `redact_idempotent`, `redact_nonsecret`) is a reusable spec. **(b)** Decision 0023 §5 explicitly notes: *"The generic core (`Redact`) is a candidate to extract to a `vbm-*` library once a second consumer exists."* `Redact` is 53 lines, generic over `{α : Type}`, and `vbm-context` (context admission/elision) or `vbm-journal` (safe logging) are immediate consumers. Extending `lib/vbm-context` avoids creating a 53-line micro-library (decision 0063: no nano-libraries). **Delete** `LungSpec.Redact` from lung once upstreamed. |
| **K25** (1 mod, 481L) | `LungSpec.ReportedUsage` | **upstream (`lib/vbm-llm`)** | **(a)** Not in core. **(b)** Reads provider-reported token usage (`copilot_usage`, `token_details`, `total_nano_aiu`) fail-closed and checks arithmetic against its parts. `vbm-llm` already owns the LLM wire contract and `VbmLlm.Usage` (decision 0071, `VbmLlm/README.md`: "The cost a provider reports for a call is read as the provider wrote it"). Putting `ReportedUsage` in `lib/vbm-llm` consolidates all provider wire adapters in one place. **(c)** Nothing lung-specific. **Delete** `LungSpec.ReportedUsage` from lung once upstreamed. |
| **K26** (1 mod, 340L) | `LungSpec.RiskOrder` | **new library `lib/vbm-schedule`** (with `K22`, `K27`) | **(a)** Uses `SortCore` (`List.mergeSort`). **(b)** Pure series-system hurdle ordering (`c_i / q_i`, permille naturals, exchange argument) with zero lung vocabulary. Same theory family as `Schedule` (`K27`) and `Parallel` (`K22`). **Delete** from lung on extraction. |
| **K27** (1 mod, 235L) | `LungSpec.Schedule` | **new library `lib/vbm-schedule`** (with `K22`, `K26`) | **(a)** Uses `SortCore` (`List.mergeSort`). **(b)** Pure Smith's rule (`w / p` exchange argument, `smith_optimal`, `smith_unique_cost`) with zero lung vocabulary. Same theory family as `RiskOrder` (`K26`) and `Parallel` (`K22`). **Delete** from lung on extraction. |
| **K28** (1 mod, 824L) | `LungSpec.ScoreboardFormat` | **upstream (`lib/vbm-scoreboard`)** | **(a)** Not in core. **(b)** Decision 0058 explicitly created `vbm-scoreboard` for this (`LungSpec.Scoreboard` + `LungSpec.ScoreboardFormat`), defining the generic `"v": 1` JSONL provider, baseline, and history wire formats with round-trip proofs. **(c)** Only `fromLegacy` (reading `scripts/scoreboard-baseline.txt`) is a lung migration helper; keep `fromLegacy` in lung (or delete after migration) and move the format spec to `lib/vbm-scoreboard`. **Delete** `LungSpec.ScoreboardFormat` from lung. |
| **K29** (1 mod, 425L) | `LungSpec.Spawn` | **upstream (`lib/vbm-dispatcher`)** | **(a)** Uses `SortCore` (`List.mergeSort`). **(b)** Pure on-demand spawner (`onReady`) and reconciler (`reconcile`) over generic `Facts` (`freeSlots`, `mayFeed`, `delivery`, `spawnKey`). Explicitly avoids importing `Wake`, `Lanes`, `Pace`, `Tenant` and names no provider/host/tenant. Fits `lib/vbm-dispatcher`'s purpose (choosing and supervising work on a host). **Delete** from lung once upstreamed. |
| **K30** (1 mod, 200L) | `LungSpec.Tenant` | **upstream (`lib/vbm-memory` or `lib/vbm-work`)** | **(a)** Not in core. **(b)** Pure directional cross-tenant trust policy (`read`/`send` edges, no cross-tenant `write`, `attachOk` on scopes, `eventTenant` stamp). Zero lung vocabulary; `attachOk` directly constrains `vbm-memory` scope attachment and multi-tenant console/fleet products (decision 0055/0056). Extending `lib/vbm-memory` (or `lib/vbm-work` if shared across work items and scopes) avoids a 200-line micro-library. **Delete** from lung once upstreamed. |
| **K31** (1 mod, 365L) | `LungSpec.TickEvent` | **upstream (`lib/vbm-dispatcher`)** | **(a)** Not in core. **(b)** Directly wraps `VbmDispatcher.Pool.ready` (`Guards`, `failing_nil_iff`, `Counts`, `TickEvent.toJson`/`ofJson` round trip). Every field (`Params`, `Quals`, `Local`, `TickResult`) is `VbmDispatcher`'s own vocabulary. Putting `TickEvent` in `lib/vbm-dispatcher` eliminates cross-repo drift between `Pool.ready` and its telemetry event. **Delete** from lung once upstreamed. |
| **HUB** (18 mods, 5,934L) | See §1.1 below | **split** (mostly `upstream` / `exists-and-duplicated` / `private`) | Decomposed per module below: `HUB` is an artifact of 18 high-fan-in modules removed before Louvain clustering, not a cohesive unit. |
| **land-ledger** (1 mod, 33L) | `LandLedger` | **vendored** (`.land/tool/lean`) | Already external tool library (`vbm-land`). |
| **vbm-context** (4 mods, 207L) | `VbmContext.{Budget,Elide,Excerpt,State}` | **vendored** (`lib/vbm-context`) | Already a `vbm-*` library in the hub. |
| **vbm-dispatcher** (7 mods, 1,379L) | `VbmDispatcher{,.Model,.Pool,.Run,.Tick,.Vectors,Wire}` | **vendored** (`lib/vbm-dispatcher`) | Already a `vbm-*` library in the hub. |
| **vbm-journal** (20 mods, 2,489L) | `VbmJournal.*`, `VbmJournalProofs.*` | **vendored** (`lib/vbm-journal`) | Already a `vbm-*` library in the hub. |
| **vbm-json** (8 mods, 1,175L) | `LeanJson.*` | **vendored** (`lib/vbm-json`) | Already a `vbm-*` library in the hub. |
| **vbm-llm** (13 mods, 1,457L) | `VbmLlm.*` | **vendored** (`lib/vbm-llm`) | Already a `vbm-*` library in the hub. |
| **vbm-memory** (9 mods, 412L) | `VbmMemory.*`, `VbmMemoryProofs.*` | **vendored** (`lib/vbm-memory`) | Already a `vbm-*` library in the hub. |
| **vbm-orchestrator** (6 mods, 558L) | `VbmOrchestrator{,.Data,.Model,.Step,.Vectors,Wire}` | **vendored** (`lib/vbm-orchestrator`) | Already a `vbm-*` library in the hub. |
| **vbm-work** (6 mods, 418L) | `VbmWork.*`, `VbmWorkProofs.*` | **vendored** (`lib/vbm-work`) | Already a `vbm-*` library in the hub. |

### 1.1 Breakdown of the `HUB` cluster (18 modules, 5,934 lines)

`HUB` holds the 18 own modules with the highest direct importer counts. Factoring them is the single highest-leverage step for disjointness (decision 0067).

| Module | Lines | Importers | Verdict | Reasoning |
|---|---|---|---|---|
| `LungSpec.SortCore` | 282 | 12 | **new library `lib/vbm-sort`** (or **upstream `Init` wrapper**; currently `incubating: candidate vbm-sort-core`) | Proved adapter over core `List.mergeSort`. Decision 0062 noted a second repo using it triggers extraction; `K26`, `K27`, `K29` all depend on it. |
| `LungSpec.JsonRead` | 58 | 20 | **upstream (`lib/vbm-json`)** | Generic lenient/required JSON object field readers (`jstr`, `jnat`, `jreq`). Used by 20 modules across the codebase; fits `lib/vbm-json` (or `VbmLlm.Wire` if strict vs lenient stays separated). |
| `LungSpec.Judge` | 99 | 7 | **exists-and-duplicated / upstream (`lib/vbm-decision`)** | `Tri`, `Thresholds` (permille), `Judgment`, `decide1`/`decide2` fail-closed truth tables (decision 0026). `vbm-decision` already exists in the hub (decision 0063); move `Judge` there and delete lung's copy. |
| `LungSpec.JudgeRun` | 654 | 8 | **upstream (`lib/vbm-decision`)** (pure call/reply contract) + **private** (lung wiring) | Pure request/reply wire contract for calling a decision model. General to any product using `vbm-decision` + `vbm-llm`. |
| `LungSpec.Outcome` | 791 | 13 | **split: `upstream` (`lib/vbm-work`) + `private` (codec/path guard)** | Already imports `VbmWork` and `VbmWorkProofs.Outcome`; the remaining generic `Kind` / `parse` / `valid` pieces belong in `lib/vbm-work` (decision 0037), leaving only lung's `Codec`/`Stored` adapter. |
| `LungSpec.Policy` | 340 | 17 | **split: `upstream` (`lib/vbm-llm`, `lib/vbm-context`) + `private`** | Mixes 5 concerns (17 importers!): call breaker (`allow`), cost weighting, context/excerpt limits, model precedence, credential redaction. Split by consumer: call breaker + cost weighting → `lib/vbm-llm` (or `lib/vbm-budget` if K08 creates one); redaction → `lib/vbm-context` (with `K24`); lung env/role precedence → `private`. |
| `LungSpec.WorkItem` | 343 | 11 | **upstream (`lib/vbm-work`)** | Pure parent-child work-item lifecycle (`WStatus`, terminal absorption). Standing design (2026-11-03); belongs in `lib/vbm-work` or retire if `VbmWork.Task` supersedes it. |
| `LungSpec.Codec` | 233 | 10 | **private** | Journal event codec for lung's own `LungSpec.System` / `Entry` alphabet. |
| `LungSpec.Actor` | 383 | 15 | **private** (lung agent core types) | `ActorId`, `Topology`, routing types for lung's agent runtime. |
| `LungSpec.System` | 198 | 7 | **private** | Lung's single-agent `Profile`, `LogPort`, `Event`/`Effect` alphabets (decision 0007). |
| `LungSpec.Stored` | 345 | 9 | **private** (or **upstream `lib/vbm-context`**) | How lung's tool turns are stored and shown to the model; depends on `Actor` and `JsonRead`. Keep private unless `vbm-context` absorbs tool-turn storage. |
| `LungSpec.RoleGuard` | 193 | 7 | **private** | Lung's `lung-agent` depth rule and role/profile guard. |
| `LungSpec.Records` | 290 | 7 | **private** | Lung's steward task table (`Rec`) and authority files. |
| `LungSpec.SessionRound` | 849 | 7 | **private** | Lung's single-session round driver, wake, and continuation. |
| `LungSpec.WorkRun` | 488 | 8 | **private** | Pure decisions of `lung-work` (`WorkMain`: route, lander cmd, worktree layout, PATH). |
| `Lung.Jnl` | 269 | 9 | **private** (thin adapter over `VbmJournal`) | Binds `VbmJournal.driveSigned` to `Params.jsonl "lung-journal-v1"` and `Lung.Sign`. |
| `Lung.Http` | 36 | 9 | **private** (substrate binding) | `@[extern]` binding to `substrate/http.c`. (Could become `lib/vbm-http` if another Lean binary needs TLS HTTP/1.1, but currently 36L substrate glue.) |
| `Lung.Env` | 83 | 6 | **private** (composition root) | Wires all `Lung.*` I/O ports together for `lung-agent`. |

---

## 2. Target architecture (for the K11–K41 scope; to be merged with K01–K10 in synthesis)

### 2.1 Hub libraries (`witt3rd/vbm/lib/<name>/`) receiving code from K11–K41

1. **`lib/vbm-json`** *(existing)*: owns RFC 8259 parser/printer + generic lenient/required object field readers (`JsonRead` from `HUB`).
2. **`lib/vbm-sort`** *(new, or `incubating` until second repo)*: owns `SortCore` proved adapter over Lean core `List.mergeSort`.
3. **`lib/vbm-context`** *(existing)*: owns typed agent state, elision, excerpting + generic list redaction (`Redact` from `K24`).
4. **`lib/vbm-llm`** *(existing)*: owns LLM wire contracts, stream folds, usage arithmetic + provider-reported usage (`ReportedUsage` from `K25`).
5. **`lib/vbm-journal`** *(existing)*: owns hash-chained, signed JSONL journal and torn-tail recovery (absorbs/deletes `K12`, `K16`, `K20`).
6. **`lib/vbm-memory`** *(existing)*: owns scoped append-only memory, recall, supersession + cross-tenant trust/scope attachment (`Tenant` from `K30`).
7. **`lib/vbm-work`** *(existing)*: owns shared work vocabulary (`Outcome`, `Review`, `Task`), absorbing remaining generic `Outcome` (`HUB`) and `WorkItem` (`HUB`) / `Mandate` (`K21`, if not retired).
8. **`lib/vbm-decision`** *(existing)*: owns typed decision-model truth tables (`Judge`, `JudgeRun` from `HUB`).
9. **`lib/vbm-dispatcher`** *(existing)*: owns host headroom, claim/lease/supervision, plus `Lanes` (`K18`), `Spawn` (`K29`), and `TickEvent` (`K31`).
10. **`lib/vbm-orchestrator`** *(existing)*: owns single-task cycle (`VbmOrchestrator`).
11. **`lib/vbm-schedule`** *(new)*: owns pure scheduling & risk-ordering theory (`Parallel` `K22`, `RiskOrder` `K26`, `Schedule` `K27`). Second consumer: any project planner / steward (e.g. Loamis).
12. **`lib/vbm-scoreboard`** *(existing)*: owns metric floors, ratchet, history, and `"v": 1` wire formats (`ScoreboardFormat` from `K28`).
13. **`vbm-land`** *(separate repo)*: owns `ShellGlob` + `JailProtect` (`K11`) and `Lander` (`K17`), plus `LandLedger`.

### 2.2 Acyclic dependency order (from K11–K41)

```
Lean Init / Std
  ├── lib/vbm-simd ──► lib/vbm-json ──► lib/vbm-llm
  ├── lib/vbm-sort ──► lib/vbm-schedule, lib/vbm-scoreboard, lib/vbm-dispatcher
  ├── lib/vbm-context
  ├── lib/vbm-journal
  ├── lib/vbm-memory
  ├── lib/vbm-decision (depends on vbm-llm for JudgeRun wire)
  └── lib/vbm-work ──► lib/vbm-orchestrator, lib/vbm-dispatcher
```
*(No cycles; every library depends only on lower tiers per decision 0063 §6.)*

### 2.3 What remains in lung (from K11–K41)

From the 21 small clusters (`K11`–`K31`, 28 modules) and `HUB` (18 modules), **46 own modules** were evaluated:
- **Remains private in lung (16 modules):**
  - `K11` CLI wrapper: `LungSpec.ProtectedPlan`, `Lung.ProtectedMain`, `Lung.ProtectedExe` (3) — or 0 if `vbm-land` ships `lung-protected`
  - `K11` boundary checks: `Lung.ShellGlobCheck`, `Lung.JailProtectCheck` (2) — move to `vbm-land` if `ShellGlob`/`JailProtect` move
  - `K14` host key path: `Lung.Sign` (1)
  - `K15` port enum: `LungSpec.Deployment` (port list slice; generic validator incubating/upstreamed) (1)
  - `K19` product proof ledger: `LungSpec.Ledger` (1)
  - `K23` retention policy: `LungSpec.ReasoningTier` (1)
  - `HUB` private core/glue: `LungSpec.Actor`, `LungSpec.System`, `LungSpec.Codec`, `LungSpec.Stored`, `LungSpec.RoleGuard`, `LungSpec.Records`, `LungSpec.SessionRound`, `LungSpec.WorkRun`, `Lung.Jnl`, `Lung.Http`, `Lung.Env` (11; `Policy` split)
  *(Total private from K11–K31 + HUB: ~16–20 modules, down from 46.)*

### 2.4 Deletions from lung (nothing added without deleting something)

- **Immediate duplicates (`exists-and-duplicated`, 7 modules):** `LungSpec.JournalOpen` (`K12`), `LungSpec.JnlRead` (`K12`), `Lung.JournalOpenCheck` (test of `K12` in `K02`), `LungSpec.JournalSig` (`K16`), `Lung.SignCheck` (test of `K16`), `LungSpec.LogFile` (`K20`), `LungSpec.Judge` (`HUB`).
- **Build/smoke candidate (1 module):** `Lung.Basic` (`K13`) once `LungSpec` umbrella is retired.
- **Deleted upon upstreaming to hub / `vbm-land` (14+ modules):** `LungSpec.ShellGlob`, `LungSpec.JailProtect` (`K11`), `LungSpec.Lander` (`K17`), `LungSpec.Lanes` (`K18`), `LungSpec.Mandate` (`K21`, or retire), `LungSpec.Parallel` (`K22`), `LungSpec.Redact` (`K24`), `LungSpec.ReportedUsage` (`K25`), `LungSpec.RiskOrder` (`K26`), `LungSpec.Schedule` (`K27`), `LungSpec.ScoreboardFormat` (`K28`), `LungSpec.Spawn` (`K29`), `LungSpec.Tenant` (`K30`), `LungSpec.TickEvent` (`K31`), plus `HUB` extractions (`SortCore`, `JsonRead`, `JudgeRun`, `WorkItem`, generic `Outcome`, and split slices of `Policy`).

### 2.5 Areas that result (for K11–K41)

- **Hub areas:** Each `lib/<name>/` directory (`vbm-json`, `vbm-sort`, `vbm-context`, `vbm-llm`, `vbm-journal`, `vbm-memory`, `vbm-work`, `vbm-decision`, `vbm-dispatcher`, `vbm-orchestrator`, `vbm-schedule`, `vbm-scoreboard`) is its own area in `witt3rd/vbm`. Overlap is strictly the declared dependency edges in §2.2.
- **Lung remaining areas (within K11–K41):**
  1. **Agent Core & Policy** (`Actor`, `System`, `Codec`, `Stored`, `RoleGuard`, `SessionRound`, private `Policy`, `ReasoningTier`)
  2. **Host / Jnl / Substrate Binding** (`Sign`, `Jnl`, `Http`, `Env`)
  3. **Product Proof Ledger** (`Ledger` — must drop `import LungSpec` umbrella and import only cited modules)
  4. **Work & Fleet Glue** (`WorkRun`, `Records`, `Deployment` port enum)

---

## 3. Open questions for the owner

1. **`vbm-land` vs `lib/vbm-land`:** `K11` (`ShellGlob`, `JailProtect`) and `K17` (`Lander`) belong to `vbm-land`, which stays its own repository. Should `vbm-land` host those Lean specs directly (as it already hosts `LandLedger`), or should `vbm-land` depend on a hub area?
2. **`K21` (`Mandate`) and `HUB` (`WorkItem`):** Both are unwired standing designs from 2026-11-03. Upstream to `lib/vbm-work` or retire/delete as superseded by `Charter` + `VbmWork.Task`?
3. **`K22`/`K26`/`K27` (`vbm-schedule`):** Create `lib/vbm-schedule` in the hub now, or incubate inside `lib/vbm-dispatcher` until a second consumer outside lung needs makespan/Smith's-rule/risk-order proofs?
4. **`SortCore` (`HUB`):** Promote to `lib/vbm-sort` now (since `lib/vbm-schedule`, `lib/vbm-scoreboard`, and `lib/vbm-dispatcher` all use it), or keep per-repo until hub `lib/` is unified?
5. **`K15` (`Deployment`):** Factor into generic `lib/vbm-deploy` (or `lib/vbm-work`) vs keep incubating in lung until a second product (e.g., Loamis) defines its port enum?
