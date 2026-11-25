# Binary diet, study 1 of 2: slice plan and owner decisions

Status: **superseded in part** (study only; no product code changed). Slices **A1–A4** have landed (`skeleton` is 4.45 MB with 0 `Lean.*` importers; `vendor/vbm-json` is at `v0.2.1` with `LeanJson.Compat`). Slices **W1–W7** (and the 35-importer `lung-work` count below) are **superseded by [`docs/studies/binary-diet/replan.md`](replan.md)**: the W3 pilot run hit `blocked(contradiction)` because `Lean.Json` and `LeanJson.Compat.Json` are distinct public types across module boundaries, and `lung-work` has since grown to 63 `Lean.Data.Json` importers (78 Json-graph modules). See [`replan.md`](replan.md) for the computed Json-exchange connected components, the temporary-bridge strategy, and the revised buildable slice sequence.

## 1. Pilots and executable order

Two pilots come first for different reasons:

1. **`skeleton` (import-split pilot, zero JSON work):** `Lung.Runtime` currently `import LungSpec` (the 317-module umbrella) when it only uses `LungSpec.Actor`. Replacing that one line with `import LungSpec.Actor` drops `skeleton`'s closure from 319 modules (87 `Lean.*` importers, 119.7 MB) to 4 modules (0 `Lean.*` importers, ~2.8 MB) immediately.
2. **`lung-work` (JSON-migration pilot):** Among executables that actually parse and print JSON, `lung-work` is the only one that does **not** import the `LungSpec` umbrella. Its closure is 155 modules with 35 `Lean.*` importers (32 `LungSpec.*`, 2 `Lung.*`, and `VbmOrchestratorWire`), compared to 88–115 `Lean.*` importers for the other JSON-using executables. Migrating `lung-work` exercises `LeanJson.Compat`, `VbmOrchestratorWire`, `JsonNumber` (`Permille`, `JudgeRun`, `WorkProfile`), `Std.TreeMap.Raw` (`Addressing`, `WorkItem`, `WorkSpec`), and `setObjVal!` (`OrchestrateMainRead`) end-to-end before touching the larger executables.

After `skeleton` and two small umbrella-decoupling slices (`Lung.Http` and `Lung.JudgeReportMain`), the remaining executables are ordered by their post-decoupling `Lean.*` importer count:

| Order | Executable | Current `Lean.*` importers | Post-umbrella-split `Lean.*` importers | Net new `Lean.*` modules to migrate (after prior executables) |
|---|---|---:|---:|---|
| 0 | `lung-protected` | 0 | 0 | 0 (already 2,843,576 bytes; add closure check only) |
| 1 | `skeleton` | 87 | 0 | 0 (`Lung.Runtime` import split) |
| 2 | `lung-work` (pilot) | 35 | 35 | 35 (32 `LungSpec.*`, 2 `Lung.*`, `VbmOrchestratorWire`) |
| 3 | `lung-judge-report` | 88 | 17 | 1 (`LungSpec.JudgeReport`; remaining 16 shared with `lung-work`) |
| 4 | `lung-telemetry` | 90 | 39 | ~10 (`TelemetryMigrate`, `ScoreboardFormat`, `SinkClickHouse`, `TelemetryShip`, etc.) |
| 5 | `lung-queue` | 88 | 41 | ~12 (`BlockDigest`, `Charter`, `FleetView*`, `HealthRun`, `PoolRowsRead`, `QueueCli`, `Requeue`, `PoolQueue`) |
| 6 | `lung-dispatch` | 91 | 48 | ~10 (`VbmDispatcherWire`, `Dispatch*`, `PoolChoose`, `WorkRun` callers) |
| 7 | `lung-serve` | 93 | 54 | ~2 (`ServePlan`, `ServeMain`) |
| 8 | `lung-orchestrate` | 93 | 93 | ~15 (`Journal*`, `Jnl`, `Spend*`, `Orchestrate*`, `Judge`, etc.) |
| 9 | `lung-sim` | 94 | 94 | ~12 (`Agent*`, `Copilot*`, `Llm`, `Python`, `Native`, `Sim`) |
| 10 | `lung-agent` | 101 | 101 | ~15 (`Chat*`, `Cli*`, `Memory*`, `Interp*`, `CoreMainRead`, `Env`, `Ports`, `Route`, `CoreMain`) |
| 11 | `lung-check` | 115 | 115 | ~14 (`*Check` test suites + unused `LungSpec.Ledger`) |

## 2. Slice sequence

### Phase A: Prerequisites (family libraries and umbrella decoupling)

| Slice | Change | Deletes | Verification |
|---|---|---|---|
| **A1** | `Lung.Runtime`: replace `import LungSpec` with `import LungSpec.Actor` (1 line). | Umbrella dependency from `skeleton`. | `lake build skeleton`; `stat` drops ~119.7 MB → ~2.8 MB; add `skeleton` to `LeanFreeGate`. |
| **A2** | `Lung.Http`: replace `import LungSpec` with `import LungSpec.WireError` (1 line). | Umbrella dependency from `lung-queue`, `lung-telemetry`, `lung-dispatch`, `lung-serve`. | `lake build` + `tier1.sh`; closure counts drop by ~50% in those 4 executables. |
| **A3** | `Lung.JudgeReportMain`: call `LungSpec.JudgeRead.trailOf` / `IO.FS.readFile` / `CliPlan` directly instead of `import Lung.Judge`. | `Lung.Judge` + `LungSpec` umbrella from `lung-judge-report` (88 → 17 `Lean.*` importers). | `lake build lung-judge-report` + judge-report CLI test. |
| **A4** | Bump `vendor/vbm-json` to the release containing `LeanJson.Compat` in `.land/pins.lock`. | Old `vbm-json` v0.1.0 pin. | `.land/tool/bin/land-pin verify` + `lake build`. |
| **A5** | Bump `vendor/vbm-orchestrator` (`VbmOrchestratorWire` on `LeanJson.Compat`) and `vendor/vbm-dispatcher` (`VbmDispatcherWire` on `LeanJson.Compat`). | `Lean.Data.Json` from both vendored wire modules. | `land-pin verify` + `vbm-orchestrator`/`vbm-dispatcher` vector roundtrips. |

### Phase B: `lung-work` pilot (SUPERSEDED by `docs/studies/binary-diet/replan.md`)

Each slice switches a small group of whole modules from `import Lean.Data.Json` to `import LeanJson.Compat` (removing `Std.Data.TreeMap.Raw.*` where applicable):

| Slice | Modules | Deletes |
|---|---|---|
| **W1** | Leaf codecs: `LungSpec.JsonRead`, `LungSpec.Identity`, `LungSpec.Calls`, `LungSpec.CallNumbers`, `LungSpec.Outcome`, `LungSpec.Stored`, `LungSpec.Codec`. | `Lean.Data.Json` + `Std.Data.TreeMap.Raw.Lemmas` from 7 leaf modules. |
| **W2** | Addressing & items: `LungSpec.Addressing`, `LungSpec.WorkItem`, `LungSpec.RepoUrl`, `LungSpec.ClaimPlan`. | `Lean.Data.Json` + `Std.Data.TreeMap.Raw.*` from 4 modules. |
| **W3** | Number-heavy modules: `LungSpec.Permille`, `LungSpec.JudgeWire`, `LungSpec.JudgeRun`, `LungSpec.ReviewWire`, `LungSpec.RouteRun`. | `Lean.Data.Json` + `Lean.JsonNumber` from 5 modules. |
| **W4** | Work specs & profiles: `LungSpec.WorkProfile`, `LungSpec.WorkSpec`, `LungSpec.WorkSteps`, `LungSpec.WorkRun`, `LungSpec.LaunchRoute`. | `Lean.Data.Json` + `JsonNumber`/`TreeMap` from 5 modules. |
| **W5** | End/event/telemetry specs: `LungSpec.WorkOutcome`, `LungSpec.WorkEnd`, `LungSpec.RunFailedCause`, `LungSpec.PoolEvent`, `LungSpec.TelemetryEvent`, `LungSpec.TelemetryLifecycle`, `LungSpec.Instances`, `LungSpec.WireRequest`. | `Lean.Data.Json` from 8 modules. |
| **W6** | Orchestrator & worker roots: `LungSpec.OrchestrateWorkspacePlan`, `LungSpec.OrchestrateMainRead`, `Lung.TelemetrySpool`, `Lung.WorkMain`. | Final `Lean.Data.Json` imports in `lung-work`'s closure. |
| **W7** | **Gate slice for `lung-work`:** add `lung-work` to `LeanFreeGate` (below) and run `scripts/scoreboard.sh --write` to lock the new ~3 MB `exe-bytes` floor. | `libLean.a` from `lung-work` (79.4 MB → ~3 MB). |

### Phase C: Remaining executables (same pattern)

1. **`lung-judge-report`** (1–2 slices): migrate `LungSpec.JudgeShadow` (if pulled; else already clean via `JudgeRun`), `LungSpec.JudgeReport`, and add `lung-judge-report` to `LeanFreeGate` + `scoreboard.sh --write`.
2. **`lung-telemetry`** (3–4 slices): migrate `TelemetryMigrate`, `TelemetryShip`, `ScoreboardFormat` (or split `ScoreboardFormat` if unused by telemetry), `Lung.SinkClickHouse`, `Lung.TelemetryShip`, `Lung.TelemetryMigrate`, then `LeanFreeGate` + `scoreboard.sh --write`.
3. **`lung-queue`** (4–5 slices): migrate `BlockDigest`, `Charter`, `PoolRowsRead`, `Requeue`, `QueueCli`, `BlocksProgram`, `FleetView`, `FleetViewRun`, `FleetPublish`, `HealthRun`, `QueueConn`, `Lung.PoolQueue`, then `LeanFreeGate` + `scoreboard.sh --write`.
4. **`lung-dispatch`** & **`lung-serve`** (4–5 slices): migrate `DispatchHostRead`, `DispatchTickPlan`, `DispatchRunRead`, `DispatchRunCliRead`, `DispatchRunWorld`, `ServePlan`, `ServeRun`, and `Lung.Dispatch*` / `Lung.ServeMain`, then `LeanFreeGate` + `scoreboard.sh --write`.
5. **`lung-orchestrate`** (5–6 slices): migrate `JournalOpen`, `JournalEvents`, `Spend*`, `Jnl`, `Judge`, `Orchestrate*`, then `LeanFreeGate` + `scoreboard.sh --write`.
6. **`lung-sim`** & **`lung-agent`** (8–10 slices): migrate `Agent*`, `Copilot*`, `Chat*`, `Cli*`, `Memory*`, `Interp*`, `Llm`, `Python`, `Native`, `Ports`, `Env`, `Route`, `CoreMain`, then `LeanFreeGate` + `scoreboard.sh --write`.
7. **`lung-check`** (3–4 slices): migrate the remaining `Lung.*Check` suites and `LungSpec.Ledger`, then add `lung-check` to `LeanFreeGate`.

## 3. Typed closure check (last slice per executable)

The check must read the compiled Lean environment's import graph—never `grep` over source files—mirroring `scripts/SealedReach.lean` (`importsOf` + `closure` over `env.header.moduleNames` and `env.header.moduleData[i]!.imports`):

1. Add a Lean executable/script (e.g. `scripts/LeanFreeGate.lean`, or a `--lean-free EXE_ROOT...` mode in `scripts/ClosureGate.lean`) that calls `importModules #[{ module := root }] {}` and walks `importsOf` transitively.
2. Fail with exit 1 and print the offending module path if any module `m` in the closure has `m.getRoot == `Lean` (or `m == `Lean`).
3. Add a negative self-test (`--selftest`) that runs the same check on a known `Lean`-importing module (until `lung-check` is migrated, or an offline gate module) to prove the check can fail.
4. Each executable's final slice adds its root module (`Lung.ProtectedExe`, `Lung.Skeleton`, `Lung.WorkExe`, ...) to the checked list in `scripts/tier1.sh`.

## 4. Per-slice verification

1. **Build & Tier 1:** `mise exec -- scripts/tier1.sh` passes with zero warnings.
2. **Size measurement (on the final slice of each executable):** `stat -c %s .lake/build/bin/<exe>` before and after, plus `scripts/scoreboard.sh --write` to bank the `exe-bytes` drop (expected: ~79–119 MB → ~2.8–4 MB, and 0 `libLean.a` members in `ld.lld -Wl,-Map`).
3. **Differential JSON byte test:** Before switching an executable's last slice, capture the JSON bytes produced and consumed by the old `Lean.Json` binary on its existing test corpus (`scripts/test_work.sh`, `scripts/test_cli_golden.sh`, `scripts/test_journal_sig.sh`, `pool/conformance.sh`, `scripts/test_telemetry_ship.sh`, `scripts/test_serve.sh`) and diff byte-for-byte against the `LeanJson.Compat` binary.

## 5. Risks

1. **Key ordering in journals and pool messages:** `Lean.Json.compress` emits object keys in sorted order (`Std.TreeMap.Raw String Json compare`), whereas `LeanJson.printBytes` emits `Value.obj` list members in list order. `Lung.Jnl` explicitly requires sorted keys (`"digest first, compact JSON, keys sorted"`). If `LeanJson.Compat.mkObj` does not sort and deduplicate keys, journal hashes and golden CLI outputs will diverge.
2. **Number formatting (`JsonNumber.toString` vs `LeanJson.printNumber`):** `Lean.JsonNumber.toString` canonicalises trailing zeros (`2.50` → `2.5`), whereas `LeanJson.Number` preserves the parsed lexeme verbatim. Callers like `LungSpec.WorkProfile.textOf` and `JudgeWire` must be checked against differential vectors.
3. **Strict UTF-8 / `maxDepth = 512`:** `LeanJson.parseFast` rejects lone surrogates and nesting deeper than 512; `Lean.Json.parse` has no depth limit. Any test fixture or external payload deeper than 512 will switch from `.ok` to `.error`.
4. **`decide +kernel` proofs over `Json` literals:** Many `LungSpec.*` modules prove non-vacuity witnesses with `by decide +kernel` or `by rfl` over `Json.mkObj` / `setObjVal!` / `Std.TreeMap.Raw`. Switching to `LeanJson.Value` may require updating proof tactics if `Compat.mkObj` uses a sort that is irreducible or slow in kernel reduction.

## 6. What the owner must decide

1. **Sorted keys policy in `LeanJson.Compat.mkObj`:** Should `Compat.mkObj` sort and deduplicate keys to guarantee byte-for-byte compatibility with `Lean.Json.compress` (required for existing journals and golden tests), or preserve insertion order?
2. **Number representation strategy:** Should `LeanJson.Compat` provide a `JsonNumber`-compatible shim (`mantissa`/`exponent`, `OfScientific`, trailing-zero canonicalisation) to keep `Permille`, `JudgeRun`, and `JudgeShadow` unchanged, or should those modules be rewritten directly over `LeanJson.Number` lexemes?
3. **`Std.*` retention:** Once `Lean.*` is removed, `Std.Time`, `Std.Internal.UV.Timer`, and `Std.Data.String.ToNat` still pull `libStd.a` (~1.2 MiB). Should `Std.*` remain allowed in `Lean.*`-free binaries, or is a second diet pass wanted to make executables `Init`-only?
4. **Umbrella-split timing:** Are slices **A1–A3** (decoupling `Lung.Runtime`, `Lung.Http`, and `Lung.JudgeReportMain` from `LungSpec` umbrella) approved to land immediately—before the new `vbm-json` release—so `skeleton` drops to ~2.8 MB right away?
