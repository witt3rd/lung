# Binary diet, study 1 of 2: closure inventory and API gap

Status: study only (no product code changed). Measured on tree `HEAD` against Lean 4.35.0 and vendored `vbm-json` v0.1.0.

## 1. Measured binary sizes and linker composition

All 12 executables in `lakefile.lean` (plus the `lung-footprint` probe) were already built under `.lake/build/bin/`. Sizes are exact byte counts from `stat -c %s`. Linker contribution was measured by re-linking `lung-work` and `lung-protected` into a temporary directory using `leanc` with `-Wl,-Map=...` over `.lake/build/bin/<exe>.rsp` and summing section sizes per archive in the `ld.lld` map.

| Executable | Root module | Binary size (bytes) | Closure modules | `Lean.*` importers | `Lung.*` | `LungSpec.*` | `vendor/` | `Std.*` importers | Lean-free if `Lean.Data.Json` replaced? |
|---|---|---|---|---|---|---|---|---|---|
| `lung-agent` | `Lung.CoreMain` | 82,633,832 | 353 | 101 | 12 | 87 | 2 | 19 | Yes |
| `lung-work` | `Lung.WorkExe` | 79,433,408 | 155 | 35 | 2 | 32 | 1 | 12 | Yes |
| `lung-orchestrate` | `Lung.OrchestrateExe` | 81,526,184 | 336 | 93 | 6 | 85 | 2 | 16 | Yes |
| `lung-queue` | `Lung.QueueExe` | 85,052,712 | 321 | 88 | 1 | 85 | 2 | 16 | Yes |
| `lung-serve` | `Lung.ServeExe` | 79,800,384 | 329 | 93 | 6 | 85 | 2 | 20 | Yes |
| `lung-dispatch` | `Lung.DispatchExe` | 79,574,080 | 328 | 91 | 4 | 85 | 2 | 18 | Yes |
| `lung-protected` | `Lung.ProtectedExe` | 2,843,576 | 5 | 0 | 0 | 0 | 0 | 0 | Already 0 |
| `lung-telemetry` | `Lung.TelemetryExe` | 84,915,752 | 324 | 90 | 3 | 85 | 2 | 16 | Yes |
| `lung-judge-report` | `Lung.JudgeReportExe` | 79,332,416 | 325 | 88 | 1 | 85 | 2 | 16 | Yes |
| `lung-sim` | `Lung.Sim` | 85,123,944 | 337 | 94 | 7 | 85 | 2 | 17 | Yes |
| `lung-check` | `Lung.Check` | 90,945,256 | 456 | 115 | 26 | 87 | 2 | 25 | Yes |
| `skeleton` | `Lung.Skeleton` | 119,682,064 | 319 | 87 | 0 | 85 | 2 | 15 | Yes |
| `lung-footprint` (probe) | `Lung.Footprint` | 79,419,712 | 344 | 98 | 11 | 85 | 2 | 19 | Yes |

### Linker map measurements (`lung-work` vs `lung-protected`)

| Archive | `lung-work` members | `lung-work` bytes (MiB) | `lung-protected` members | `lung-protected` bytes (MiB) |
|---|---:|---:|---:|---:|
| `libLean.a` | 848 | 69,746,308 (66.52 MiB) | 0 | 0 |
| `libInit.a` | 301 | 1,790,362 (1.71 MiB) | 301 | 1,205,912 (1.15 MiB) |
| `libStd.a` | 270 | 1,257,170 (1.20 MiB) | 0 | 0 |
| `libleancpp.a` | 42 | 626,148 (0.60 MiB) | 0 | 0 |
| `libleanrt.a` | 31 | 494,168 (0.47 MiB) | 29 | 485,227 (0.46 MiB) |
| `libgmp.a` | 344 | 338,221 (0.32 MiB) | 344 | 338,221 (0.32 MiB) |
| `libuv.a` | 24 | 130,333 (0.12 MiB) | 24 | 130,333 (0.12 MiB) |
| `libunwind.a` | 4 | 28,192 (0.03 MiB) | 4 | 28,192 (0.03 MiB) |
| `libvbmjournalshim.a` | 1 | 5,275 (0.01 MiB) | 0 | 0 |

`size` (ELF section totals):
- `lung-work`: `text = 77,178,433`, `data = 2,251,512`, `bss = 675,888` (stripped binary: 79,433,408 bytes).
- `lung-protected`: `text = 2,718,032`, `data = 122,064`, `bss = 111,192` (stripped binary: 2,843,576 bytes).

## 2. Import closure findings (`Lean.*` and `Std.*`)

1. **Every `Lean.*` import in every executable's closure is `Lean.Data.Json`.** Across all 630 indexed Lean modules in `impl/`, `spec/`, `vendor/`, and `.land/tool/lean/`, the only other `Lean.*` imports are `import Lean` in offline gate/ledger tools (`scripts/AxiomGate.lean`, `scripts/ClosureGate.lean`, `scripts/LedgerGate.lean`, `.land/tool/lean/*`, `VbmJournalProofs.Axioms`, and vendored `scripts/*Gate.lean`), none of which are in any executable's closure.
2. **Zero `Lean.Data.HashMap`, `Lean.Elab.*`, `Lean.Meta`, or deriving-handler imports** exist in any executable's closure. Every executable in the table above becomes 100% `Lean.*`-free if `Lean.Data.Json` alone is replaced.
3. **Why 10 of 12 executables pull 87+ `Lean.*` importers:** `Lung.Http` (for `LungSpec.WireError`) and `Lung.Runtime` (for `LungSpec.Actor`) both `import LungSpec` (the umbrella module), which pulls 317 modules—including 85 `LungSpec.*` JSON modules and both `VbmOrchestratorWire` and `VbmDispatcherWire`—into `skeleton`, `lung-queue`, `lung-dispatch`, `lung-serve`, `lung-telemetry`, `lung-judge-report`, `lung-orchestrate`, `lung-sim`, `lung-agent`, and `lung-check`.
4. **`Std.*` imports remain (not `Lean.*`):** 27 modules across the repo import `Std.*`, specifically:
   - `Std.Data.TreeMap.Raw.Lemmas` / `Std.Data.TreeMap.Raw.WF` (10 `LungSpec.*` modules, used for `Json.obj` maps and proofs over them),
   - `Std.Data.String.ToNat` (8 `LungSpec.*` modules),
   - `Std.Time` (8 `Lung.*` modules: `Clock`, `Instances`, `ModelCall`, `PoolQueue`, `DispatchRun`, `DispatchTick`, `ServeMain`, `TelemetryShip`, `TelemetrySpool`, `WorkMain`),
   - `Std.Internal.UV.Timer` (`Lung.Llm`).
   In `lung-work`, `libStd.a` is 1.20 MiB (270 members), separate from `libLean.a` (66.52 MiB). Removing `Std.Data.TreeMap.Raw.*` is a natural side-effect of migrating `Json.obj` away from `Std.TreeMap.Raw`, while `Std.Time` and `Std.Internal.UV.Timer` are `Init`/`Std` runtime utilities.

### Per-executable `Lean.Data.Json` importers

| Executable | `Lung.*` modules importing `Lean.Data.Json` | `vendor/` modules importing `Lean.Data.Json` | `LungSpec.*` modules importing `Lean.Data.Json` |
|---|---|---|---|
| `lung-agent` | `Lung.Copilot`, `Lung.Env`, `Lung.Instances`, `Lung.Jnl`, `Lung.Judge`, `Lung.Limits`, `Lung.Llm`, `Lung.Native`, `Lung.Ports`, `Lung.Python`, `Lung.Route`, `Lung.Spend` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 87 modules (`LungSpec` umbrella) |
| `lung-work` | `Lung.TelemetrySpool`, `Lung.WorkMain` | `VbmOrchestratorWire` | 32 modules (no `LungSpec` umbrella) |
| `lung-orchestrate` | `Lung.Jnl`, `Lung.Judge`, `Lung.OrchestrateJudge`, `Lung.OrchestrateLander`, `Lung.OrchestrateMain`, `Lung.Spend` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-queue` | `Lung.PoolQueue` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-serve` | `Lung.DispatchRun`, `Lung.DispatchRunCli`, `Lung.DispatchTick`, `Lung.PoolQueue`, `Lung.ServeMain`, `Lung.TelemetrySpool` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-dispatch` | `Lung.DispatchRun`, `Lung.DispatchRunCli`, `Lung.DispatchTick`, `Lung.PoolQueue` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-protected` | — | — |  |
| `lung-telemetry` | `Lung.SinkClickHouse`, `Lung.TelemetryMigrate`, `Lung.TelemetryShip` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-judge-report` | `Lung.Judge` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-sim` | `Lung.Copilot`, `Lung.Judge`, `Lung.Limits`, `Lung.Llm`, `Lung.Native`, `Lung.Python`, `Lung.Sim` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |
| `lung-check` | `Lung.Copilot`, `Lung.DeviceFlowCheck`, `Lung.DispatchRun`, `Lung.DispatchRunCli`, `Lung.DispatchTick`, `Lung.Env`, `Lung.Instances`, `Lung.Jnl`, `Lung.Judge`, `Lung.LanderCheck`, `Lung.Limits`, `Lung.Llm`, `Lung.Native`, `Lung.OrchestrateJudge`, `Lung.OrchestrateLander`, `Lung.OrchestrateMain`, `Lung.PoolChooseCheck`, `Lung.PoolQueue`, `Lung.Ports`, `Lung.Python`, `Lung.SinkClickHouse`, `Lung.Spend`, `Lung.TelemetryShip`, `Lung.TelemetrySpool`, `Lung.WorkMain`, `Lung.WorkPromptCheck` | `VbmDispatcherWire`, `VbmOrchestratorWire` | 87 modules (`LungSpec` umbrella) |
| `skeleton` | — | `VbmDispatcherWire`, `VbmOrchestratorWire` | 85 modules (`LungSpec` umbrella) |

- **The 85 `LungSpec.*` modules in the `LungSpec` umbrella** (pulled into every executable that transitively imports `LungSpec`): `LungSpec.AddressedRows`, `LungSpec.Addressing`, `LungSpec.Asks`, `LungSpec.Backlog`, `LungSpec.BlockDigest`, `LungSpec.BlocksProgram`, `LungSpec.CallNumbers`, `LungSpec.CallProgress`, `LungSpec.Calls`, `LungSpec.Charter`, `LungSpec.ChatTrace`, `LungSpec.ClaimPlan`, `LungSpec.Codec`, `LungSpec.CopilotLogin`, `LungSpec.Deployment`, `LungSpec.DispatchRunCliRead`, `LungSpec.DispatchRunRead`, `LungSpec.DispatchTickPlan`, `LungSpec.FleetPublish`, `LungSpec.FleetView`, `LungSpec.FleetViewRun`, `LungSpec.HealthReport`, `LungSpec.HealthRun`, `LungSpec.Identity`, `LungSpec.Instances`, `LungSpec.Instructions`, `LungSpec.JournalSig`, `LungSpec.JsonRead`, `LungSpec.JudgeRead`, `LungSpec.JudgeReport`, `LungSpec.JudgeRound`, `LungSpec.JudgeRun`, `LungSpec.JudgeShadow`, `LungSpec.JudgeWire`, `LungSpec.LaunchRoute`, `LungSpec.MemoryBanks`, `LungSpec.MemoryObs`, `LungSpec.MemoryWire`, `LungSpec.MeshConfig`, `LungSpec.Money`, `LungSpec.OrchestrateLanderRead`, `LungSpec.OrchestrateMainRead`, `LungSpec.OrchestrateWorkspacePlan`, `LungSpec.Outcome`, `LungSpec.Permille`, `LungSpec.PoolEvent`, `LungSpec.PoolRowsRead`, `LungSpec.PyStrike`, `LungSpec.QueueCli`, `LungSpec.QueueConn`, `LungSpec.ReasoningLog`, `LungSpec.ReasoningTier`, `LungSpec.Records`, `LungSpec.RepoUrl`, `LungSpec.ReportedUsage`, `LungSpec.Requeue`, `LungSpec.ReviewWire`, `LungSpec.RouteRead`, `LungSpec.RouteRun`, `LungSpec.RunFailedCause`, `LungSpec.RunLimits`, `LungSpec.RunSpecRead`, `LungSpec.ScoreboardFormat`, `LungSpec.SendTool`, `LungSpec.ServePlan`, `LungSpec.ServeRead`, `LungSpec.ServeRun`, `LungSpec.ServeTick`, `LungSpec.SpendRead`, `LungSpec.Stored`, `LungSpec.Strategy`, `LungSpec.TelemetryEvent`, `LungSpec.TelemetryLifecycle`, `LungSpec.TelemetryMigrate`, `LungSpec.TelemetryShip`, `LungSpec.TickEvent`, `LungSpec.ToolPorts`, `LungSpec.WireRequest`, `LungSpec.WorkEnd`, `LungSpec.WorkItem`, `LungSpec.WorkOutcome`, `LungSpec.WorkProfile`, `LungSpec.WorkRun`, `LungSpec.WorkSpec`, `LungSpec.WorkSteps`.
- **Additional `LungSpec.*` modules outside the umbrella** (in `lung-agent` and `lung-check` only): `LungSpec.MemoryRun`, `LungSpec.MemoryTools`.
- **Unreachable from all 12 executables:** `LungSpec.Ledger` (imports `Lean.Data.Json` and `LungSpec`, not imported by any executable).
- **The 32 `LungSpec.*` modules in `lung-work` (no umbrella):** `LungSpec.Addressing`, `LungSpec.CallNumbers`, `LungSpec.Calls`, `LungSpec.ClaimPlan`, `LungSpec.Codec`, `LungSpec.Identity`, `LungSpec.Instances`, `LungSpec.JsonRead`, `LungSpec.JudgeRun`, `LungSpec.JudgeWire`, `LungSpec.LaunchRoute`, `LungSpec.MemoryBanks`, `LungSpec.OrchestrateMainRead`, `LungSpec.OrchestrateWorkspacePlan`, `LungSpec.Outcome`, `LungSpec.Permille`, `LungSpec.PoolEvent`, `LungSpec.RepoUrl`, `LungSpec.ReviewWire`, `LungSpec.RouteRun`, `LungSpec.RunFailedCause`, `LungSpec.Stored`, `LungSpec.TelemetryEvent`, `LungSpec.TelemetryLifecycle`, `LungSpec.WireRequest`, `LungSpec.WorkEnd`, `LungSpec.WorkItem`, `LungSpec.WorkOutcome`, `LungSpec.WorkProfile`, `LungSpec.WorkRun`, `LungSpec.WorkSpec`, `LungSpec.WorkSteps`.

## 3. The `Lean.Data.Json` API gap

Counts below are exact regex matches across the **120** modules importing `Lean.Data.Json` in `impl/`, `spec/`, `vendor/vbm-orchestrator/VbmOrchestratorWire.lean`, and `vendor/vbm-dispatcher/VbmDispatcherWire.lean`.

> **Note on `LeanJson.Compat` availability in this workspace:** The vendored `vendor/vbm-json` is at **v0.1.0** (`1be243fa...` in `.land/pins.lock`), which does **not** yet contain `LeanJson/Compat.lean`, and no local clone of the `vbm` repository exists on this host (`/home/dt/src/witt3rd` contains only `lung` and `lung.wt`). Accordingly, the "vbm-json v0.1.0" column below records what is verified in `vendor/vbm-json/LeanJson/*.lean`, and the "`LeanJson.Compat` expectation / gap" column records what the upcoming `vbm-json` release must provide (or what lung must adapt).

| `Lean.Json` / `Lean.Data.Json` item | Occurrences | Files | Provided in `vendor/vbm-json` v0.1.0? | `LeanJson.Compat` status & semantic differences |
|---|---:|---:|---|---|
| `Json` (type) | 1,634 | 101 | `LeanJson.Value` (`Value.lean`) | Alias `abbrev Json := LeanJson.Value`. Differs internally: `Value.obj` is `List (String × Value)` (insertion-ordered, duplicates allowed) rather than `Std.TreeMap.Raw String Json compare` (sorted, deduplicated); `Value.num` holds `LeanJson.Number` (lexeme) rather than `JsonNumber` (mantissa/exponent). |
| `Json.mkObj` | 856 | 82 | No (`Value.obj` constructor only) | Needs `LeanJson.Compat.mkObj` (or `Json.mkObj`). **Key order difference:** if `Compat.mkObj` sorts keys to match `Lean.Json.compress`, it matches `Lean.Json` bytes; if it preserves list order, output bytes differ when callers pass unsorted key lists. |
| `Json.str` / `.str` | 965 | 71 | `Value.str` | Same constructor name (`.str`). |
| `Json.null` / `.null` | 241 | 60 | `Value.null` | Same constructor name (`.null`). |
| `Json.num` / `.num` | 194 | 27 | `Value.num` (`Number`) | Constructor name matches, but payload is `LeanJson.Number` (`neg`, `int`, `frac`, `exp`), not `JsonNumber` (`mantissa`, `exponent`). |
| `Json.arr` / `.arr` | 157 | 45 | `Value.arr` (`List Value`) | **Type difference:** `Lean.Json.arr` takes `Array Json`; `LeanJson.Value.arr` takes `List Value`. Call sites using `.toArray` or `#[]` literals need `Compat.arr` (`Array Value → Value`) or `.toList`. |
| `Json.obj` / `.obj` | 107 | 28 | `Value.obj` (`List (String × Value)`) | **Type & theorem difference:** 10 `LungSpec.*` modules (89 `Std.TreeMap.Raw` references, e.g., `Addressing`, `WorkItem`, `JudgeWire`, `PoolEvent`, `RunFailedCause`, `WorkSpec`) pattern-match `.obj m` and call `m.toList`, `m.get?`, `m.insert`, `o.erase`, or prove theorems using `Std.TreeMap.Raw.getElem?_insert` / `WF`. |
| `Json.bool` / `.bool` | 46 | 23 | `Value.bool` | Same constructor name (`.bool`). |
| `Json.getObjVal?` | 736 | 70 | No | Required in `Compat`: `Value → String → Except String Value` (or `Option`). |
| `Json.getStr?` | 134 | 38 | No | Required in `Compat`: `Value → Except String String`. |
| `Json.getNat?` | 88 | 37 | No | Required in `Compat`: `Value → Except String Nat` (must convert `LeanJson.Number` lexeme with no frac/exp/neg to `Nat`, matching `Lean.Json.getNat?`). |
| `Json.getArr?` | 42 | 20 | No | Required in `Compat`: `Value → Except String (Array Value)` (or `List Value` if call sites are updated; `VbmDispatcherWire` calls `.toList` on it). |
| `Json.getObjValD` | 11 | 3 | No | Used in `TelemetryMigrate`, `ScoreboardFormat`, `PoolRowsRead`. Required in `Compat` or trivial 3-line helper (`(j.getObjVal? k).toOption.getD .null`). |
| `Json.getBool?` | 10 | 5 | No | Required in `Compat`: `Value → Except String Bool`. |
| `Json.setObjVal!` | 10 | 2 | No | Used in `JudgeShadow` (7 test fixtures), `JournalOpen` (1), `OrchestrateMainRead` (3 examples). Required in `Compat` (`Value → String → Value → Value`). |
| `Json.getObjValAs?` | 4 | 2 | No | Used in `Lung.LanderCheck` (`String`, `Bool`) and `LungSpec.TelemetryMigrate` (`Nat`, `String`). Requires `FromJson` typeclass or direct replacement with `getStr?`/`getBool?`/`getNat?`. |
| `Json.getObj?` | 4 | 4 | No | Used in `WorkProfile`, `RunSpecRead`, `RepoUrl`, `OrchestrateMainRead`, each followed immediately by `.toList`. |
| `Json.getInt?` | 2 | 1 | No | Used in `LungSpec.TelemetryEvent` (plus `getInt_coe` theorem). Required in `Compat`. |
| `Json.getNum?` | 1 | 1 | No | Used in `LungSpec.JudgeRun` (`numField?`). Required in `Compat`. |
| `Json.getArrVal?` | 0 | 0 | No | Not used in lung. |
| `Json.isNull` | 0 | 0 | No | Not used in lung. |
| `Json.parse` | 150 | 49 | `LeanJson.parseFast` (`ByteArray → Except Error Value`) | Required in `Compat`: `String → Except String Value` wrapping `parseFast s.toUTF8` and mapping `Error.syntax`/`Error.depth` to `String`. **Policy difference:** `parseFast` enforces `maxDepth = 512` and rejects lone surrogates; `Lean.Json.parse` has no depth limit. |
| `Json.compress` / `.compress` | 80 | 42 | `LeanJson.printBytes` (`Value → ByteArray`) | Required in `Compat`: `String.fromUTF8! (printBytes v)`. **Key order:** `printBytes` prints `obj` members in list order; `Lean.Json.compress` prints in sorted key order. `Compat.mkObj` sorting keys makes them match. |
| `Json.pretty` / `Json.render` | 0 | 0 | No | Not used in lung. |
| `toJson` (Lean typeclass fn) | 114 | 14 | No | Used in 12 `LungSpec.*` modules + `VbmDispatcherWire` (35) + `VbmOrchestratorWire` (10) for `Nat`, `String`, `Bool`, `List`, `Array`, `Option`. (The other 368 `toJson` hits are hand-written `Foo.toJson` methods.) |
| `fromJson?` | 0 | 0 | No | Not used directly (only 4 `getObjValAs?` calls). |
| `ToJson` / `FromJson` (`deriving` or `instance`) | 0 | 0 | No | **Zero** `deriving ToJson`, **zero** `deriving FromJson`, and **zero** custom `ToJson`/`FromJson` instances exist anywhere in `impl/`, `spec/`, or `vendor/`. |
| `JsonNumber` (type + `.mantissa`, `.exponent`, `.fromNat`, `.toString`) | 165 | 11 | `LeanJson.Number` (lexeme) | **Biggest structural gap:** `Permille`, `JudgeWire`, `JudgeShadow`, `JudgeRun`, `WorkSpec`, `WorkProfile`, `PoolRowsRead`, `ScoreboardFormat`, `ServePlan`, `MemoryRetain`, `OrchestrateMainRead`, `RunSpecRead` use `JsonNumber` literals (`(0.33 : JsonNumber)`), `.mantissa` (62), `.exponent` (67), `.fromNat` (8), and `JsonNumber.toString` (1, in `WorkProfile.textOf`, which canonicalises `2.50` -> `2.5`). |

## 4. Requirements on the family libraries (`vbm-json`, `vbm-orchestrator`, `vbm-dispatcher`)

1. **`vbm-json` (`LeanJson.Compat`) must provide (or lung must adapt at call sites):**
   - `Json` (`Value`), `mkObj` (with **sorted, deduplicated keys** if byte-identical `compress` output is required for journals and pool messages), `parse : String → Except String Json`, `compress : Json → String`.
   - Accessors: `getObjVal?`, `getObjValD`, `getStr?`, `getNat?`, `getInt?`, `getBool?`, `getArr?` (returning `Array Json` or `List Json`), `getObj?`, `getNum?`, `setObjVal!`.
   - `ToJson` / `toJson` (for `Nat`, `Int`, `String`, `Bool`, `Option α`, `List α`, `Array α`, `JsonNumber`/`Number`) and `FromJson` (or `getObjValAs?` for `Nat`, `String`, `Bool`), OR a mechanical rewrite of the 114 `toJson` and 4 `getObjValAs?` sites to explicit `.str`/`.num`/`.bool`/`.arr`.
   - **Number representation (`JsonNumber` vs `LeanJson.Number`):** Either `Compat.JsonNumber` (or `Number.toMantissaExp?` / `Number.fromNat` / `OfScientific`) for the 6 modules that inspect `.mantissa`/`.exponent` (`Permille`, `JudgeWire`, `JudgeShadow`, `JudgeRun`, `PoolRowsRead`, `WorkProfile`), OR rewrite `Permille.permilleOf` and `JudgeRun.picodollarsOf` directly over `LeanJson.Number` lexemes (`neg`, `int`, `frac`, `exp`). Note: `WorkProfile.textOf` explicitly documents that `JsonNumber.toString` canonicalises trailing zeros (`2.50` → `2.5`), whereas `LeanJson.printNumber` preserves the lexeme verbatim.
   - **Object representation (`Std.TreeMap.Raw` vs `List (String × Value)`):** `Compat.mkObj` and `Compat.setObjVal!` must define the lookup/insert/erase semantics over `List (String × Value)` (or a `Compat.Obj` wrapper) so the 10 `LungSpec.*` modules with `Std.TreeMap.Raw` proofs (`Addressing`, `WorkItem`, `JudgeWire`, `PoolEvent`, `RunFailedCause`, `JsonRead`, etc.) can state their `decode_ignores_other_keys` and roundtrip theorems without importing `Std.Data.TreeMap.Raw.*`.
2. **`vbm-orchestrator` and `vbm-dispatcher`:**
   - Both `VbmOrchestratorWire.lean` (imported by `lung-work`, `lung-orchestrate`, `lung-agent`, `lung-check`, and `LungSpec` umbrella) and `VbmDispatcherWire.lean` (imported by `lung-dispatch`, `lung-serve`, `lung-agent`, `lung-check`, and `LungSpec` umbrella) currently `import Lean.Data.Json`. They must be migrated to `vbm-json` (`LeanJson.Compat`) and bumped in `.land/pins.lock` before any executable importing them can become `Lean.*`-free.
