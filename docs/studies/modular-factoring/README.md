# Modular factoring, study 1 of 3: the inventory and the dependency structure of lung's Lean

Measured, not proposed. No judgment of generality or ownership here (study 2). Source state: the checkout at the commit dated 2026-11-22T03:04:29-08:00 (repository history spans 2026-11-01 to 2026-11-22, 1,142 commits).
Machine-readable form: `inventory.json` (every module, every executable, every cluster, the tests by cluster). Re-run: `python3 docs/studies/modular-factoring/analyze.py` from the repository root (a one-off; pure standard library; reads `spec/`, `impl/`, `vendor/*` as named by `scripts/pin-roots.txt`, `.land/tool/lean`, `lakefile.lean`, `scripts/tests-map.txt`, imports `scripts/select-tests.py` to ask the real selector, and `git log` for ages; it rewrites `inventory.json`).

**Not done:** the family hub's guidelines (`library-design`, `code-placement`, `factor-for-disjointness`) and the registry could not be read: `gh` is not authenticated in this sandbox and the guidelines are not in the checkout. Nothing here depends on them (it is measurement), but the proposal step must read them first.

## How it was measured

- **Graph.** `import` lines parsed outside comments from every `.lean` file of `spec/` (249 files: 248 modules + the generated umbrella `LungSpec`), `impl/` (155: 154 + the generated umbrella `Lung`), and, from each vendored library named in `scripts/pin-roots.txt` (9) plus `.land/tool/lean` (`LandLedger`), only the modules reachable from lung's own: 74 of the 217 distinct vendored modules. 478 nodes, no cycles. Toolchain imports (`Lean.Data.Json` 117 times, `Std.Time` 10, `Std.Data.String.ToNat` 8, `Std.Data.TreeMap.Raw.Lemmas` 7, `Std.Data.TreeMap.Raw.WF` 4, `Init` 3, `Lean` 1) are counted apart and are not nodes. Vendored modules are taken once by name (the libraries carry identical copies of what they need inside them: `land-pin verify`).
- **Two graphs.** *Declared*: every import line, 1,341 edges. *Effective*: the two generated umbrellas (`LungSpec`, imported by 50 modules, 45 of them in `impl/`; `Lung`, imported by none) contribute no edge: 1,028 edges. Reason: `import LungSpec` pulls all 248 spec modules into a closure whatever the importer uses; it is a build convenience, not a dependency, and keeping it makes every `impl/` module "depend on" the whole spec. Both are in `inventory.json`; the tables use the effective graph unless a column says declared.
- **Layer** = 0 for a module with no lung or vendored import, else 1 + the maximum layer of its imports. Effective: 36 layers (0 to 35); declared 0 to 42.
- **Executables** = the 13 `lean_exe` roots of `lakefile.lean`; closure = transitive imports.
- **Hubs** = the 20 modules with the most direct importers (effective graph).
- **Clusters** (mechanical, deterministic). Take lung's own modules (402; umbrellas out), remove the hubs that are lung's own (the top 20 minus the 2 vendored ones: 18 modules), take the undirected import graph of the rest, and run **Louvain modularity maximisation** (Blondel et al. 2008, resolution 1, own implementation in `analyze.py`, nodes visited in sorted order, so the result is reproducible). Each vendored library is one fixed cluster; the 18 hubs form one set `HUB`; clusters are numbered by size. **Cohesion** of a cluster = internal edges / (internal edges + edges to other clusters + edges from other clusters), edges counted on the effective graph, the umbrellas ignored. Modularity of the whole partition (own clusters, `HUB`, each library, all effective edges): **Q = 0.55**. My labels for clusters come from reading the module names; they are not part of the method.
- **Tests by cluster.** `scripts/select-tests.py` imported and asked, with the committed `scripts/tests-map.txt` (38 tests), which tests a change to the file of each module selects. Three variants are in `inventory.json`; see "Tests" below for why.

## Inventory (a)

| | spec | impl | vendored reached (of in vendor tree) |
|---|---|---|---|
| modules | 248 (+1 umbrella) | 154 (+1 umbrella) | 74 (of 217) |
| lines | 76,306 | 17,110 | 8,128 |

Vendored, reached / total: vbm-journal 20/36, vbm-llm 13/42, vbm-memory 9/9, vbm-json 8/50, vbm-dispatcher 7/12, vbm-orchestrator 6/14, vbm-work 6/9, vbm-context 4/15, land-ledger 1/4; vbm-simd 0/26 (no import in lung's graph reaches it).

Own-module edges (926, effective): 534 (58%) inside a cluster, 182 (20%) to a hub, 154 (17%) between two clusters, 56 (6%) to a vendored library. By package: spec to spec 444, impl to impl 269, impl to spec 157; no spec module imports an impl module.

Layers (effective): of the 402 own modules 70 are at layer 0, 42 at 1, 19 at 2, 18 at 3 (149 at layers 0 to 3); the deepest is 35. (All 478 nodes: 85, 50, 26, 29.)

**Executable reach.** Modules in 0 executables: 61 own (below) plus 10 vendored (`LandLedger`, `VbmMemory` and its proofs, which only unwired spec modules import). In exactly 1 executable: 117 own modules, of which 93 are in `lung-check` only. In 11 or more executables: 16 own modules.

**Unwired** (own modules in no executable's closure, "spec first, unwired"): **61** (60 spec + `Lung.Basic`). Age is the days since the commit that added the file, at the head commit: 0 days: 4, 3 days: 14, 4: 7, 15: 3, 16: 2, 17: 14, 19: 5, 20: 12 (median 17, oldest 20; the repository is 21 days old, so an unwired module is at most 20 days old and nothing here is older). By cluster:

| cluster | unwired modules |
|---|---|
| K01 | `LungSpec.Backlog`, `LungSpec.Health`, `LungSpec.Metrics`, `LungSpec.Scoreboard`, `LungSpec.StewardPlan`, `LungSpec.Strategy` |
| K04 | `LungSpec.Gateway`, `LungSpec.MemoryPort`, `LungSpec.MeshMigration`, `LungSpec.SendId`, `LungSpec.SendTool` |
| K05 | `LungSpec.Away`, `LungSpec.ChiefEntry`, `LungSpec.ChiefLanded`, `LungSpec.ChiefPlan`, `LungSpec.ChiefSay`, `LungSpec.ChiefSettle`, `LungSpec.ChiefShow`, `LungSpec.Continuation`, `LungSpec.Delivery`, `LungSpec.Projection`, `LungSpec.Say`, `LungSpec.Speculation`, `LungSpec.Validator`, `LungSpec.Watchdog` |
| K07 | `LungSpec.EditSteer`, `LungSpec.Fence`, `LungSpec.Laws`, `LungSpec.Liveness`, `LungSpec.MemoryBlock`, `LungSpec.MemoryPlan`, `LungSpec.MemoryWire`, `LungSpec.Provenance` |
| K08 | `LungSpec.SpendCall`, `LungSpec.SpendRead` |
| K09 | `LungSpec.Asks`, `LungSpec.Ingress`, `LungSpec.Journal`, `LungSpec.Live`, `LungSpec.OffGate`, `LungSpec.Recovery`, `LungSpec.Wake` |
| K12 | `LungSpec.JnlRead`, `LungSpec.JournalOpen` |
| K13 | `Lung.Basic` |
| K15 | `LungSpec.Deployment` |
| K16 | `LungSpec.JournalSig` |
| K17 | `LungSpec.Lander` |
| K18 | `LungSpec.Lanes` |
| K19 | `LungSpec.Ledger` |
| K20 | `LungSpec.LogFile` |
| K21 | `LungSpec.Mandate` |
| K22 | `LungSpec.Parallel` |
| K23 | `LungSpec.ReasoningTier` |
| K25 | `LungSpec.ReportedUsage` |
| K26 | `LungSpec.RiskOrder` |
| K27 | `LungSpec.Schedule` |
| K28 | `LungSpec.ScoreboardFormat` |
| K29 | `LungSpec.Spawn` |
| K30 | `LungSpec.Tenant` |
| K31 | `LungSpec.TickEvent` |

(The 19 singleton clusters hold 17 of the 61; the rest are in K01, K04, K05, K07, K08, K09, K12.) `Lung.Basic` imports only `LungSpec` and is imported by nobody. In the DECLARED graph only 2 are unwired (`Lung.Basic`, `LungSpec.Ledger`): `LungSpec.MemoryRetain/Run/Tools/Wiring` and others import the umbrella `LungSpec`, so their closure is the whole spec, but nobody imports them.

**Imported only by checks.** 93 own modules are in `lung-check`'s closure and in no other executable (85 `impl/`, 8 `spec/`: `Affects`, `ChiefCalls`, `Preamble`, `Reading`, `Records`, `Refusal`, `Settle`, `TaskVerify`). Counting the direct importers instead (every importer is a `*Check` module, `Lung.Check`, `Lung.Registry` or a suite): 87 own modules. `lung-check` has **no** test script naming it: it is Tier 1's own gate, run by `lake build`/`tier1.sh`, not by a `scripts/test_*.sh`.

## Cycles (b)

None. Tarjan's strongly connected components over the declared graph: 478 components of one module, no self-import. The graph is a DAG, so any grouping into areas can be made acyclic by construction; the question is only how many edges cross.

## Hubs (c)

| # | module | package | direct importers (declared) | executables | share | cluster |
|---|---|---|---|---|---|---|
| 1 | `LungSpec.JsonRead` | lung-spec | 20 (21) | 11 | 85% | HUB |
| 2 | `LungSpec.Policy` | lung-spec | 17 (18) | 11 | 85% | HUB |
| 3 | `LungSpec.Actor` | lung-spec | 15 (16) | 11 | 85% | HUB |
| 4 | `VbmOrchestrator` | vbm-orchestrator | 14 (14) | 4 | 31% | vbm-orchestrator |
| 5 | `LungSpec.Outcome` | lung-spec | 13 (14) | 11 | 85% | HUB |
| 6 | `LungSpec.SortCore` | lung-spec | 12 (13) | 6 | 46% | HUB |
| 7 | `LungSpec.WorkItem` | lung-spec | 11 (12) | 10 | 77% | HUB |
| 8 | `LungSpec.Codec` | lung-spec | 10 (11) | 11 | 85% | HUB |
| 9 | `Lung.Http` | lung-impl | 9 (10) | 10 | 77% | HUB |
| 10 | `Lung.Jnl` | lung-impl | 9 (10) | 4 | 31% | HUB |
| 11 | `LungSpec.Stored` | lung-spec | 9 (10) | 11 | 85% | HUB |
| 12 | `LungSpec.JudgeRun` | lung-spec | 8 (9) | 11 | 85% | HUB |
| 13 | `LungSpec.WorkRun` | lung-spec | 8 (9) | 6 | 46% | HUB |
| 14 | `VbmWork` | vbm-work | 8 (8) | 11 | 85% | vbm-work |
| 15 | `LungSpec.Judge` | lung-spec | 7 (8) | 11 | 85% | HUB |
| 16 | `LungSpec.Records` | lung-spec | 7 (8) | 1 | 8% | HUB |
| 17 | `LungSpec.RoleGuard` | lung-spec | 7 (8) | 10 | 77% | HUB |
| 18 | `LungSpec.SessionRound` | lung-spec | 7 (8) | 9 | 69% | HUB |
| 19 | `LungSpec.System` | lung-spec | 7 (8) | 11 | 85% | HUB |
| 20 | `Lung.Env` | lung-impl | 6 (6) | 3 | 23% | HUB |

Shares are of the 13 executables. 10 of the 20 are in 11 of 13 executables (every executable but `lung-protected` and `skeleton`); 14 are in 9 or more. 18 are lung's own modules (15 spec, 3 impl), 2 are vendored (`VbmOrchestrator`, `VbmWork`). The umbrella `LungSpec` (50 importers, in 11 executables) is not counted as a hub.

## Clusters (d)

| cluster | holds (my label, from the module names) | modules (spec/impl/of which Check) | lines | cohesion | edges out/in | clusters imported | clusters importing | exes | unwired |
|---|---|---|---|---|---|---|---|---|---|
| K01 | pool / dispatch / serve / fleet view | 59 (37/22/10) | 18042 | 0.733 | 26/14 | 4 | 2 | 6 | 6 |
| K02 | agent interpreter + the conformance suites (Check) | 52 (5/47/42) | 6759 | 0.425 | 79/5 | 14 | 4 | 4 | 0 |
| K03 | work setup, telemetry, work launch | 38 (21/17/11) | 10914 | 0.536 | 33/19 | 9 | 5 | 7 | 0 |
| K04 | instructions, roles, memory wiring, mesh | 36 (25/11/3) | 7891 | 0.474 | 47/13 | 9 | 6 | 11 | 5 |
| K05 | chief / steward plans, say/settle/show, tools | 33 (32/1/1) | 7072 | 0.662 | 13/14 | 2 | 5 | 11 | 14 |
| K06 | model transport: breaker, copilot, llm, limits, wire request/reply | 32 (12/20/4) | 4795 | 0.42 | 37/28 | 8 | 7 | 12 | 0 |
| K07 | persistence, session, host drive, admission, verifier | 29 (27/2/0) | 7765 | 0.462 | 26/16 | 7 | 7 | 10 | 8 |
| K08 | judge, route, spend, claim plan | 27 (22/5/1) | 9119 | 0.44 | 37/14 | 8 | 6 | 11 | 2 |
| K09 | agent core, ring, supervisor, jail, instances | 25 (22/3/0) | 5592 | 0.453 | 18/17 | 5 | 7 | 11 | 7 |
| K10 | orchestrate (worker driver) + its checks | 25 (8/17/8) | 2951 | 0.538 | 20/10 | 5 | 2 | 3 | 0 |
| K11 | jail protection (lung-protected) | 7 (3/4/2) | 908 | 0.778 | 0/2 | 0 | 1 | 2 | 0 |
| K12 | journal open / read | 2 (2/0/0) | 294 | 0.5 | 1/0 | 1 | 0 | 0 | 2 |
| HUB | the 18 own-module hubs, removed before clustering | 18 (15/3/0) | 5934 | 0.066 | 30/168 | 20 | 13 | 11 | 0 |

`edges out/in` count import edges leaving or entering the cluster (hubs and vendored libraries included, umbrellas not). "exes" = executables whose closure contains any module of the cluster.

Singletons: 19 further own modules (17 of them unwired) have no neighbour left once the hubs are removed, or one edge to a hub, and form clusters of one: `Lung.Basic`, `Lung.Sign`, `LungSpec.Deployment`, `LungSpec.JournalSig`, `LungSpec.Lander`, `LungSpec.Lanes`, `LungSpec.Ledger`, `LungSpec.LogFile`, `LungSpec.Mandate`, `LungSpec.Parallel`, `LungSpec.ReasoningTier`, `LungSpec.Redact`, `LungSpec.ReportedUsage`, `LungSpec.RiskOrder`, `LungSpec.Schedule`, `LungSpec.ScoreboardFormat`, `LungSpec.Spawn`, `LungSpec.Tenant`, `LungSpec.TickEvent`. They are leaves; none is a hub.

Cluster modules:

- **K01** (59): `Lung.Dispatch`, `Lung.DispatchCheck`, `Lung.DispatchExe`, `Lung.DispatchHost`, `Lung.DispatchHostCheck`, `Lung.DispatchMain`, `Lung.DispatchRun`, `Lung.DispatchRunCheck`, `Lung.DispatchRunCli`, `Lung.DispatchRunCliCheck`, `Lung.DispatchTick`, `Lung.DispatchTickCheck`, `Lung.PoolChooseCheck`, `Lung.PoolQueue`, `Lung.PoolQueueCheck`, `Lung.PoolRows`, `Lung.PoolRowsCheck`, `Lung.QueueExe`, `Lung.ReattachCheck`, `Lung.ServeExe`, `Lung.ServeMain`, `Lung.ServePlanCheck`, `LungSpec.Backlog`, `LungSpec.BlockDigest`, `LungSpec.BlocksProgram`, `LungSpec.Charter`, `LungSpec.DispatchHostRead`, `LungSpec.DispatchRunCliRead`, `LungSpec.DispatchRunRead`, `LungSpec.DispatchRunWorld`, `LungSpec.DispatchTickPlan`, `LungSpec.DispatchTickRead`, `LungSpec.FleetProject`, `LungSpec.FleetPublish`, `LungSpec.FleetView`, `LungSpec.FleetViewRun`, `LungSpec.Flow`, `LungSpec.Health`, `LungSpec.HealthReport`, `LungSpec.HealthRun`, `LungSpec.Metrics`, `LungSpec.Pace`, `LungSpec.PoolEvent`, `LungSpec.PoolRowsRead`, `LungSpec.QueueCli`, `LungSpec.QueueConn`, `LungSpec.Reattach`, `LungSpec.Requeue`, `LungSpec.RunSpecRead`, `LungSpec.ScopeSweep`, `LungSpec.Scoreboard`, `LungSpec.ServePlan`, `LungSpec.ServeRead`, `LungSpec.ServeReattach`, `LungSpec.ServeRun`, `LungSpec.ServeTick`, `LungSpec.ServeWatch`, `LungSpec.StewardPlan`, `LungSpec.Strategy`
- **K02** (52): `Lung.AffectsCheck`, `Lung.AsksCheck`, `Lung.BacklogCheck`, `Lung.CallsCheck`, `Lung.CharterCheck`, `Lung.ChatRequestCheck`, `Lung.Check`, `Lung.CliPlanCheck`, `Lung.CopilotLoginCheck`, `Lung.DeviceFlowCheck`, `Lung.Footprint`, `Lung.InboxFilesCheck`, `Lung.InstancesCheck`, `Lung.InstancesReadCheck`, `Lung.InstructionsPlanCheck`, `Lung.Interp`, `Lung.JournalOpenCheck`, `Lung.LandedCheck`, `Lung.LanderCheck`, `Lung.LimitsCheck`, `Lung.MailboxCheck`, `Lung.ModelCall`, `Lung.ModelPlanCheck`, `Lung.OffCheck`, `Lung.OutcomeCheck`, `Lung.PairingCheck`, `Lung.ProjectionCheck`, `Lung.ProvenanceCheck`, `Lung.PyStrikeCheck`, `Lung.ReadingCheck`, `Lung.ReasoningCheck`, `Lung.RebuildCheck`, `Lung.RecordsCheck`, `Lung.RefusalCheck`, `Lung.Registry`, `Lung.ReplyCheck`, `Lung.RoleQueueCheck`, `Lung.SayCheck`, `Lung.SettleCheck`, `Lung.SetupPlanCheck`, `Lung.ShowCheck`, `Lung.SignCheck`, `Lung.Store`, `Lung.TaskVerifyCheck`, `Lung.ToolPortsCheck`, `Lung.WireErrorCheck`, `Lung.WorkItemCheck`, `LungSpec.Affects`, `LungSpec.InterpRun`, `LungSpec.InterpStep`, `LungSpec.Spend`, `LungSpec.TaskVerify`
- **K03** (38): `Lung.IdentityCheck`, `Lung.SinkClickHouse`, `Lung.TelemetryExe`, `Lung.TelemetryShip`, `Lung.TelemetryShipCheck`, `Lung.TelemetrySpool`, `Lung.WorkBranchCheck`, `Lung.WorkEnvCheck`, `Lung.WorkExe`, `Lung.WorkLaunchCheck`, `Lung.WorkMain`, `Lung.WorkOutcomeCheck`, `Lung.WorkPlanCheck`, `Lung.WorkProfileCheck`, `Lung.WorkPromptCheck`, `Lung.WorkSetupCheck`, `Lung.WorkSpecCheck`, `LungSpec.FlightRecord`, `LungSpec.JournalDrive`, `LungSpec.MemoryBanks`, `LungSpec.RepoUrl`, `LungSpec.RunFailedCause`, `LungSpec.SinkLaws`, `LungSpec.TelemetryEvent`, `LungSpec.TelemetryLifecycle`, `LungSpec.TelemetryShip`, `LungSpec.WorkBranch`, `LungSpec.WorkCalls`, `LungSpec.WorkEnd`, `LungSpec.WorkEnv`, `LungSpec.WorkLaunch`, `LungSpec.WorkOutcome`, `LungSpec.WorkPlan`, `LungSpec.WorkProfile`, `LungSpec.WorkPrompt`, `LungSpec.WorkSetup`, `LungSpec.WorkSpec`, `LungSpec.WorkSteps`
- **K04** (36): `Lung.CoreMain`, `Lung.Instructions`, `Lung.InstructionsCheck`, `Lung.InstructionsSuite`, `Lung.Memory`, `Lung.MemoryCheck`, `Lung.Models`, `Lung.Ports`, `Lung.RoleCheck`, `Lung.Roles`, `Lung.Vars`, `LungSpec.AddressedRows`, `LungSpec.Addressing`, `LungSpec.CoreMainRead`, `LungSpec.Gateway`, `LungSpec.Identity`, `LungSpec.Instructions`, `LungSpec.InstructionsPlan`, `LungSpec.LaunchRoute`, `LungSpec.MemoryPort`, `LungSpec.MemoryRetain`, `LungSpec.MemoryRun`, `LungSpec.MemoryTools`, `LungSpec.MemoryWiring`, `LungSpec.Mesh`, `LungSpec.MeshConfig`, `LungSpec.MeshMigration`, `LungSpec.MeshPlan`, `LungSpec.ReviewTool`, `LungSpec.ReviewWire`, `LungSpec.RoleQueue`, `LungSpec.RoleSetup`, `LungSpec.RolesRead`, `LungSpec.SendId`, `LungSpec.SendTool`, `LungSpec.ToolPorts`
- **K05** (33): `Lung.PreambleCheck`, `LungSpec.Away`, `LungSpec.CallGuard`, `LungSpec.Calls`, `LungSpec.Chief`, `LungSpec.ChiefCalls`, `LungSpec.ChiefEntry`, `LungSpec.ChiefLanded`, `LungSpec.ChiefPlan`, `LungSpec.ChiefSay`, `LungSpec.ChiefSettle`, `LungSpec.ChiefShow`, `LungSpec.Continuation`, `LungSpec.Delegation`, `LungSpec.Delivery`, `LungSpec.Feasibility`, `LungSpec.Fleetwork`, `LungSpec.InPlace`, `LungSpec.PathGuard`, `LungSpec.Preamble`, `LungSpec.Projection`, `LungSpec.Reading`, `LungSpec.Refusal`, `LungSpec.Roles`, `LungSpec.Say`, `LungSpec.Settle`, `LungSpec.Speculation`, `LungSpec.Steward`, `LungSpec.Tools`, `LungSpec.Topology`, `LungSpec.Turn`, `LungSpec.Validator`, `LungSpec.Watchdog`
- **K06** (32): `Lung.Breaker`, `Lung.ClassifyTest`, `Lung.Clock`, `Lung.Copilot`, `Lung.CopilotNet`, `Lung.Durable`, `Lung.FinishCheck`, `Lung.Inbox`, `Lung.InboxPort`, `Lung.InterpPlanCheck`, `Lung.Judge`, `Lung.Limits`, `Lung.Llm`, `Lung.Native`, `Lung.Runtime`, `Lung.Sim`, `Lung.Skeleton`, `Lung.Spend`, `Lung.SubstrateCheck`, `Lung.WireReplyCheck`, `LungSpec.Breaker`, `LungSpec.CacheMark`, `LungSpec.ChatRequest`, `LungSpec.CopilotLogin`, `LungSpec.CopilotNetFlow`, `LungSpec.CopilotNetRead`, `LungSpec.DeviceFlow`, `LungSpec.InboxFiles`, `LungSpec.RunLimits`, `LungSpec.WireError`, `LungSpec.WireReply`, `LungSpec.WireRequest`
- **K07** (29): `Lung.Admission`, `Lung.Verifier`, `LungSpec.Admission`, `LungSpec.CallNumbers`, `LungSpec.ChatTrace`, `LungSpec.EditSteer`, `LungSpec.Fence`, `LungSpec.FinishCheck`, `LungSpec.Host`, `LungSpec.HostDrive`, `LungSpec.InboxIntake`, `LungSpec.InterpPlan`, `LungSpec.JournalEvents`, `LungSpec.Laws`, `LungSpec.Liveness`, `LungSpec.MemoryBlock`, `LungSpec.MemoryPlan`, `LungSpec.MemoryWire`, `LungSpec.OutcomeEnd`, `LungSpec.Persist`, `LungSpec.Provenance`, `LungSpec.ReasoningLog`, `LungSpec.ReasoningText`, `LungSpec.Rebuild`, `LungSpec.RecoverPlan`, `LungSpec.Reply`, `LungSpec.Session`, `LungSpec.Verifier`, `LungSpec.VerifierRead`
- **K08** (27): `Lung.JudgeReportExe`, `Lung.JudgeReportMain`, `Lung.OrchestrateJudge`, `Lung.OrchestrateJudgeCheck`, `Lung.Route`, `LungSpec.ClaimPlan`, `LungSpec.Cli`, `LungSpec.CliPlan`, `LungSpec.JudgeRead`, `LungSpec.JudgeReport`, `LungSpec.JudgeRound`, `LungSpec.JudgeShadow`, `LungSpec.JudgeSteps`, `LungSpec.JudgeWire`, `LungSpec.Money`, `LungSpec.OrchJudge`, `LungSpec.Permille`, `LungSpec.PoolSession`, `LungSpec.Questions`, `LungSpec.Route`, `LungSpec.RouteQuestions`, `LungSpec.RouteRead`, `LungSpec.RouteRun`, `LungSpec.SpendCall`, `LungSpec.SpendQuestions`, `LungSpec.SpendRead`, `LungSpec.SpendRun`
- **K09** (25): `Lung.Instances`, `Lung.JailGolden`, `Lung.Python`, `LungSpec.Agent`, `LungSpec.AgentCore`, `LungSpec.Asks`, `LungSpec.Basic`, `LungSpec.Context`, `LungSpec.Handoff`, `LungSpec.Heartbeat`, `LungSpec.Ingress`, `LungSpec.Instances`, `LungSpec.InstancesRead`, `LungSpec.Jail`, `LungSpec.Journal`, `LungSpec.Live`, `LungSpec.MemberPlan`, `LungSpec.Off`, `LungSpec.OffGate`, `LungSpec.Provider`, `LungSpec.PyStrike`, `LungSpec.Recovery`, `LungSpec.Ring`, `LungSpec.Supervisor`, `LungSpec.Wake`
- **K10** (25): `Lung.Orchestrate`, `Lung.OrchestrateAgent`, `Lung.OrchestrateAgentCheck`, `Lung.OrchestrateCheck`, `Lung.OrchestrateCommit`, `Lung.OrchestrateCommitCheck`, `Lung.OrchestrateEnd`, `Lung.OrchestrateEndCheck`, `Lung.OrchestrateExe`, `Lung.OrchestrateLander`, `Lung.OrchestrateLanderCheck`, `Lung.OrchestrateMain`, `Lung.OrchestrateMainCheck`, `Lung.OrchestrateTaskAgent`, `Lung.OrchestrateTaskAgentCheck`, `Lung.OrchestrateWorkspace`, `Lung.OrchestrateWorkspaceCheck`, `LungSpec.AgentEnd`, `LungSpec.CallTotals`, `LungSpec.LanderSteps`, `LungSpec.OrchestrateAgentRead`, `LungSpec.OrchestrateDrive`, `LungSpec.OrchestrateLanderRead`, `LungSpec.OrchestrateMainRead`, `LungSpec.OrchestrateWorkspacePlan`
- **K11** (7): `Lung.JailProtectCheck`, `Lung.ProtectedExe`, `Lung.ProtectedMain`, `Lung.ShellGlobCheck`, `LungSpec.JailProtect`, `LungSpec.ProtectedPlan`, `LungSpec.ShellGlob`
- **K12** (2): `LungSpec.JnlRead`, `LungSpec.JournalOpen`

Cluster dependencies (number of import edges in parentheses; `HUB` is the hub set; library names are the vendored clusters):

- **K01** imports: HUB (10), K03 (5), K04 (1), vbm-dispatcher (10); imported by: K02 (10), K03 (4); executables: lung-check, lung-dispatch, lung-queue, lung-serve, lung-telemetry, lung-work
- **K02** imports: HUB (15), K01 (10), K03 (11), K04 (6), K05 (2), K06 (13), K07 (2), K08 (1), K09 (6), K10 (8), K11 (2), vbm-context (1), vbm-json (1), vbm-llm (1); imported by: HUB (1), K04 (2), K07 (1), K08 (1); executables: lung-agent, lung-check, lung-footprint, lung-sim
- **K03** imports: HUB (19), K01 (4), K04 (1), K06 (2), K07 (1), K09 (1), K10 (2), vbm-dispatcher (1), vbm-journal (2); imported by: HUB (1), K01 (5), K02 (11), K04 (1), K07 (1); executables: lung-agent, lung-check, lung-dispatch, lung-queue, lung-serve, lung-telemetry, lung-work
- **K04** imports: HUB (24), K02 (2), K03 (1), K06 (4), K07 (5), K08 (1), K09 (5), vbm-memory (3), vbm-work (2); imported by: HUB (2), K01 (1), K02 (6), K03 (1), K06 (2), K08 (1); executables: lung-agent, lung-check, lung-dispatch, lung-footprint, lung-judge-report, lung-orchestrate, lung-queue, lung-serve, lung-sim, lung-telemetry, lung-work
- **K05** imports: HUB (11), K09 (2); imported by: HUB (6), K02 (2), K07 (3), K08 (1), K09 (2); executables: lung-agent, lung-check, lung-dispatch, lung-footprint, lung-judge-report, lung-orchestrate, lung-queue, lung-serve, lung-sim, lung-telemetry, lung-work
- **K06** imports: HUB (21), K04 (2), K07 (3), K08 (1), K09 (1), vbm-journal (1), vbm-json (2), vbm-llm (6); imported by: HUB (4), K02 (13), K03 (2), K04 (4), K07 (1), K08 (3), K09 (1); executables: lung-agent, lung-check, lung-dispatch, lung-footprint, lung-judge-report, lung-orchestrate, lung-queue, lung-serve, lung-sim, lung-telemetry, lung-work, skeleton
- **K07** imports: HUB (16), K02 (1), K03 (1), K05 (3), K06 (1), K08 (3), vbm-work (1); imported by: HUB (3), K02 (2), K03 (1), K04 (5), K06 (3), K09 (1), K10 (1); executables: lung-agent, lung-check, lung-dispatch, lung-footprint, lung-orchestrate, lung-queue, lung-serve, lung-sim, lung-telemetry, lung-work
- **K08** imports: HUB (25), K02 (1), K04 (1), K05 (1), K06 (3), K09 (1), vbm-json (1), vbm-orchestrator (4); imported by: HUB (6), K02 (1), K04 (1), K06 (1), K07 (3), K10 (2); executables: lung-agent, lung-check, lung-dispatch, lung-footprint, lung-judge-report, lung-orchestrate, lung-queue, lung-serve, lung-sim, lung-telemetry, lung-work
- **K09** imports: HUB (13), K05 (2), K06 (1), K07 (1), vbm-context (1); imported by: HUB (1), K02 (6), K03 (1), K04 (5), K05 (2), K06 (1), K08 (1); executables: lung-agent, lung-check, lung-dispatch, lung-footprint, lung-judge-report, lung-orchestrate, lung-queue, lung-serve, lung-sim, lung-telemetry, lung-work
- **K10** imports: HUB (4), K07 (1), K08 (2), vbm-orchestrator (12), vbm-work (1); imported by: K02 (8), K03 (2); executables: lung-check, lung-orchestrate, lung-work
- **K11** imports: none; imported by: K02 (2); executables: lung-check, lung-protected
- **K12** imports: HUB (1); imported by: none; executables: none

Vendored libraries as clusters (same cohesion measure; "importer edges" are edges from other clusters into the library):

| library | modules in vendor tree | modules reached from lung | cohesion (internal/(internal+external)) | importer edges from other clusters | executables containing any |
|---|---|---|---|---|---|
| land-ledger | 4 | 1 | 0.0 | 1 | 0 |
| vbm-context | 15 | 4 | 0.571 | 3 | 11 |
| vbm-dispatcher | 12 | 7 | 0.417 | 12 | 6 |
| vbm-journal | 36 | 20 | 0.892 | 4 | 9 |
| vbm-json | 50 | 8 | 0.571 | 6 | 11 |
| vbm-llm | 42 | 13 | 0.609 | 7 | 10 |
| vbm-memory | 9 | 9 | 0.812 | 3 | 0 |
| vbm-orchestrator | 14 | 6 | 0.308 | 16 | 4 |
| vbm-work | 9 | 6 | 0.375 | 10 | 11 |

## Per executable (e)

| executable | root | closure (effective) | closure (declared) | own / vendored | in >= half of the 13 executables | mean overlap of a module* | clusters (modules) | tests naming it |
|---|---|---|---|---|---|---|---|---|
| lung-check | `Lung.Check` | 380 | 455 | 316 / 64 | 104 (27%) | 0.302 | K02 51, K01 44, K03 36, K04 30, K06 29, K10 24, K08 22, vbm-journal 20, K05 19, K07 19, HUB 18, K09 18, vbm-llm 13, vbm-json 8, vbm-dispatcher 7, vbm-orchestrator 6, vbm-work 6, K11 4, vbm-context 4, K14 1, K24 1 | 0 |
| lung-agent | `Lung.CoreMain` | 176 | 349 | 132 / 44 | 104 (59%) | 0.509 | K06 24, K04 23, K07 18, K09 17, HUB 15, vbm-journal 15, K05 13, K08 13, vbm-llm 11, vbm-json 8, K02 6, vbm-work 6, vbm-context 4, K03 1, K14 1, K24 1 | 33 |
| lung-serve | `Lung.ServeExe` | 174 | 326 | 124 / 50 | 104 (60%) | 0.545 | K01 40, K03 17, HUB 15, vbm-journal 15, K05 13, K07 11, K08 10, K09 10, vbm-llm 10, vbm-json 8, vbm-dispatcher 7, vbm-work 6, K04 4, vbm-context 4, K06 3, K24 1 | 1 |
| lung-telemetry | `Lung.TelemetryExe` | 154 | 319 | 98 / 56 | 104 (68%) | 0.59 | K03 21, vbm-journal 20, HUB 15, K05 13, K01 11, K07 11, vbm-llm 11, K08 10, K09 10, vbm-json 8, vbm-dispatcher 7, vbm-work 6, K06 4, vbm-context 4, K04 2, K24 1 | 1 |
| lung-footprint | `Lung.Footprint` | 153 | 340 | 109 / 44 | 103 (67%) | 0.568 | K06 24, K09 17, HUB 15, K07 15, vbm-journal 15, K05 13, K08 11, vbm-llm 11, vbm-json 8, K02 7, vbm-work 6, K04 5, vbm-context 4, K14 1, K24 1 | 0 |
| lung-work | `Lung.WorkExe` | 149 | 149 | 94 / 55 | 103 (69%) | 0.591 | K03 22, vbm-journal 15, HUB 14, K05 13, K07 11, K08 10, K09 10, vbm-llm 10, vbm-json 8, vbm-dispatcher 6, vbm-orchestrator 6, vbm-work 6, K04 5, K10 4, vbm-context 4, K06 3, K01 1, K24 1 | 3 |
| lung-dispatch | `Lung.DispatchExe` | 141 | 325 | 112 / 29 | 81 (57%) | 0.56 | K01 36, HUB 15, K05 13, K03 12, K08 10, K09 10, K07 9, vbm-json 8, vbm-dispatcher 7, vbm-work 6, K04 4, vbm-context 4, vbm-llm 4, K06 2, K24 1 | 0 |
| lung-orchestrate | `Lung.OrchestrateExe` | 134 | 333 | 93 / 41 | 93 (69%) | 0.568 | K08 18, K10 17, vbm-journal 15, HUB 14, K05 13, K07 10, K09 10, vbm-llm 9, K06 7, vbm-orchestrator 6, vbm-work 6, vbm-context 4, K04 2, K14 1, K24 1, vbm-json 1 | 1 |
| lung-queue | `Lung.QueueExe` | 128 | 318 | 99 / 29 | 81 (63%) | 0.6 | K01 25, HUB 15, K05 13, K03 12, K08 10, K09 10, K07 9, vbm-json 8, vbm-dispatcher 7, vbm-work 6, vbm-context 4, vbm-llm 4, K04 2, K06 2, K24 1 | 3 |
| lung-sim | `Lung.Sim` | 95 | 332 | 55 / 40 | 59 (62%) | 0.545 | K06 24, vbm-journal 15, vbm-llm 11, HUB 10, vbm-json 8, K08 6, vbm-work 5, K04 4, K09 4, K05 3, K07 2, K02 1, K24 1, vbm-context 1 | 0 |
| lung-judge-report | `Lung.JudgeReportExe` | 92 | 322 | 61 / 31 | 72 (78%) | 0.649 | K08 18, vbm-journal 15, K05 13, HUB 12, K09 10, vbm-work 6, K06 5, vbm-orchestrator 5, vbm-context 4, K04 2, K24 1, vbm-json 1 | 0 |
| lung-protected | `Lung.ProtectedExe` | 5 | 5 | 5 / 0 | 0 (0%) | 0.033 | K11 5 | 1 |
| skeleton | `Lung.Skeleton` | 2 | 317 | 2 / 0 | 0 (0%) | 0.042 | K06 2 | 0 |

\* Mean overlap of a module = the mean over the closure of (the number of OTHER executables that contain the module) / 12: 0 would mean a closure shared with nobody, 1 a closure shared with all. Column "in >= half" = modules of the closure that are in at least 7 of the 13 executables.

- **No module is in all 13 executables** (`lung-protected` is 5 modules, `skeleton` 2). **23 modules are in every one of the other 11 executables**: that is the common core a change to it rebuilds and re-tests everywhere (they are the high-share hubs plus what they import).
- The 11 real executables have between 92 and 380 modules in the closure (declared closures are 317 to 455, because the umbrella pulls the whole spec in), and 57 to 78% of each closure is in 7 or more of the 13 executables (`lung-check` 27%, because most of its 380 modules are checks nobody else contains). 97 to 99% of the modules of each of the 10 other real executables are also in at least one other executable (`lung-check`: 75%).
- `lung-protected` (cluster K11) is the one self-contained executable: 5 modules, 2 of them shared (with `lung-check` only). `skeleton` is `Lung.Skeleton` + `Lung.Runtime`; its declared closure is 317 only because `Lung.Runtime` imports the umbrella.
- Executable to test: 31 of 38 test scripts name only `lung-agent` (33 name it); `lung-queue` is named by 3, `lung-work` 3, `lung-serve`, `lung-protected`, `lung-telemetry`, `lung-orchestrate` 1 each; `test_read_many` names none. Six executables are named by no test script: `lung-check` (it is the Tier 1 gate), `lung-dispatch`, `lung-footprint`, `lung-judge-report`, `lung-sim`, `skeleton`.

## Tests by cluster (f)

`scripts/select-tests.py` and the committed `scripts/tests-map.txt` (generated from the test scripts), asked per module file. Three variants, all in `inventory.json` (`tests_by_cluster`):

1. **actual**: the selector as shipped, run on this checkout. It reports the Lean import graph **not resolved** and so selects **all 38 tests for every change to any of the 402 own modules** (402 of 402 select 38). Cause, measured: seven imports of the vendored libraries name modules whose first component is not a root of `scripts/pin-roots.txt` (`LandLedger`, `VbmDispatcherWire`, `VbmOrchestratorWire`, `VbmMemoryProofs`, `VbmJournalProofs.Witness`, `VbmWorkProofs.Outcome`, `VbmWorkProofs.Review`), and the selector falls back to "everything" when one import is unresolved. (Doubt, see below: I reproduced this by loading the selector's code on this checkout; the lander's clean checkout also needs the two generated aggregates `spec/LungSpec.lean` and `impl/Lung/Registry.lean`, which are git-ignored.)
2. **resolved**: the same selector with that fallback forced off (the generated aggregates added): what it would select if the graph resolved. The per-module count of selected tests is 4 (108 modules), 5 (15), 34 (34), 35 (1), 37 (243), 38 (1).
3. **resolved, umbrella-free**: also with the umbrellas' edges removed (the effective graph): 4 (189), 5 (36), 6 (5), 34 (83), 35 (28), 36 (2), 37 (59).

The tests are not spread by area. Every test script names a binary (`bin:lung-agent` for 33 of 38) and a change to any module in that binary's closure selects every test that runs it, so the selection is by executable, not by cluster. Union of tests selected by a change to any module of a cluster, "resolved / umbrella-free":

| cluster | modules | tests selected by a change to any module (union) | mean tests per changed module | a module selecting none |
|---|---|---|---|---|
| HUB | 18 | 37 / 37 | 36.67 / 34.61 | 0 / 0 |
| K01 | 59 | 37 / 35 | 25.85 / 17.17 | 0 / 0 |
| K02 | 52 | 37 / 34 | 8.9 / 7.46 | 0 / 0 |
| K03 | 38 | 37 / 37 | 22.39 / 14.34 | 0 / 0 |
| K04 | 36 | 37 / 37 | 32.42 / 23.44 | 0 / 0 |
| K05 | 33 | 38 / 38 | 36.03 / 17.03 | 0 / 0 |
| K06 | 32 | 38 / 38 | 27.66 / 26.81 | 0 / 0 |
| K07 | 29 | 37 / 37 | 35.76 / 23.69 | 0 / 0 |
| K08 | 27 | 37 / 37 | 32.0 / 21.63 | 0 / 0 |
| K09 | 25 | 37 / 37 | 35.44 / 25.6 | 0 / 0 |
| K10 | 25 | 37 / 5 | 14.6 / 4.16 | 0 / 0 |
| K11 | 7 | 37 / 4 | 18.14 / 4.0 | 0 / 0 |
| K12 | 2 | 37 / 4 | 37.0 / 4.0 | 0 / 0 |

Reading: with the umbrellas dropped, only K10 (5 tests), K11 (4) and K12 (4) select fewer than 30 of the 38 tests; a floor of 4 tests (`test_route`, `test_spend`, `test_task`, `test_work`) is selected by a change to ANY own module in both variants (all 61 unwired modules select exactly those 4 when umbrella-free; their map entries name `lean:*` or all executables, which I inferred, not traced). A change to a module of K01, K03, K04, K05, K06, K07, K08 or K09 selects 35 to 38 of 38 tests.
Of the 38 test scripts, 33 run `lung-agent` (31 only it), so for tests the cluster boundaries that matter are the closures of `lung-agent` (176 modules), `lung-queue`/`lung-work`/`lung-serve`/`lung-telemetry`/`lung-orchestrate`, and `lung-protected`.

## Findings

**How modular is lung's Lean today.** As a graph it is acyclic and shallow-ish (36 layers, 149 of 402 own modules in layers 0 to 3) and it already splits into clusters with cohesion 0.42 to 0.78: Louvain finds 12 clusters of 2 or more modules (365 of 402 own modules), plus 19 leaf singletons and a hub set of 18; Q = 0.55. 58% of own-module edges stay inside their cluster, 17% cross between clusters, 20% go to the 18 hubs, 6% to the vendored libraries. So the code is organised in modules (a `Foo`, `FooRead`, `FooRun`, `FooCheck` family per feature: names like `Orchestrate*`, `Dispatch*`, `Work*`, `Telemetry*`, `Judge*`, `Memory*`, `Chief*`), but those areas are not insulated: their executables and their tests are not separated by them.

**Where the overlap is.** (1) The 18 hubs, all but two of them in spec (`Actor`, `Policy`, `JsonRead`, `Outcome`, `Codec`, `Stored`, `Judge`, `JudgeRun`, `WorkItem`, `WorkRun`, `SortCore`, `Records`, `RoleGuard`, `SessionRound`, `System` and impl `Env`, `Http`, `Jnl`), have 168 inbound edges from 13 other sets; 13 of the 18 are in 9 or more executables, 9 in 11 of 13. A change to a hub module selects (resolved, umbrella-free) 34.6 of 38 tests on average. (2) The wider common core: 23 modules in all 11 real executables, and 57 to 78% of each executable's closure (27% for `lung-check`) in at least 7 executables; mean overlap of a module is 0.51 to 0.65 for every executable but `lung-check` (0.30). (3) The umbrellas: the declared graph makes every executable that imports `LungSpec` (45 impl modules) contain all 248 spec modules (declared closures 317 to 455 against effective 92 to 380). (4) The selector itself: it currently selects all 38 tests for any Lean change (variant 1).

**Which clusters are near-natural areas** (few cross edges, few executables, few tests; measured, not yet proposed):
- **K11** (jail protection: `JailProtect`, `ProtectedPlan`, `ShellGlob`, `ProtectedMain/Exe` + 2 checks): 7 modules, cohesion 0.78, imports nothing but the toolchain, imported only by `lung-check`'s K02 suites, 1 executable of its own (`lung-protected`, 5 modules); a change selects 4 tests.
- **K10** (orchestrate: `Orchestrate*`, `AgentEnd`, `CallTotals`, `LanderSteps`): 25 modules, cohesion 0.54, imported only by the checks (K02) and by K03 (the work executable), 3 executables (`lung-orchestrate`, `lung-work`, `lung-check`), 12 of its 20 outbound edges go to the vendored `vbm-orchestrator`; a change selects 5 tests. It is the one large cluster with a small footprint.
- **K01** (pool, dispatch, serve, fleet view): 59 modules, cohesion 0.73 (highest of the large ones), imports 4 clusters and the vendored `vbm-dispatcher`, imported by 2 (K02 checks and K03), in 6 executables; a change selects 35 of 38 tests (it is reached by `lung-serve`/`lung-queue`/`lung-work`, whose tests run `lung-agent`).
- **K05** (chief and steward plans, say/settle/show, tools): cohesion 0.66, but 14 of its 33 modules are unwired, it is imported by 5 clusters and sits in 11 executables through the hubs it uses; its structure is that of a feature, its reach is not.
- Not areas: **K02** is the check layer (42 of its 52 modules are `*Check`; it imports 14 clusters and is imported by 4), and **K06 to K09** (transport, persistence/session, judge, agent core) have cohesion 0.42 to 0.46 and 7 to 8 neighbours each: they are cut through by the hub set and by each other, so a boundary drawn around any one of them crosses many edges.
- Vendored libraries that are tight inside lung's use: `vbm-journal` (0.89) and `vbm-memory` (0.81). Those with many edges in from lung and low internal cohesion: `vbm-orchestrator` (0.31, 16 importer edges), `vbm-work` (0.38, 10) and `vbm-dispatcher` (0.42, 12): lung reaches into parts of them.

## What I doubt (not checked)

- Cluster boundaries come from one run of Louvain at resolution 1; another method or resolution would move the smaller clusters (the 12 are stable in size order but I did not run a sensitivity check). The labels are mine.
- The selector result "all 38 tests for any Lean change" is from loading `scripts/select-tests.py` on this checkout with the two git-ignored generated aggregates present; I did not run the lander. If the lander's tree resolves differently, variant 2 or 3 is the real behaviour.
- The 4-test floor's cause (`lean:*` in the test scripts' text) is inferred from the map, not traced.
- Ages are days from the first commit that added a file, with `--no-renames`; a file moved by `git mv` would look newer. The repository is 21 days old, so "how old" is bounded by 20 days.
- Vendored closure follows only modules reached from lung's own, and takes a module of the same name once across libraries (`vbm-simd` is therefore 0 reached here); `Lean.Data.Json` is counted as a toolchain import.
- `vbm-*` copies of the landing tool (`.land/tool/lean`) inside vendored libraries were treated as one `LandLedger`.
