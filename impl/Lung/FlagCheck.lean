import Lean

/-! # FlagCheck: typed boolean-switch signature, unwired-spec import-closure, and env-registry check (decision 0081, I-10 rf-check-1 & rf-check-2)

Purely structural, zero-prose-heuristic enforcement of decision 0081 ("No feature flags"):
1. **Typed boolean-switch signature check**: scans compiled `LungSpec` and `Lung` definitions for
   boolean switch decoder types (`Option String → Bool`, `Option String → Option Bool`,
   `String → IO Bool`, `Json → Bool`, `Json → String → Except _ Bool`) outside a closed
   allowlist of legitimate non-flag predicates and harness seams.
2. **Unwired-spec import-closure check**: computes the transitive import closure of all shipped
   binary roots (excluding the generated umbrella `LungSpec`) and reports any `LungSpec.*`
   module with executable `def`s outside that closure (excluding `LungSpec.Ledger`,
   `LungSpec.Laws`, and `LungSpec.Liveness`) unless explicitly allowed as the single
   in-flight branch-by-abstraction spec.
3. **Typed `IO.getEnv` / `LUNG_*` `Data`/`HarnessSeam` registry check**: extracts `IO.getEnv`
   string/constant arguments from compiled `Lung` / `LungSpec` definitions and `LUNG_*` reads
   (`$LUNG_*`, `${LUNG_*}`, `os.environ`, `os.getenv`) from `scripts/`, and reports any variable
   not in the closed `Data`/`HarnessSeam` registry (`defaultEnvRegistry`).

Subcommands (dispatched via `Lung.CheckRunner`):
  `lung-check --flag-check [--report] [--json] [--allow-switch NAME]... [--allow-unwired MOD]... [--allow-env VAR]...`
  `lung-check --bool-switches [--report] [--json] [--allow-switch NAME]...`
  `lung-check --unwired-spec [--report] [--json] [--allow-unwired MOD]...`

`def selfTest : IO UInt32` is auto-registered by `scripts/gen-aggregates.sh` into `Lung.Registry`. -/
namespace Lung.FlagCheck

open Lean

/-- Shipped executable entry-point modules (from `lakefile.lean`). -/
def shippedRoots : List Name :=
  [ `Lung.CoreMain
  , `Lung.OrchestrateExe
  , `Lung.QueueExe
  , `Lung.StewardExe
  , `Lung.WorkExe
  , `Lung.ServeExe
  , `Lung.DispatchExe
  , `Lung.ProtectedExe
  , `Lung.JudgeReportExe
  , `Lung.TelemetryExe
  , `Lung.OnboardExe
  ]

/-- Spec modules excluded from the unwired-spec check: the generated umbrella (`LungSpec`),
the generated obligation register (`LungSpec.Ledger`), and theorem-only proof modules (`Laws`, `Liveness`). -/
def excludedSpecModules : List Name :=
  [ `LungSpec
  , `LungSpec.Ledger
  , `LungSpec.Laws
  , `LungSpec.Liveness
  ]

/-- Closed allowlist of legitimate non-flag predicates and harness seams whose Lean type
happens to match one of the boolean-switch signatures. -/
def defaultAllowSwitches : List Name :=
  [ `Lung.Jnl.writerLive
  , `Lung.WorkMain.executable?
  , `Lung.WorkMain.exists?
  , `LungSpec.BlockedDigestWake.isBlockedDigestWake
  , `LungSpec.HostGw.hostGwValid
  , `LungSpec.HostProfileDb.needsHostnameLookup
  , `LungSpec.JailProtect.ownList
  , `LungSpec.McpClient.mcpToolValid
  , `LungSpec.MemoryTools.docListValid
  , `LungSpec.MemoryTools.docReadValid
  , `LungSpec.MemoryTools.docWriteValid
  , `LungSpec.MemoryTools.retainValid
  , `LungSpec.MemoryTools.searchValid
  , `LungSpec.OrchestrateMainRead.bool
  , `LungSpec.PlanWaveSubmit.isPlanWaveTaskKind
  , `LungSpec.PoolRowsRead.flag
  , `LungSpec.ReviewTool.validJson
  , `LungSpec.ScratchSweep.pidActiveOfStat
  , `LungSpec.ServeRead.isStewardWakeBody
  , `LungSpec.ServeRun.goneOf
  , `LungSpec.StewardAllowanceWake.isAllowanceWake
  , `LungSpec.StewardHostRollWake.isBinaryLandedWake
  , `LungSpec.StewardHostRollWake.isHostRollApprovedWake
  , `LungSpec.StewardHostRollWake.isHostRollWake
  , `LungSpec.StewardHygieneWake.isHygieneWake
  , `LungSpec.StewardOnboardWake.isOnboardWake
  , `LungSpec.StewardRun.Deadlock.isLeaseLapsedOutcomeJson
  , `LungSpec.StewardRun.Deadlock.isSetupStepTimeoutJson
  , `LungSpec.StewardRun.RedMain.isKeptPatchWake
  , `LungSpec.StewardRun.RedMain.isRedMainWake
  , `LungSpec.StewardRun.isLeaseLapsedOutcomeJson
  , `LungSpec.StewardRun.isSetupStepTimeoutJson
  , `LungSpec.StewardRun.isStewardWakeBody
  , `LungSpec.ToolPorts.dbQueryValid
  , `LungSpec.ToolPorts.pyValid
  , `LungSpec.ToolPorts.recallValid
  , `LungSpec.WorkRun.isObj
  ]

/-- Non-flag classification for environment variables read by `Lung` (`IO.getEnv`) or `scripts/` (`LUNG_*`).
Active feature-flag switches are intentionally excluded so `--flag-check` refuses them until retired. -/
inductive EnvKind where
  | data
  | harnessSeam
  deriving DecidableEq, Repr

def EnvKind.label : EnvKind → String
  | .data => "Data"
  | .harnessSeam => "HarnessSeam"

structure EnvEntry where
  name : String
  kind : EnvKind
  deriving DecidableEq, Repr

/-- Closed typed registry of legitimate non-flag `Data` and `HarnessSeam` environment variables. -/
def defaultEnvRegistry : List EnvEntry :=
  [ -- Standard OS / toolchain / Postgres / provider variables read via `IO.getEnv`
    { name := "HOME", kind := .data }
  , { name := "LAKE_CACHE_DIR", kind := .data }
  , { name := "OPENROUTER_API_KEY", kind := .data }
  , { name := "PATH", kind := .data }
  , { name := "PGCONNECT_TIMEOUT", kind := .data }
  , { name := "PGPASSFILE", kind := .data }
  , { name := "PGSSLMODE", kind := .data }
  , { name := "TMPDIR", kind := .data }
  , { name := "USER", kind := .data }
    -- `LUNG_*` Data: paths, credentials, endpoints, models, limits (docs/limits.md), host/route/DB/run config
  , { name := "LUNG_AGENT_KIND", kind := .data }
  , { name := "LUNG_API_KEY", kind := .data }
  , { name := "LUNG_AUTH_PROFILE", kind := .data }
  , { name := "LUNG_BASE_URL", kind := .data }
  , { name := "LUNG_BROKER_TOKEN", kind := .data }
  , { name := "LUNG_BROKER_URL", kind := .data }
  , { name := "LUNG_FINDING_BROKER_PROJECT", kind := .data }
  , { name := "LUNG_FINDING_BROKER_URL", kind := .data }
  , { name := "LUNG_FINDING_BROKER_TOKEN", kind := .data }
  , { name := "LUNG_BUDGET", kind := .data }
  , { name := "LUNG_CALLS_PER_HOUR", kind := .data }
  , { name := "LUNG_CLAIM_FROM", kind := .data }
  , { name := "LUNG_CLICKHOUSE_DATABASE", kind := .data }
  , { name := "LUNG_CLICKHOUSE_ENDPOINT", kind := .data }
  , { name := "LUNG_CLICKHOUSE_PASSWORD", kind := .data }
  , { name := "LUNG_CLICKHOUSE_USER", kind := .data }
  , { name := "LUNG_CREDENTIAL_FILE", kind := .data }
  , { name := "LUNG_DEPTH", kind := .data }
  , { name := "LUNG_GATE_CACHE", kind := .data }
  , { name := "LUNG_HOME", kind := .data }
  , { name := "LUNG_HOST", kind := .data }
  , { name := "LUNG_HOST_GW_TOKEN", kind := .data }
  , { name := "LUNG_HOST_GW_URL", kind := .data }
  , { name := "LUNG_HOST_PROFILE", kind := .data }
  , { name := "LUNG_IMAGE_DIGEST", kind := .data }
  , { name := "LUNG_INBOX", kind := .data }
  , { name := "LUNG_INSTANCE", kind := .data }
  , { name := "LUNG_JAIL_MODE", kind := .data }
  , { name := "LUNG_JAIL_PROTECT", kind := .data }
  , { name := "LUNG_JAIL_WORK_RO", kind := .data }
  , { name := "LUNG_JOURNAL", kind := .data }
  , { name := "LUNG_JUDGE_GATE_FLOORS", kind := .data }
  , { name := "LUNG_KEEP_RUN", kind := .data }
  , { name := "LUNG_LAND_REPO", kind := .data }
  , { name := "LUNG_LAND_TOKEN", kind := .data }
  , { name := "LUNG_LOOP_UNIT", kind := .data }
  , { name := "LUNG_MCP_SERVERS", kind := .data }
  , { name := "LUNG_MEMORY_PROFILE", kind := .data }
  , { name := "LUNG_MESH", kind := .data }
  , { name := "LUNG_MICROVM_ID", kind := .data }
  , { name := "LUNG_MICROVM_NESTED_BWRAP", kind := .data }
  , { name := "LUNG_MICROVM_USER", kind := .data }
  , { name := "LUNG_MICROVM_WALL_SECONDS", kind := .data }
  , { name := "LUNG_MIGRATE_URL", kind := .data }
  , { name := "LUNG_MODEL", kind := .data }
  , { name := "LUNG_MODEL_VALIDATOR", kind := .data }
  , { name := "LUNG_OAUTH_DIR", kind := .data }
  , { name := "LUNG_ORIENT_FILES", kind := .data }
  , { name := "LUNG_POOL", kind := .data }
  , { name := "LUNG_POOL_BIN", kind := .data }
  , { name := "LUNG_POOL_DB", kind := .data }
  , { name := "LUNG_POOL_HOST", kind := .data }
  , { name := "LUNG_POOL_PORT", kind := .data }
  , { name := "LUNG_POOL_PSQL", kind := .data }
  , { name := "LUNG_POOL_USER", kind := .data }
  , { name := "LUNG_PROJECT", kind := .data }
  , { name := "LUNG_PROVIDER", kind := .data }
  , { name := "LUNG_PY_TIMEOUT_MS", kind := .data }
  , { name := "LUNG_R2_ACCESS_KEY_ID", kind := .data }
  , { name := "LUNG_R2_BUCKET", kind := .data }
  , { name := "LUNG_R2_SECRET_ACCESS_KEY", kind := .data }
  , { name := "LUNG_R2_SESSION_TOKEN", kind := .data }
  , { name := "LUNG_REPO", kind := .data }
  , { name := "LUNG_REPORT_FILE", kind := .data }
  , { name := "LUNG_REQUIRE_PATTERN", kind := .data }
  , { name := "LUNG_ROLE", kind := .data }
  , { name := "LUNG_ROLL_MIGRATE", kind := .data }
  , { name := "LUNG_ROLL_POLL_S", kind := .data }
  , { name := "LUNG_ROLL_SCRIPT", kind := .data }
  , { name := "LUNG_RUN_ID", kind := .data }
  , { name := "LUNG_SCOREBOARD_SERIES", kind := .data }
  , { name := "LUNG_STEWARD_GATE_FLOORS", kind := .data }
  , { name := "LUNG_STEWARD_GATE_POLICY", kind := .data }
  , { name := "LUNG_STEWARD_SHADOW_INBOX", kind := .data }
  , { name := "LUNG_TASK_BIN", kind := .data }
  , { name := "LUNG_TASK_JOURNALS", kind := .data }
  , { name := "LUNG_TASK_LAUNCH", kind := .data }
  , { name := "LUNG_TASK_PATH", kind := .data }
  , { name := "LUNG_TASK_REPO", kind := .data }
  , { name := "LUNG_TASK_RO", kind := .data }
  , { name := "LUNG_TASK_VERIFY", kind := .data }
  , { name := "LUNG_TICK_DEADLINE_S", kind := .data }
  , { name := "LUNG_TIER1_TIMES", kind := .data }
  , { name := "LUNG_VALIDATOR_MODEL", kind := .data }
  , { name := "LUNG_VERIFY", kind := .data }
  , { name := "LUNG_VERIFY_ROUNDS", kind := .data }
  , { name := "LUNG_WORKDIR", kind := .data }
    -- `LUNG_*` HarnessSeam: explicit test boundary substitutions, mock/test dirs, gate harness seams
  , { name := "LUNG_GATE_BASE", kind := .harnessSeam }
  , { name := "LUNG_GATE_INNER", kind := .harnessSeam }
  , { name := "LUNG_GATE_JUDGE", kind := .harnessSeam }
  , { name := "LUNG_GATE_TIER1", kind := .harnessSeam }
  , { name := "LUNG_GATE_TIER1_TIMEOUT", kind := .harnessSeam }
  , { name := "LUNG_MOCK_SQL", kind := .harnessSeam }
  , { name := "LUNG_REQUIRE_CHANGE", kind := .harnessSeam }
  , { name := "LUNG_TEST_HOME", kind := .harnessSeam }
  , { name := "LUNG_TEST_JOURNAL", kind := .harnessSeam }
  , { name := "LUNG_TEST_SEED_DIR", kind := .harnessSeam }
  , { name := "LUNG_TEST_STATE_DIR", kind := .harnessSeam }
  , { name := "LUNG_TEST_WORKDIR", kind := .harnessSeam }
  ]

/-- Match any JSON value type used in `LungSpec` / `Lung`. -/
def isJsonType (e : Expr) : Bool :=
  e == mkConst `Lean.Json || e == mkConst `LeanJson.Compat.Json || e == mkConst `LeanJson.Value

/-- Classify a definition's type `Expr` if it matches a boolean-switch decoder signature. -/
def classifyBoolSwitch (e : Expr) : Option String :=
  match e with
  | .forallE _ dom body _ =>
    if body.hasLooseBVars then none
    else
      let optStr := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
      let optBool := mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)
      if dom == optStr && body == mkConst ``Bool then
        some "Option String -> Bool"
      else if dom == optStr && body == optBool then
        some "Option String -> Option Bool"
      else if dom == mkConst ``String && body == mkApp (mkConst ``IO) (mkConst ``Bool) then
        some "String -> IO Bool"
      else if isJsonType dom && body == mkConst ``Bool then
        some "Json -> Bool"
      else if isJsonType dom then
        match body with
        | .forallE _ dom2 body2 _ =>
          if !body2.hasLooseBVars && dom2 == mkConst ``String &&
              body2.isAppOfArity `Except 2 && body2.appArg! == mkConst ``Bool then
            some "Json -> String -> Except _ Bool"
          else none
        | _ => none
      else none
  | _ => none

/-- A definition whose type matched a boolean-switch decoder signature. -/
structure SwitchHit where
  name : Name
  modName : Name
  sigKind : String
  deriving DecidableEq, Repr

/-- An unwired `LungSpec.*` module with executable `def`s. -/
structure UnwiredSpecHit where
  modName : Name
  defCount : Nat
  deriving DecidableEq, Repr

/-- An environment variable read discovered in `Lung`/`LungSpec` (`IO.getEnv`) or `scripts/` (`LUNG_*`). -/
structure EnvHit where
  name : String
  source : String
  kind : String
  deriving DecidableEq, Repr

/-- Resolve a string literal or a constant whose value is a string literal. -/
def resolveStrLit (resolveConst : Name → Option Expr) : Expr → Option String
  | .lit (.strVal s) => some s
  | .const n _ =>
    match resolveConst n with
    | some (.lit (.strVal s)) => some s
    | _ => none
  | .mdata _ inner => resolveStrLit resolveConst inner
  | _ => none

/-- Collect all string arguments passed to `IO.getEnv` within `e`. -/
partial def extractGetEnvFromExpr (resolveConst : Name → Option Expr) (e : Expr) : List String :=
  match e with
  | .app fn arg =>
    let rest := extractGetEnvFromExpr resolveConst fn ++ extractGetEnvFromExpr resolveConst arg
    match fn.getAppFn with
    | .const n _ =>
      if n == ``IO.getEnv then
        match resolveStrLit resolveConst arg with
        | some s => s :: rest
        | none => rest
      else rest
    | _ => rest
  | .lam _ dom body _ => extractGetEnvFromExpr resolveConst dom ++ extractGetEnvFromExpr resolveConst body
  | .forallE _ dom body _ => extractGetEnvFromExpr resolveConst dom ++ extractGetEnvFromExpr resolveConst body
  | .letE _ ty val body _ =>
    extractGetEnvFromExpr resolveConst ty ++ extractGetEnvFromExpr resolveConst val ++ extractGetEnvFromExpr resolveConst body
  | .mdata _ inner => extractGetEnvFromExpr resolveConst inner
  | .proj _ _ inner => extractGetEnvFromExpr resolveConst inner
  | _ => []

/-- Collect `IO.getEnv` hits from `env` for `LungSpec.*` and `Lung.*` modules. -/
def collectGetEnvInEnv (env : Environment) (seenPairs : List (String × String)) :
    List EnvHit × List (String × String) := Id.run do
  let resolveConst (n : Name) : Option Expr :=
    (env.find? n).bind (·.value?)
  let mut hits : List EnvHit := []
  let mut seen := seenPairs
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if m.getRoot != `LungSpec && m.getRoot != `Lung then continue
    let some val := ci.value? | continue
    for varName in extractGetEnvFromExpr resolveConst val do
      let key := (varName, m.toString)
      if !seen.contains key then
        seen := key :: seen
        hits := { name := varName, source := m.toString, kind := "IO.getEnv" } :: hits
  pure (hits, seen)

private def isEnvIdentChar (c : Char) : Bool :=
  (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'

/-- Extract `LUNG_*` environment variable names from a single non-comment script line:
`$LUNG_*`, `${LUNG_*}`, `os.environ["LUNG_*"]`, `os.environ.get("LUNG_*")`, `os.getenv("LUNG_*")`. -/
def extractScriptLungEnvsLine (line : String) : List String := Id.run do
  let trimmed := line.trimAsciiStart.toString
  if trimmed.startsWith "#" then return []
  let cs := line.toList
  let n := cs.length
  let rec takeIdent (xs : List Char) (acc : List Char) : List Char × List Char :=
    match xs with
    | c :: rest => if isEnvIdentChar c then takeIdent rest (c :: acc) else (acc.reverse, xs)
    | [] => (acc.reverse, [])
  let matchPrefixAt (xs : List Char) (pfx : String) : Option (List Char) :=
    let pfxCs := pfx.toList
    if xs.take pfxCs.length == pfxCs then some (xs.drop pfxCs.length) else none
  let mut out : List String := []
  let mut cur := cs
  let mut i := 0
  while i < n do
    match cur with
    | [] => break
    | '$' :: '{' :: rest =>
      match matchPrefixAt rest "LUNG_" with
      | some afterPfx =>
        let (ident, _) := takeIdent afterPfx []
        if !ident.isEmpty then
          out := ("LUNG_" ++ String.ofList ident) :: out
      | none => pure ()
    | '$' :: rest =>
      match matchPrefixAt rest "LUNG_" with
      | some afterPfx =>
        let (ident, _) := takeIdent afterPfx []
        if !ident.isEmpty then
          out := ("LUNG_" ++ String.ofList ident) :: out
      | none => pure ()
    | _ =>
      let pyPrefixes :=
        [ "os.environ[\"", "os.environ['"
        , "os.environ.get(\"", "os.environ.get('"
        , "os.getenv(\"", "os.getenv('"
        ]
      for pfx in pyPrefixes do
        if let some afterQuote := matchPrefixAt cur pfx then
          if let some afterPfx := matchPrefixAt afterQuote "LUNG_" then
            let (ident, rem) := takeIdent afterPfx []
            if !ident.isEmpty then
              match rem with
              | '"' :: _ | '\'' :: _ => out := ("LUNG_" ++ String.ofList ident) :: out
              | _ => pure ()
    cur := cur.drop 1
    i := i + 1
  pure out.reverse

/-- Extract unique `LUNG_*` environment variable names from script text. -/
def extractScriptLungEnvs (text : String) : List String := Id.run do
  let mut seen : List String := []
  for line in text.splitOn "\n" do
    for name in extractScriptLungEnvsLine line do
      if !seen.contains name then
        seen := name :: seen
  pure seen.reverse

/-- Recursively collect `LUNG_*` environment variable reads from all files under `scriptsDir`. -/
partial def collectLungEnvInScripts (scriptsDir : System.FilePath := "scripts") : IO (List EnvHit) := do
  if !(← scriptsDir.isDir) then return []
  let mut hits : List EnvHit := []
  let rec walk (dir : System.FilePath) (acc : List EnvHit) : IO (List EnvHit) := do
    let mut out := acc
    for entry in ← dir.readDir do
      let p := entry.path
      if ← p.isDir then
        out ← walk p out
      else
        let text? ← (some <$> IO.FS.readFile p).catchExceptions fun _ => pure none
        if let some text := text? then
          for name in extractScriptLungEnvs text do
            out := { name, source := p.toString, kind := "script" } :: out
    pure out
  hits ← walk scriptsDir hits
  pure hits

/-- Filter env hits against the typed `Data`/`HarnessSeam` registry and explicit `--allow-env` names. -/
def unlistedEnvHits (registry : List EnvEntry) (allow : List String) (hits : List EnvHit) : List EnvHit :=
  let regNames := registry.map (·.name)
  hits.filter fun h => !regNames.contains h.name && !allow.contains h.name

/-- Direct imports of module `m` in `env`. -/
def importsOf (env : Environment) (m : Name) : List Name :=
  match env.header.moduleNames.findIdx? (· == m) with
  | some i => (env.header.moduleData[i]!.imports.map (·.module)).toList
  | none => []

/-- Transitive import closure over a pure adjacency list `adj`, excluding `LungSpec` umbrella expansion. -/
partial def closurePure (adj : Name → List Name) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | m :: rest =>
    if seen.contains m then closurePure adj rest seen
    else if m == `LungSpec then closurePure adj rest (seen.insert m)
    else closurePure adj (adj m ++ rest) (seen.insert m)

/-- Pure unwired-spec computation over a list of `(moduleName, defCount)` pairs and wired module set. -/
def findUnwiredSpecs (allSpecDefs : List (Name × Nat)) (wired : NameSet) : List UnwiredSpecHit :=
  let hits := allSpecDefs.filterMap fun (m, defs) =>
    if m.getRoot != `LungSpec || excludedSpecModules.contains m then none
    else if wired.contains m || defs == 0 then none
    else some { modName := m, defCount := defs }
  (hits.toArray.qsort (fun a b => a.modName.toString < b.modName.toString)).toList

/-- Filter switch hits against an allowlist. -/
def unlistedSwitchHits (allow : List Name) (hits : List SwitchHit) : List SwitchHit :=
  hits.filter (fun h => !allow.contains h.name)

/-- Filter unwired-spec hits against an allowlist. -/
def unlistedUnwiredHits (allow : List Name) (hits : List UnwiredSpecHit) : List UnwiredSpecHit :=
  hits.filter (fun h => !allow.contains h.modName)

/-- Collect boolean-switch hits from `env` for `LungSpec.*` and `Lung.*` modules. -/
def collectSwitchesInEnv (env : Environment) (seenNames : NameSet) : List SwitchHit × NameSet := Id.run do
  let mut hits : List SwitchHit := []
  let mut seen := seenNames
  for (n, ci) in env.constants.toList do
    if n.isInternal || seen.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if m.getRoot != `LungSpec && m.getRoot != `Lung then continue
    if let some kind := classifyBoolSwitch ci.type then
      seen := seen.insert n
      hits := { name := n, modName := m, sigKind := kind } :: hits
  pure (hits, seen)

/-- Non-internal `def` count per `LungSpec.*` module in `env`. -/
def collectSpecDefCounts (env : Environment) : List (Name × Nat) := Id.run do
  let mut counts : Std.HashMap Nat Nat := {}
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if m.getRoot != `LungSpec then continue
    match ci with
    | .defnInfo _ => counts := counts.insert idx.toNat (counts.getD idx.toNat 0 + 1)
    | _ => pure ()
  let mut out : List (Name × Nat) := []
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot == `LungSpec then
      out := (m, counts.getD i 0) :: out
  pure out

/-- Initialize Lean search path including `.lake/build/lib/lean` and vendored packages when `LEAN_PATH` is unset. -/
def initRepoSearchPath (repo : System.FilePath := ".") : IO Unit := do
  let mut extra : SearchPath := []
  let rootLib := repo / ".lake" / "build" / "lib" / "lean"
  if ← rootLib.pathExists then extra := extra ++ [rootLib]
  let landLib := repo / ".land" / "tool" / "lean" / ".lake" / "build" / "lib" / "lean"
  if ← landLib.pathExists then extra := extra ++ [landLib]
  let vendorDir := repo / "vendor"
  if ← vendorDir.isDir then
    for entry in ← vendorDir.readDir do
      let vLib := entry.path / ".lake" / "build" / "lib" / "lean"
      if ← vLib.pathExists then extra := extra ++ [vLib]
  initSearchPath (← findSysroot) extra

inductive Mode where
  | both
  | boolSwitches
  | unwiredSpec
  deriving DecidableEq, Repr

structure CliOpts where
  mode : Mode := .both
  reportOnly : Bool := false
  json : Bool := false
  allowSwitches : List Name := []
  allowUnwired : List Name := []
  allowEnvs : List String := []
  deriving DecidableEq, Repr

def parseFlagCheckArgs (mode : Mode) : List String → Except String CliOpts
  | [] => .ok { mode }
  | "--report" :: rest => do
    let o ← parseFlagCheckArgs mode rest
    pure { o with reportOnly := true }
  | "--json" :: rest => do
    let o ← parseFlagCheckArgs mode rest
    pure { o with json := true }
  | "--allow-switch" :: s :: rest => do
    let o ← parseFlagCheckArgs mode rest
    pure { o with allowSwitches := s.toName :: o.allowSwitches }
  | ["--allow-switch"] => .error "--allow-switch requires a definition name"
  | "--allow-unwired" :: m :: rest => do
    let o ← parseFlagCheckArgs mode rest
    pure { o with allowUnwired := m.toName :: o.allowUnwired }
  | ["--allow-unwired"] => .error "--allow-unwired requires a module name"
  | "--allow-env" :: v :: rest => do
    let o ← parseFlagCheckArgs mode rest
    pure { o with allowEnvs := v :: o.allowEnvs }
  | ["--allow-env"] => .error "--allow-env requires an environment variable name"
  | arg :: _ => .error s!"unknown flag-check option: {arg}"

def modeLabel : Mode → String
  | .both => "flag-check"
  | .boolSwitches => "bool-switches"
  | .unwiredSpec => "unwired-spec"

def switchHitJson (h : SwitchHit) : Json :=
  Json.mkObj
    [ ("name", Json.str h.name.toString)
    , ("module", Json.str h.modName.toString)
    , ("signature", Json.str h.sigKind)
    ]

def unwiredHitJson (h : UnwiredSpecHit) : Json :=
  Json.mkObj
    [ ("module", Json.str h.modName.toString)
    , ("defs", Json.num h.defCount)
    ]

def envHitJson (h : EnvHit) : Json :=
  Json.mkObj
    [ ("name", Json.str h.name)
    , ("source", Json.str h.source)
    , ("kind", Json.str h.kind)
    ]

def runCli (mode : Mode) (args : List String) : IO UInt32 := do
  let opts ← match parseFlagCheckArgs mode args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"lung-check {modeLabel mode}: {e}"
      return 2
  initRepoSearchPath "."
  let runSwitches := opts.mode == .both || opts.mode == .boolSwitches
  let runUnwired := opts.mode == .both || opts.mode == .unwiredSpec
  let runEnvs := opts.mode == .both

  let mut wiredSpec : NameSet := {}
  let mut switchHits : List SwitchHit := []
  let mut seenSwitchNames : NameSet := {}
  let mut envHits : List EnvHit := []
  let mut seenEnvPairs : List (String × String) := []

  for root in shippedRoots do
    let env ← importModules #[{ module := root }] {}
    if runUnwired then
      let cl := closurePure (importsOf env) [root] {}
      for m in cl.toList do
        if m.getRoot == `LungSpec && m != `LungSpec then
          wiredSpec := wiredSpec.insert m
    if runSwitches then
      let (hs, seen') := collectSwitchesInEnv env seenSwitchNames
      switchHits := switchHits ++ hs
      seenSwitchNames := seen'
    if runEnvs then
      let (ehs, seenE') := collectGetEnvInEnv env seenEnvPairs
      envHits := envHits ++ ehs
      seenEnvPairs := seenE'

  let envSpec ← importModules #[{ module := `LungSpec }] {}
  if runSwitches || runEnvs then
    if runSwitches then
      let (hs, seen') := collectSwitchesInEnv envSpec seenSwitchNames
      switchHits := switchHits ++ hs
      seenSwitchNames := seen'
    if runEnvs then
      let (ehs, seenE') := collectGetEnvInEnv envSpec seenEnvPairs
      envHits := envHits ++ ehs
      seenEnvPairs := seenE'
    let envLung ← importModules #[{ module := `Lung }] {}
    if runSwitches then
      let (hs2, _) := collectSwitchesInEnv envLung seenSwitchNames
      switchHits := switchHits ++ hs2
    if runEnvs then
      let (ehs2, _) := collectGetEnvInEnv envLung seenEnvPairs
      envHits := envHits ++ ehs2

  if runEnvs then
    let scriptEnvs ← collectLungEnvInScripts "scripts"
    envHits := envHits ++ scriptEnvs

  let sortedSwitches :=
    (switchHits.toArray.qsort (fun a b => a.name.toString < b.name.toString)).toList
  let unwiredHits :=
    if runUnwired then findUnwiredSpecs (collectSpecDefCounts envSpec) wiredSpec else []
  let sortedEnvs :=
    (envHits.toArray.qsort (fun a b =>
      if a.name != b.name then a.name < b.name
      else if a.source != b.source then a.source < b.source
      else a.kind < b.kind)).toList

  let badSwitches :=
    if runSwitches then unlistedSwitchHits (defaultAllowSwitches ++ opts.allowSwitches) sortedSwitches else []
  let badUnwired :=
    if runUnwired then unlistedUnwiredHits opts.allowUnwired unwiredHits else []
  let badEnvs :=
    if runEnvs then unlistedEnvHits defaultEnvRegistry opts.allowEnvs sortedEnvs else []
  let ok := opts.reportOnly || (badSwitches.isEmpty && badUnwired.isEmpty && badEnvs.isEmpty)

  if opts.json then
    let j := Json.mkObj
      [ ("ev", Json.str "flag_check")
      , ("mode", Json.str (modeLabel opts.mode))
      , ("switches", Json.arr (sortedSwitches.map switchHitJson).toArray)
      , ("unlistedSwitches", Json.arr (badSwitches.map switchHitJson).toArray)
      , ("unwiredSpecs", Json.arr (unwiredHits.map unwiredHitJson).toArray)
      , ("unlistedUnwired", Json.arr (badUnwired.map unwiredHitJson).toArray)
      , ("envReads", Json.arr (sortedEnvs.map envHitJson).toArray)
      , ("unlistedEnvs", Json.arr (badEnvs.map envHitJson).toArray)
      , ("ok", Json.bool ok)
      ]
    IO.println j.compress
  else
    if runSwitches then
      IO.println s!"flag-check: bool-switches={sortedSwitches.length} unlisted={badSwitches.length}"
      for h in badSwitches do
        IO.println s!"  unlisted-switch: {h.name} ({h.modName}) : {h.sigKind}"
    if runUnwired then
      IO.println s!"flag-check: unwired-specs={unwiredHits.length} unlisted={badUnwired.length}"
      for h in badUnwired do
        IO.println s!"  unlisted-unwired: {h.modName} ({h.defCount} defs)"
    if runEnvs then
      IO.println s!"flag-check: env-reads={sortedEnvs.length} unlisted={badEnvs.length}"
      for h in badEnvs do
        IO.println s!"  unlisted-env: {h.name} ({h.source}) [{h.kind}]"

  return if ok then 0 else 1

/-- Offline self-test for `lung-check` registry (`scripts/gen-aggregates.sh`): proves both positive
and negative cases for boolean-switch signature matching, allowlist filtering, unwired-spec
import-closure calculation, `IO.getEnv` / script `LUNG_*` env-registry checks, and CLI argument parsing. -/
def selfTest : IO UInt32 := do
  let badRef ← IO.mkRef 0
  let check (cond : Bool) (msg : String) : IO Unit := do
    unless cond do
      IO.eprintln s!"flag-check selfTest FAIL: {msg}"
      badRef.modify (· + 1)

  let strTy := mkConst ``String
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let optStr := mkApp (mkConst ``Option [.zero]) strTy
  let optBool := mkApp (mkConst ``Option [.zero]) boolTy
  let optNat := mkApp (mkConst ``Option [.zero]) natTy
  let ioBool := mkApp (mkConst ``IO) boolTy
  let leanJson := mkConst `Lean.Json
  let compatJson := mkConst `LeanJson.Compat.Json
  let valueJson := mkConst `LeanJson.Value
  let exceptStrBool := mkApp2 (mkConst ``Except [.zero, .zero]) strTy boolTy

  -- Positive boolean-switch signature checks
  check (classifyBoolSwitch (mkForall `_ .default optStr boolTy) == some "Option String -> Bool")
    "Option String -> Bool must match"
  check (classifyBoolSwitch (mkForall `_ .default optStr optBool) == some "Option String -> Option Bool")
    "Option String -> Option Bool must match"
  check (classifyBoolSwitch (mkForall `_ .default strTy ioBool) == some "String -> IO Bool")
    "String -> IO Bool must match"
  check (classifyBoolSwitch (mkForall `_ .default leanJson boolTy) == some "Json -> Bool")
    "Lean.Json -> Bool must match"
  check (classifyBoolSwitch (mkForall `_ .default compatJson boolTy) == some "Json -> Bool")
    "LeanJson.Compat.Json -> Bool must match"
  check (classifyBoolSwitch (mkForall `_ .default valueJson boolTy) == some "Json -> Bool")
    "LeanJson.Value -> Bool must match"
  check (classifyBoolSwitch (mkForall `_ .default compatJson (mkForall `_ .default strTy exceptStrBool)) ==
      some "Json -> String -> Except _ Bool")
    "Json -> String -> Except _ Bool must match"

  -- Negative boolean-switch signature checks
  check (classifyBoolSwitch (mkForall `_ .default strTy boolTy) == none)
    "String -> Bool must NOT match"
  check (classifyBoolSwitch (mkForall `_ .default natTy boolTy) == none)
    "Nat -> Bool must NOT match"
  check (classifyBoolSwitch (mkForall `_ .default optNat boolTy) == none)
    "Option Nat -> Bool must NOT match"
  check (classifyBoolSwitch (mkForall `_ .default leanJson (mkForall `_ .default strTy boolTy)) == none)
    "Json -> String -> Bool must NOT match"

  -- Allowlist filtering: positive & negative (refusal), including rf-check-2 non-flag JSON decoders
  let hAllowed : SwitchHit := { name := `LungSpec.WorkRun.isObj, modName := `LungSpec.WorkRun, sigKind := "Json -> Bool" }
  let hBoolDecoder : SwitchHit := { name := `LungSpec.OrchestrateMainRead.bool, modName := `LungSpec.OrchestrateMainRead, sigKind := "Json -> String -> Except _ Bool" }
  let hFlagDecoder : SwitchHit := { name := `LungSpec.PoolRowsRead.flag, modName := `LungSpec.PoolRowsRead, sigKind := "Json -> String -> Except _ Bool" }
  let hHygieneWake : SwitchHit := { name := `LungSpec.StewardHygieneWake.isHygieneWake, modName := `LungSpec.StewardHygieneWake, sigKind := "Json -> Bool" }
  let hOnboardWake : SwitchHit := { name := `LungSpec.StewardOnboardWake.isOnboardWake, modName := `LungSpec.StewardOnboardWake, sigKind := "Json -> Bool" }
  let hDeadlockTimeout : SwitchHit := { name := `LungSpec.StewardRun.Deadlock.isSetupStepTimeoutJson, modName := `LungSpec.StewardRun.Deadlock, sigKind := "Json -> Bool" }
  let hDeadlockLapsed : SwitchHit := { name := `LungSpec.StewardRun.Deadlock.isLeaseLapsedOutcomeJson, modName := `LungSpec.StewardRun.Deadlock, sigKind := "Json -> Bool" }
  let hRedMainWake : SwitchHit := { name := `LungSpec.StewardRun.RedMain.isRedMainWake, modName := `LungSpec.StewardRun.RedMainCodecs, sigKind := "Json -> Bool" }
  let hKeptPatchWake : SwitchHit := { name := `LungSpec.StewardRun.RedMain.isKeptPatchWake, modName := `LungSpec.StewardRun.RedMainCodecs, sigKind := "Json -> Bool" }
  let hPlanWaveTaskKind : SwitchHit := { name := `LungSpec.PlanWaveSubmit.isPlanWaveTaskKind, modName := `LungSpec.PlanWaveSubmit, sigKind := "Option String -> Bool" }
  let hForbidden : SwitchHit := { name := `LungSpec.NewFlag.enabled, modName := `LungSpec.NewFlag, sigKind := "Option String -> Bool" }
  check ((unlistedSwitchHits defaultAllowSwitches [hAllowed, hBoolDecoder, hFlagDecoder, hHygieneWake, hOnboardWake, hDeadlockTimeout, hDeadlockLapsed, hRedMainWake, hKeptPatchWake, hPlanWaveTaskKind]).isEmpty)
    "allowlisted switches and non-flag JSON decoders must pass"
  check ((unlistedSwitchHits defaultAllowSwitches [hAllowed, hForbidden]) == [hForbidden])
    "unlisted switch must be refused"

  -- Unwired-spec import-closure: excludes LungSpec umbrella and 0-def/Laws/Ledger, detects Unwired
  let adj : Name → List Name
    | `Lung.CoreMain => [`LungSpec.WiredA]
    | `LungSpec.WiredA => [`LungSpec.WiredB]
    | `LungSpec => [`LungSpec.WiredA, `LungSpec.WiredB, `LungSpec.UnwiredX, `LungSpec.Laws, `LungSpec.Ledger]
    | _ => []
  let wired := closurePure adj [`Lung.CoreMain] {}
  let allSpec := [(`LungSpec, 0), (`LungSpec.WiredA, 2), (`LungSpec.WiredB, 1), (`LungSpec.UnwiredX, 3), (`LungSpec.Laws, 0), (`LungSpec.Ledger, 4)]
  let unwired := findUnwiredSpecs allSpec wired
  check (unwired == [{ modName := `LungSpec.UnwiredX, defCount := 3 }])
    "closure must ignore LungSpec umbrella/Laws/Ledger and flag UnwiredX"
  check ((unlistedUnwiredHits [`LungSpec.UnwiredX] unwired).isEmpty)
    "explicitly allowed unwired spec must pass"
  check ((unlistedUnwiredHits [] unwired) == unwired)
    "unlisted unwired spec must be refused"

  -- Env-registry: Expr IO.getEnv extraction, script LUNG_* extraction, and Data/HarnessSeam filtering
  let resolveMock : Name → Option Expr
    | `MockSpec.roleVar => some (.lit (.strVal "LUNG_ROLE"))
    | _ => none
  let exprLit := mkApp (mkConst ``IO.getEnv) (.lit (.strVal "LUNG_HOME"))
  let exprConst := mkApp (mkConst ``IO.getEnv) (mkConst `MockSpec.roleVar)
  let exprDyn := mkApp (mkConst ``IO.getEnv) (.bvar 0)
  check (extractGetEnvFromExpr resolveMock exprLit == ["LUNG_HOME"])
    "extractGetEnvFromExpr must extract literal argument"
  check (extractGetEnvFromExpr resolveMock exprConst == ["LUNG_ROLE"])
    "extractGetEnvFromExpr must resolve constant string literal argument"
  check (extractGetEnvFromExpr resolveMock exprDyn == [])
    "extractGetEnvFromExpr must ignore non-literal variable argument"

  let scriptSample :=
    "# comment $LUNG_IGNORED\n" ++
    "echo $LUNG_HOME ${LUNG_HOST_PROFILE:-x}\n" ++
    "x = os.environ.get(\"LUNG_MOCK_SQL\", \"\")\n" ++
    "y = os.getenv('LUNG_NEW_FLAG')\n" ++
    "echo LUNG_PROSE_NOT_AN_ENV_READ\n"
  check (extractScriptLungEnvs scriptSample == ["LUNG_HOME", "LUNG_HOST_PROFILE", "LUNG_MOCK_SQL", "LUNG_NEW_FLAG"])
    "extractScriptLungEnvs must extract shell/python LUNG_* reads and ignore comments/prose"

  let eData : EnvHit := { name := "LUNG_HOME", source := "Lung.CoreMain", kind := "IO.getEnv" }
  let eSeam : EnvHit := { name := "LUNG_MOCK_SQL", source := "scripts/test.sh", kind := "script" }
  let eBad : EnvHit := { name := "LUNG_NEW_FLAG", source := "scripts/test.sh", kind := "script" }
  check ((unlistedEnvHits defaultEnvRegistry [] [eData, eSeam]).isEmpty)
    "registered Data and HarnessSeam env vars must pass"
  check ((unlistedEnvHits defaultEnvRegistry ["LUNG_NEW_FLAG"] [eData, eBad]).isEmpty)
    "explicitly allowed env var must pass"
  check ((unlistedEnvHits defaultEnvRegistry [] [eData, eSeam, eBad]) == [eBad])
    "unlisted env var must be refused"

  -- CLI arg parsing
  check (match parseFlagCheckArgs .both ["--report", "--json", "--allow-unwired", "LungSpec.Foo", "--allow-env", "LUNG_X"] with
      | .ok o => o == { mode := .both, reportOnly := true, json := true, allowUnwired := [`LungSpec.Foo], allowEnvs := ["LUNG_X"] }
      | .error _ => false)
    "parseFlagCheckArgs valid flags"
  check (match parseFlagCheckArgs .both ["--bogus"] with | .error _ => true | .ok _ => false)
    "parseFlagCheckArgs must reject unknown option"

  let bad ← badRef.get
  if bad == 0 then
    IO.println "flag-check selfTest: bool-switch signatures, allowlist, unwired-spec closure, env-registry, and CLI args: ok"
  return if bad == 0 then 0 else 1

end Lung.FlagCheck
