import Lean

/-! # FlagCheck: typed boolean-switch signature & unwired-spec import-closure check (decision 0081, I-10 rf-check-1)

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

Subcommands (dispatched via `Lung.CheckRunner`):
  `lung-check --flag-check [--report] [--json] [--allow-switch NAME]... [--allow-unwired MOD]...`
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
  , `LungSpec.HostProfileDb.needsHostnameLookup
  , `LungSpec.JailProtect.ownList
  , `LungSpec.MemoryTools.retainValid
  , `LungSpec.MemoryTools.searchValid
  , `LungSpec.ReviewTool.validJson
  , `LungSpec.ScratchSweep.pidActiveOfStat
  , `LungSpec.ServeRead.isStewardWakeBody
  , `LungSpec.ServeRun.goneOf
  , `LungSpec.StewardAllowanceWake.isAllowanceWake
  , `LungSpec.StewardHostRollWake.isBinaryLandedWake
  , `LungSpec.StewardHostRollWake.isHostRollApprovedWake
  , `LungSpec.StewardHostRollWake.isHostRollWake
  , `LungSpec.StewardRun.isKeptPatchWake
  , `LungSpec.StewardRun.isRedMainWake
  , `LungSpec.StewardRun.isStewardWakeBody
  , `LungSpec.ToolPorts.dbQueryValid
  , `LungSpec.ToolPorts.pyValid
  , `LungSpec.ToolPorts.recallValid
  , `LungSpec.WorkRun.isObj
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

def runCli (mode : Mode) (args : List String) : IO UInt32 := do
  let opts ← match parseFlagCheckArgs mode args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"lung-check {modeLabel mode}: {e}"
      return 2
  initRepoSearchPath "."
  let runSwitches := opts.mode == .both || opts.mode == .boolSwitches
  let runUnwired := opts.mode == .both || opts.mode == .unwiredSpec

  let mut wiredSpec : NameSet := {}
  let mut switchHits : List SwitchHit := []
  let mut seenSwitchNames : NameSet := {}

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

  let envSpec ← importModules #[{ module := `LungSpec }] {}
  if runSwitches then
    let (hs, seen') := collectSwitchesInEnv envSpec seenSwitchNames
    switchHits := switchHits ++ hs
    seenSwitchNames := seen'
    let envLung ← importModules #[{ module := `Lung }] {}
    let (hs2, _) := collectSwitchesInEnv envLung seenSwitchNames
    switchHits := switchHits ++ hs2

  let sortedSwitches :=
    (switchHits.toArray.qsort (fun a b => a.name.toString < b.name.toString)).toList
  let unwiredHits :=
    if runUnwired then findUnwiredSpecs (collectSpecDefCounts envSpec) wiredSpec else []

  let badSwitches :=
    if runSwitches then unlistedSwitchHits (defaultAllowSwitches ++ opts.allowSwitches) sortedSwitches else []
  let badUnwired :=
    if runUnwired then unlistedUnwiredHits opts.allowUnwired unwiredHits else []
  let ok := opts.reportOnly || (badSwitches.isEmpty && badUnwired.isEmpty)

  if opts.json then
    let j := Json.mkObj
      [ ("ev", Json.str "flag_check")
      , ("mode", Json.str (modeLabel opts.mode))
      , ("switches", Json.arr (sortedSwitches.map switchHitJson).toArray)
      , ("unlistedSwitches", Json.arr (badSwitches.map switchHitJson).toArray)
      , ("unwiredSpecs", Json.arr (unwiredHits.map unwiredHitJson).toArray)
      , ("unlistedUnwired", Json.arr (badUnwired.map unwiredHitJson).toArray)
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

  return if ok then 0 else 1

/-- Offline self-test for `lung-check` registry (`scripts/gen-aggregates.sh`): proves both positive
and negative cases for boolean-switch signature matching, allowlist filtering, unwired-spec
import-closure calculation, and CLI argument parsing. -/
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

  -- Allowlist filtering: positive & negative (refusal)
  let hAllowed : SwitchHit := { name := `LungSpec.WorkRun.isObj, modName := `LungSpec.WorkRun, sigKind := "Json -> Bool" }
  let hForbidden : SwitchHit := { name := `LungSpec.NewFlag.enabled, modName := `LungSpec.NewFlag, sigKind := "Option String -> Bool" }
  check ((unlistedSwitchHits defaultAllowSwitches [hAllowed]).isEmpty)
    "allowlisted switch must pass"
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

  -- CLI arg parsing
  check (match parseFlagCheckArgs .both ["--report", "--json", "--allow-unwired", "LungSpec.Foo"] with
      | .ok o => o == { mode := .both, reportOnly := true, json := true, allowUnwired := [`LungSpec.Foo] }
      | .error _ => false)
    "parseFlagCheckArgs valid flags"
  check (match parseFlagCheckArgs .both ["--bogus"] with | .error _ => true | .ok _ => false)
    "parseFlagCheckArgs must reject unknown option"

  let bad ← badRef.get
  if bad == 0 then
    IO.println "flag-check selfTest: bool-switch signatures, allowlist, unwired-spec closure, and CLI args: ok"
  return if bad == 0 then 0 else 1

end Lung.FlagCheck
