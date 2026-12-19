import LungSpec.SessionRound
import LungSpec.ReviewTool
import LungSpec.Outcome
import LungSpec.Codec
import LungSpec.Instructions
import LungSpec.Preamble
import LungSpec.RoleSetup
import LungSpec.ToolPorts
import LungSpec.WireRequest
import LungSpec.MemoryWiring
import LungSpec.Instances
import LungSpec.Policy
import LungSpec.MemoryRetain
import LungSpec.HostDrive
import LungSpec.HostGw
import LungSpec.McpClient
import LungSpec.PyStrike
/-! # LungSpec.RolesRead: what `Lung.Roles` decided, as pure functions (decision 0043)

`Lung.Roles` opens the queue journal, builds the Python sandbox config and role setup, and builds the interpreter environment (`buildEnv`): it opens the store, the reasoning log, the sandbox, and the journal handles and fills records. What it DECIDED is here, as total functions of typed data, so that the handler only reads the environment, performs I/O, and moves values:

* `soloKit`: a kit is a solo coder's iff it has no members and has a sandbox (the one `solo` that the session switch and the outcome contract take);
* `sessionOn`, `outcomesOf`: the session switch and the typed-outcome contract as one run reads them (on for every solo coder; a reviewer has neither);
* `workdirOf`: the verifier's working directory (`LUNG_WORKDIR`, default `.`);
* `initialReminders`: the no-finish reminder state a run starts in (none given);
* `cachedPercent`: the share of the prompt tokens served from the cache, whole percent, 0 when there was no prompt;
* `queueRecords`, `ofKind`: the queue journal's `.record` projection and kind filter;
* `PyConfigPrep`, `pyConfigOf`: the Python sandbox configuration prepared from `RoleSetup.SoloSetup`, discovered skills, seen `AGENTS.md` files, timeout, and `LUNG_OAUTH_DIR`;
* `kitSysText`, `withInstructions`: the role's system prompt assembly (preamble, outcome/reviewer notes, orientation, and optional `LUNG_INSTRUCTIONS` text);
* `BuildEnvPlan`, `buildEnvPlan`, `discoverMcpPortsM`, `buildEnvM`: the environment-building orchestration (session/outcomes switches, memory-port, `db_query`-port, `host_gw`-port, and MCP-port discovery/selection, `base0` and `toolPorts` assembly, `toolDecls`, `toolCount`, and `endSlot`) over typed effect callbacks;
* `openQueueM`, `openQueueWithFencedH`, `ioOpenQueue`, `natEnvM`, `setupKitM`, `mkSetupKitWireHooks`, `setupForM`, `gateFromEnvM`, `inboxForM`, `metricsLine`, `printMetricsM`, `mkBuildEnvWireHooks`, `ioNatEnv`, `ioSetupKitHooks`, `ioSetupKit`, `ioSetupKitRun`, `ioSetupFor`, `ioSetupForKit`, `ioGateFromEnv`, `ioGateFromEnvRun`, `ioInboxFor`, `ioInboxForRun`, `ioPrintMetrics`, `ioPrintMetricsRun`, `ioBuildEnvHooks`, `ioBuildEnv`, `ioBuildEnvRun`: monadic orchestration, hook-bundle builders, and `IO` wrappers for queue opening, env nat parsing, role setup, verifier gate construction, inbox resolution, metrics printing, and environment building.

Proved, each beside a non-vacuity witness: `soloKit_iff`, `sessionOn_reviewer`, `sessionOn_iff`, `outcomesOf_reviewer`, `outcomesOf_solo`, `outcomesOf_off`, `workdirOf_unset`,
`workdirOf_set`, `initialReminders_none`, `cachedPercent_zero_prompt`, `cachedPercent_le`,
`queueRecords_empty`, `queueRecords_mem_iff`, `queueRecords_size_le`, `ofKind_empty`, `ofKind_mem_iff`, `ofKind_size_le`, `ofKind_queueRecords_mem_iff`,
`pyConfigOf_skills_safe`, `pyConfigOf_oauthDir_unset`, `pyConfigOf_oauthDir_set`, `pyConfigOf_agentsSeen_empty`, `pyConfigOf_workReadOnly`, `pyConfigOf_network`, `pyConfigOf_timeoutMs`, `pyConfigOf_jailMode`, `pyConfigToStrike_jailMode`,
`kitSysText_solo`, `kitSysText_reviewer`, `withInstructions_none`, `withInstructions_some`,
`buildEnvPlan_session`, `buildEnvPlan_outcomes`, `buildEnvPlan_base0_no_mem_no_db`, `buildEnvPlan_toolCount_solo`, `buildEnvPlan_reviewer_endSlot`, `buildEnvPlan_toolDecls_size`, `buildEnvPlan_no_mcp_preserves`, `discoverMcpPortsM_none_skips_discover`, `discoverMcpPortsM_bad_json_fails_closed`, `buildEnvM_no_mcp_skips_discover`,
`openQueueM_eq`, `ioOpenQueue_eq`, `natEnvM_none`, `natEnvM_some`, `setupKitM_refusal`, `setupKitM_no_solo`, `setupKitM_noOrient_skips_agents`, `setupKitFromHooksM_eq`, `setupForM_no_extra_skips_read`, `gateFromEnvM_off`, `gateFromEnvM_on`, `inboxForM_eq`, `ioNatEnv_eq`, `ioSetupKitHooks_fields`, `ioSetupKit_eq`, `ioSetupKitRun_eq`, `ioSetupFor_eq`, `ioSetupForKit_eq`, `ioGateFromEnv_eq`, `ioGateFromEnvRun_eq`, `ioInboxFor_eq`, `ioInboxForRun_eq`, `ioPrintMetrics_eq`, `ioPrintMetricsRun_eq`, `ioBuildEnvHooks_fields`, `ioBuildEnv_eq`, `ioBuildEnvRun_eq`.

Not proved: that `buildEnv`, `openQueue`, and `setupFor`/`setupKit` pass these values to the fields they are named for (`scripts/test_*.sh` runs the binary). -/
namespace LungSpec.RolesRead
open LungSpec

/-- A solo coder's kit: no members, and a sandbox. -/
def soloKit (hasMembers hasSandbox : Bool) : Bool := !hasMembers && hasSandbox

theorem soloKit_iff (m s : Bool) : soloKit m s = true ↔ m = false ∧ s = true := by
  cases m <;> cases s <;> simp [soloKit]

example : soloKit false true = true := by decide
example : soloKit true true = false := by decide

/-- The session mode of a run: `--session` on a solo kit that is not a reviewer. -/
def sessionOn (sessionFlag reviewer hasMembers hasSandbox : Bool) : Bool :=
  SessionRound.on sessionFlag reviewer (soloKit hasMembers hasSandbox)

theorem sessionOn_reviewer (sessionFlag m s : Bool) : sessionOn sessionFlag true m s = false := by
  simp [sessionOn, SessionRound.on, SessionRound.enabled]

theorem sessionOn_iff (sessionFlag reviewer m s : Bool) :
    sessionOn sessionFlag reviewer m s = true ↔ sessionFlag = true ∧ reviewer = false ∧ m = false ∧ s = true := by
  cases sessionFlag <;> cases reviewer <;> cases m <;> cases s <;> simp [sessionOn, SessionRound.on, SessionRound.enabled, soloKit]

example : sessionOn true false false true = true := by decide
example : sessionOn true false true true = false := by decide
example : sessionOn false false false true = false := by decide

/-- The typed-outcome contract of a run: off when `replyEnds = true` (`lung-agent chat`) or for a reviewer, else on for a solo kit. -/
def outcomesOf (reviewer hasMembers hasSandbox : Bool) (replyEnds : Bool := false) : Bool :=
  !replyEnds && ReviewTool.outcomesOn reviewer (soloKit hasMembers hasSandbox)

theorem outcomesOf_replyEnds (r m s : Bool) : outcomesOf r m s true = false := rfl
example : outcomesOf false false true true = false := by decide

theorem outcomesOf_reviewer (m s : Bool) : outcomesOf true m s = false := rfl

theorem outcomesOf_solo : outcomesOf false false true = true := rfl

theorem outcomesOf_off (m : Bool) : outcomesOf false m false = false := by
  simp [outcomesOf, ReviewTool.outcomesOn, soloKit, Outcome.enabled]

example : outcomesOf false false true = true := by decide
example : outcomesOf true false true = false := by decide

/-- The verifier's working directory: `LUNG_WORKDIR`, else the current directory `.`. -/
def workdirOf (v : Option String) : String := v.getD "."

theorem workdirOf_unset : workdirOf none = "." := rfl

theorem workdirOf_set (p : String) : workdirOf (some p) = p := rfl

/-- The no-finish reminder state a run starts in: none given. -/
def initialReminders : Outcome.Reminders := .none

theorem initialReminders_none : initialReminders = Outcome.Reminders.none := rfl

example : Outcome.noFinishStep true initialReminders = .remind := by decide

/-- The share of prompt tokens served from the cache, whole percent; 0 when there was no prompt. -/
def cachedPercent (prompt cached : Nat) : Nat := if prompt > 0 then cached * 100 / prompt else 0

theorem cachedPercent_zero_prompt (cached : Nat) : cachedPercent 0 cached = 0 := by simp [cachedPercent]

theorem cachedPercent_le (prompt cached : Nat) (h : cached ≤ prompt) : cachedPercent prompt cached ≤ 100 := by
  unfold cachedPercent
  split
  · rename_i hp
    apply (Nat.div_le_iff_le_mul_add_pred hp).2
    omega
  · omega

example : cachedPercent 200 50 = 25 := by decide

/-- The queue journal's `.record` projection: keeps only `.record k j` entries as `(k, j)` pairs. -/
def queueRecords (entries : Array Entry) : Array (String × String) :=
  entries.filterMap fun | .record k j => some (k, j) | _ => none

theorem queueRecords_empty : queueRecords #[] = #[] := rfl

theorem queueRecords_size_le (entries : Array Entry) : (queueRecords entries).size ≤ entries.size :=
  Array.size_filterMap_le

theorem queueRecords_mem_iff (entries : Array Entry) (k j : String) :
    (k, j) ∈ (queueRecords entries).toList ↔ Entry.record k j ∈ entries.toList := by
  simp only [queueRecords, Array.toList_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hmap⟩
    cases e <;> simp at hmap
    rcases hmap with ⟨rfl, rfl⟩
    exact he
  · intro he
    exact ⟨.record k j, he, rfl⟩

example : queueRecords #[.header "h", .record "task" "t1", .put 1 "x", .record "ask" "a1"] =
    #[("task", "t1"), ("ask", "a1")] := by
  simp [queueRecords]

/-- Filter queue records by `kind`, returning the JSON payloads in order. -/
def ofKind (all : Array (String × String)) (kind : String) : Array String :=
  all.filterMap fun (k, j) => if k == kind then some j else none

theorem ofKind_empty (kind : String) : ofKind #[] kind = #[] := rfl

theorem ofKind_size_le (all : Array (String × String)) (kind : String) : (ofKind all kind).size ≤ all.size :=
  Array.size_filterMap_le

theorem ofKind_mem_iff (all : Array (String × String)) (kind j : String) :
    j ∈ (ofKind all kind).toList ↔ (kind, j) ∈ all.toList := by
  simp only [ofKind, Array.toList_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, j'⟩, hmem, hmap⟩
    by_cases hk : k = kind
    · subst hk; simp at hmap; subst hmap; exact hmem
    · have hbeq : (k == kind) = false := beq_false_of_ne hk
      simp [hbeq] at hmap
  · intro hmem
    exact ⟨(kind, j), hmem, by simp⟩

theorem ofKind_queueRecords_mem_iff (entries : Array Entry) (kind j : String) :
    j ∈ (ofKind (queueRecords entries) kind).toList ↔ Entry.record kind j ∈ entries.toList := by
  rw [ofKind_mem_iff, queueRecords_mem_iff]

example : ofKind #[("task", "a"), ("ask", "b"), ("task", "c")] "task" = #["a", "c"] := by decide

/-- The pure preparation for `Lung.Py.Config`: every field derived from `RoleSetup.SoloSetup`,
discovered skills, seen `AGENTS.md` files, timeout, and `LUNG_OAUTH_DIR`. -/
structure PyConfigPrep where
  store        : System.FilePath
  workdir      : System.FilePath
  skills       : Array (String × System.FilePath)
  agentsSeen   : String
  workReadOnly : Bool
  protect      : Array System.FilePath
  roExtra      : Array System.FilePath
  pathExtra    : String
  network      : Bool
  oauthDir     : String
  timeoutMs    : Nat
  jailMode     : Jail.JailMode := .bwrap

/-- Prepare `PyConfigPrep` from a solo role's setup and the discovered workspace inputs. -/
def pyConfigOf (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) : PyConfigPrep :=
  let skills := (Instructions.skillsOf found.toList).1
  { store        := System.FilePath.mk s.state
    workdir      := System.FilePath.mk s.work
    skills       := (skills.map fun k => (k.name, k.dir)).toArray
    agentsSeen   := ":".intercalate (seen.toList.map (·.toString))
    workReadOnly := s.workReadOnly
    protect      := (s.protect.map System.FilePath.mk).toArray
    roExtra      := (s.readOnlyPaths.map System.FilePath.mk).toArray
    pathExtra    := s.pathExtra
    network      := s.network
    oauthDir     := oauthDirEnv.getD ""
    timeoutMs    := timeoutMs
    jailMode     := s.jailMode }

theorem pyConfigOf_skills_safe (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    ∀ p ∈ (pyConfigOf s found seen timeoutMs oauthDirEnv).skills.toList, Jail.safeComponent p.1 = true := by
  intro p hp
  simp only [pyConfigOf, List.toList_toArray, List.mem_map] at hp
  rcases hp with ⟨k, hk, rfl⟩
  exact Instructions.stack_vet_safe found.toList k hk

theorem pyConfigOf_oauthDir_unset (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) :
    (pyConfigOf s found seen timeoutMs none).oauthDir = "" := rfl

theorem pyConfigOf_oauthDir_set (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (d : String) :
    (pyConfigOf s found seen timeoutMs (some d)).oauthDir = d := rfl

theorem pyConfigOf_agentsSeen_empty (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found #[] timeoutMs oauthDirEnv).agentsSeen = "" := rfl

theorem pyConfigOf_workReadOnly (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).workReadOnly = s.workReadOnly := rfl

theorem pyConfigOf_network (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).network = s.network := rfl

theorem pyConfigOf_timeoutMs (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).timeoutMs = timeoutMs := rfl

theorem pyConfigOf_jailMode (s : RoleSetup.SoloSetup) (found : Array Instructions.Skill)
    (seen : Array System.FilePath) (timeoutMs : Nat) (oauthDirEnv : Option String) :
    (pyConfigOf s found seen timeoutMs oauthDirEnv).jailMode = s.jailMode := rfl

example :
    let s : RoleSetup.SoloSetup := { work := "/w", state := "/s", readOnlyPaths := ["/ro"], protect := [".git"], workReadOnly := false, pathExtra := "", network := false, workNamed := none, jailMode := .container }
    (pyConfigOf s #[] #[] 5000 (some "/oauth")).oauthDir = "/oauth" ∧
    (pyConfigOf s #[] #[] 5000 (some "/oauth")).jailMode = .container := by decide

/-- The role's initial system text: optional python preamble, optional typed-outcome or reviewer note, and workspace orientation.
When `pythonEnabled = false`, `Preamble.nativePreamble` is omitted.
When `replyEnds = true`, `Outcome.sysNote` is omitted (plain replies end the round). -/
def kitSysText (reviewer : Bool) (orient : String)
    (pythonEnabled : Bool := true) (replyEnds : Bool := false) : String :=
  (if pythonEnabled then Preamble.nativePreamble else "") ++
    Outcome.sysNote (Outcome.enabled (!reviewer) && !replyEnds) ++
    ReviewTool.sysNote reviewer ++ orient

theorem kitSysText_solo (orient : String) :
    kitSysText false orient = Preamble.nativePreamble ++ Outcome.sysNote true ++ orient := by
  simp [kitSysText, Outcome.enabled, ReviewTool.sysNote]

theorem kitSysText_reviewer (orient : String) :
    kitSysText true orient = Preamble.nativePreamble ++ ReviewTool.sysNote true ++ orient := by
  simp [kitSysText, Outcome.enabled, Outcome.sysNote]

theorem kitSysText_replyEnds_omits_outcome (reviewer pythonEnabled : Bool) (orient : String) :
    kitSysText reviewer orient pythonEnabled true =
      (if pythonEnabled then Preamble.nativePreamble else "") ++ ReviewTool.sysNote reviewer ++ orient := by
  simp [kitSysText, Outcome.sysNote]

theorem kitSysText_no_python_omits_preamble (reviewer replyEnds : Bool) (orient : String) :
    kitSysText reviewer orient false replyEnds =
      Outcome.sysNote (Outcome.enabled (!reviewer) && !replyEnds) ++ ReviewTool.sysNote reviewer ++ orient := by
  simp [kitSysText]

example : ∃ rest, kitSysText true "OR" = Preamble.nativePreamble ++ rest :=
  ⟨ReviewTool.sysNote true ++ "OR", by simp [kitSysText_reviewer, String.append_assoc]⟩
example : kitSysText false "OR" false true = "OR" := by decide
example : kitSysText false "OR" true true = Preamble.nativePreamble ++ "OR" := by
  simp [kitSysText_replyEnds_omits_outcome, ReviewTool.sysNote]

/-- Append optional `LUNG_INSTRUCTIONS` text to the kit's system prompt. -/
def withInstructions (base : String) (extra : Option String) : String :=
  match extra with
  | some text => base ++ "\n\n" ++ text
  | none => base

theorem withInstructions_none (base : String) : withInstructions base none = base := rfl

theorem withInstructions_some (base text : String) : withInstructions base (some text) = base ++ "\n\n" ++ text := rfl

example : withInstructions "sys" (some "extra") = "sys\n\nextra" := by decide
example : withInstructions "sys" none = "sys" := by decide

/-! ## Environment-building orchestration (`buildEnv`) -/

/-- Pure plan for building the interpreter environment's tool list, switches, declarations, and profile slot counts. -/
structure BuildEnvPlan (Port : Type) where
  session   : Bool
  replyEnds : Bool
  outcomes  : Bool
  base0     : Array Port
  toolPorts : Array Port
  toolDecls : List VbmLlm.OpenAI.Tool
  toolCount : Nat
  endSlot   : ToolName

/-- Compute the pure `BuildEnvPlan` from switches, ports, optional `dbQueryPort`, optional `hostGwPort`, memory ports, discovered MCP ports, and schemas. -/
def buildEnvPlan {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort : Port)
    (dbQueryEnv : Option String) (dbQueryPort : Port)
    (hostGwUrlEnv hostGwTokenEnv : Option String) (hostGwPort : Port)
    (memPorts : Array Port)
    (mcpPorts : Array Port := #[])
    (reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) : BuildEnvPlan Port :=
  let session := sessionOn (sessionFlag || chatFlag) reviewer hasMembers hasSandbox
  let replyEnds := SessionRound.replyEndsS chatFlag session
  let outcomes := outcomesOf reviewer hasMembers hasSandbox replyEnds
  let dbPorts := if ToolPorts.dbQueryEnabled dbQueryEnv then #[dbQueryPort] else #[]
  let gwPorts := if HostGw.hostGwEnabled hostGwUrlEnv hostGwTokenEnv then #[hostGwPort] else #[]
  let base0 := (setupPorts.push recallPort) ++ dbPorts ++ gwPorts ++ memPorts ++ mcpPorts
  let toolPorts := (ReviewTool.toolsFor reviewer outcomes base0.toList reportPort finishPort).toArray
  let toolDecls := WireRequest.toolList parseData (some (LeanJson.Compat.Json.arr (toolPorts.map schemaOf)))
  { session, replyEnds, outcomes, base0, toolPorts, toolDecls,
    toolCount := ReviewTool.toolCountFor reviewer outcomes base0.size,
    endSlot := ReviewTool.endSlot reviewer outcomes base0.size }

theorem buildEnvPlan_session {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort : Port)
    (dbQueryEnv : Option String) (dbQueryPort : Port)
    (hostGwUrlEnv hostGwTokenEnv : Option String) (hostGwPort : Port)
    (memPorts : Array Port) (reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort dbQueryEnv dbQueryPort hostGwUrlEnv hostGwTokenEnv hostGwPort memPorts #[] reportPort finishPort schemaOf parseData).session =
      sessionOn (sessionFlag || chatFlag) reviewer hasMembers hasSandbox := rfl

theorem buildEnvPlan_replyEnds {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort : Port)
    (dbQueryEnv : Option String) (dbQueryPort : Port)
    (hostGwUrlEnv hostGwTokenEnv : Option String) (hostGwPort : Port)
    (memPorts : Array Port) (reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort dbQueryEnv dbQueryPort hostGwUrlEnv hostGwTokenEnv hostGwPort memPorts #[] reportPort finishPort schemaOf parseData).replyEnds =
      SessionRound.replyEndsS chatFlag (sessionOn (sessionFlag || chatFlag) reviewer hasMembers hasSandbox) := rfl

theorem buildEnvPlan_outcomes {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort : Port)
    (dbQueryEnv : Option String) (dbQueryPort : Port)
    (hostGwUrlEnv hostGwTokenEnv : Option String) (hostGwPort : Port)
    (memPorts : Array Port) (reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort dbQueryEnv dbQueryPort hostGwUrlEnv hostGwTokenEnv hostGwPort memPorts #[] reportPort finishPort schemaOf parseData).outcomes =
      outcomesOf reviewer hasMembers hasSandbox
        (SessionRound.replyEndsS chatFlag (sessionOn (sessionFlag || chatFlag) reviewer hasMembers hasSandbox)) := rfl

theorem buildEnvPlan_base0_no_mem_no_db {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort dbQueryPort hostGwPort reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort none dbQueryPort none none hostGwPort #[] #[] reportPort finishPort schemaOf parseData).base0 =
      setupPorts.push recallPort := by
  simp [buildEnvPlan, ToolPorts.dbQueryEnabled, HostGw.hostGwEnabled, HostGw.trimWs]

theorem buildEnvPlan_toolCount_solo {Port : Type}
    (sessionFlag : Bool) (setupPort recallPort dbQueryPort hostGwPort reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag false false false true #[setupPort] recallPort none dbQueryPort none none hostGwPort #[] #[] reportPort finishPort schemaOf parseData).toolCount = 3 := by
  simp [buildEnvPlan, SessionRound.replyEndsS, SessionRound.replyEnds, ToolPorts.dbQueryEnabled, HostGw.hostGwEnabled, HostGw.trimWs, outcomesOf, ReviewTool.outcomesOn, soloKit, Outcome.enabled, ReviewTool.toolCountFor]

theorem buildEnvPlan_reviewer_endSlot {Port : Type}
    (sessionFlag chatFlag : Bool) (setupPort recallPort dbQueryPort hostGwPort reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag true false true #[setupPort] recallPort none dbQueryPort none none hostGwPort #[] #[] reportPort finishPort schemaOf parseData).endSlot =
      ReviewTool.reportNumber := by
  simp [buildEnvPlan, ToolPorts.dbQueryEnabled, HostGw.hostGwEnabled, HostGw.trimWs, outcomesOf, ReviewTool.outcomesOn, soloKit, Outcome.enabled, ReviewTool.endSlot, ReviewTool.reportNumber, ReviewTool.reviewerTools]

theorem buildEnvPlan_toolDecls_size {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort : Port)
    (dbQueryEnv : Option String) (dbQueryPort : Port)
    (hostGwUrlEnv hostGwTokenEnv : Option String) (hostGwPort : Port)
    (memPorts mcpPorts : Array Port) (reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort dbQueryEnv dbQueryPort hostGwUrlEnv hostGwTokenEnv hostGwPort memPorts mcpPorts reportPort finishPort schemaOf parseData).toolDecls.length ≤
      (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort dbQueryEnv dbQueryPort hostGwUrlEnv hostGwTokenEnv hostGwPort memPorts mcpPorts reportPort finishPort schemaOf parseData).toolPorts.size := by
  simp only [buildEnvPlan]
  have h := WireRequest.toolList_length parseData ((ReviewTool.toolsFor reviewer (outcomesOf reviewer hasMembers hasSandbox (SessionRound.replyEndsS chatFlag (sessionOn (sessionFlag || chatFlag) reviewer hasMembers hasSandbox))) ((setupPorts.push recallPort ++ (if ToolPorts.dbQueryEnabled dbQueryEnv then #[dbQueryPort] else #[]) ++ (if HostGw.hostGwEnabled hostGwUrlEnv hostGwTokenEnv then #[hostGwPort] else #[]) ++ memPorts ++ mcpPorts).toList) reportPort finishPort).toArray.map schemaOf)
  simpa using h

theorem buildEnvPlan_no_mcp_preserves {Port : Type}
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (recallPort : Port)
    (dbQueryEnv : Option String) (dbQueryPort : Port)
    (hostGwUrlEnv hostGwTokenEnv : Option String) (hostGwPort : Port)
    (memPorts : Array Port) (reportPort finishPort : Port)
    (schemaOf : Port → LeanJson.Compat.Json)
    (parseData : String → Option LeanJson.Value) :
    (buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts recallPort dbQueryEnv dbQueryPort hostGwUrlEnv hostGwTokenEnv hostGwPort memPorts #[] reportPort finishPort schemaOf parseData).base0 =
      (setupPorts.push recallPort) ++
        (if ToolPorts.dbQueryEnabled dbQueryEnv then #[dbQueryPort] else #[]) ++
        (if HostGw.hostGwEnabled hostGwUrlEnv hostGwTokenEnv then #[hostGwPort] else #[]) ++ memPorts := by
  simp [buildEnvPlan]

example :
    let p := buildEnvPlan true false false false true #["py"] "recall" none "db" none none "gw" #[] #[] "report" "finish" (fun _ => LeanJson.Compat.Json.null) (fun _ => none)
    p.session = true ∧ p.replyEnds = false ∧ p.outcomes = true ∧ p.toolCount = 3 ∧ p.endSlot = 3 := by
  decide

example :
    let p := buildEnvPlan false true false false true #["py"] "recall" none "db" (some "http://127.0.0.1:8080") (some "tok") "gw" #[] #[] "report" "finish" (fun _ => LeanJson.Compat.Json.null) (fun _ => none)
    p.session = true ∧ p.replyEnds = true ∧ p.outcomes = false ∧ p.toolCount = 3 ∧ p.endSlot = 0 ∧ p.toolPorts = #["py", "recall", "gw"] := by
  decide

/-- Parse `LUNG_MCP_SERVERS` fail-closed and invoke `discover` only when at least one server is configured. -/
def discoverMcpPortsM {m : Type → Type} [Monad m] {Port : Type}
    (mcpServersEnv : Option String)
    (discover : List McpClient.McpServerConfig → m (Array Port))
    (onErr : String → m (Array Port)) : m (Array Port) := do
  match McpClient.parseServerConfigs mcpServersEnv with
  | .error ref => onErr ref.message
  | .ok [] => pure #[]
  | .ok cfgs => discover cfgs

theorem discoverMcpPortsM_none_skips_discover {m : Type → Type} [Monad m] {Port : Type}
    (d1 d2 : List McpClient.McpServerConfig → m (Array Port))
    (e1 e2 : String → m (Array Port)) :
    discoverMcpPortsM none d1 e1 = discoverMcpPortsM none d2 e2 := rfl

theorem discoverMcpPortsM_bad_json_fails_closed {m : Type → Type} [Monad m] {Port : Type}
    (raw : String) (hne : (McpClient.trimWs raw).isEmpty = false)
    (e : String) (hp : LeanJson.Compat.Json.parse (McpClient.trimWs raw) = .error e)
    (discover : List McpClient.McpServerConfig → m (Array Port))
    (onErr : String → m (Array Port)) :
    discoverMcpPortsM (some raw) discover onErr = onErr (McpClient.McpRefusal.invalidJson e).message := by
  simp [discoverMcpPortsM, McpClient.parseServerConfigs_bad_json raw hne e hp]

example :
    discoverMcpPortsM (m := Id) (Port := String) none (fun _ => #["x"]) (fun _ => #["err"]) = #[] := rfl

#guard (discoverMcpPortsM (m := Except String) (Port := String) (some "{bad") (fun _ => .ok #[]) (fun e => .error e)).isOk == false

/-- Effect callbacks for `buildEnvM`: every side-effecting step of building the environment, with no policy decisions. -/
structure BuildEnvEffects (m : Type → Type) (Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut : Type) where
  getGate       : String → m (Option GateCfg × Nat)
  getWorkdir    : m (Option String)
  newStore      : m StoreRef
  startReason   : m Unit
  newCalls      : m CallsRef
  newPersisted  : m PersistedRef
  mkMemPorts    : StoreRef → PersistedRef → m (Array Port)
  getDbQueryEnv     : m (Option String)
  getHostGwUrlEnv   : m (Option String)
  getHostGwTokenEnv : m (Option String)
  getMcpServersEnv  : m (Option String)
  discoverMcpPorts  : List McpClient.McpServerConfig → m (Array Port)
  onMcpErr          : String → m (Array Port)
  recallPort        : StoreRef → Port
  dbQueryPort       : Port
  hostGwPort        : Port
  reportPort    : Port
  finishPort    : CallsRef → Port
  schemaOf      : Port → LeanJson.Compat.Json
  parseData     : String → Option LeanJson.Value
  getInbox      : m (Option InboxBackend)
  buildResult   : StoreRef → CallsRef → PersistedRef → Option GateCfg → Nat → Option InboxBackend → BuildEnvPlan Port → m EnvOut

/-- Monadic orchestration of `Lung.Roles.buildEnv` over typed effect callbacks. -/
def buildEnvM {m : Type → Type} [Monad m] {Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut : Type}
    (fx : BuildEnvEffects m Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut)
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (mem : Option MemoryWiring.Wiring) : m EnvOut := do
  let wd := workdirOf (← fx.getWorkdir)
  let (gateCfg, gateRounds) ← fx.getGate wd
  let storeR ← fx.newStore
  fx.startReason
  let callsR ← fx.newCalls
  let persistedR ← fx.newPersisted
  let memPorts ← match mem with
    | none => pure #[]
    | some _ => fx.mkMemPorts storeR persistedR
  let dbQueryEnv ← fx.getDbQueryEnv
  let hostGwUrlEnv ← fx.getHostGwUrlEnv
  let hostGwTokenEnv ← fx.getHostGwTokenEnv
  let mcpServersEnv ← fx.getMcpServersEnv
  let mcpPorts ← discoverMcpPortsM mcpServersEnv fx.discoverMcpPorts fx.onMcpErr
  let plan := buildEnvPlan sessionFlag chatFlag reviewer hasMembers hasSandbox
    setupPorts (fx.recallPort storeR) dbQueryEnv fx.dbQueryPort hostGwUrlEnv hostGwTokenEnv fx.hostGwPort memPorts mcpPorts
    fx.reportPort (fx.finishPort callsR) fx.schemaOf fx.parseData
  let inbox ← fx.getInbox
  fx.buildResult storeR callsR persistedR gateCfg gateRounds inbox plan

theorem buildEnvM_no_mem_skips_mkMemPorts {m : Type → Type} [Monad m]
    {Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut : Type}
    (fx1 fx2 : BuildEnvEffects m Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut)
    (hgate : fx1.getGate = fx2.getGate)
    (hwd : fx1.getWorkdir = fx2.getWorkdir)
    (hstore : fx1.newStore = fx2.newStore)
    (hreason : fx1.startReason = fx2.startReason)
    (hcalls : fx1.newCalls = fx2.newCalls)
    (hpers : fx1.newPersisted = fx2.newPersisted)
    (hdb : fx1.getDbQueryEnv = fx2.getDbQueryEnv)
    (hgwu : fx1.getHostGwUrlEnv = fx2.getHostGwUrlEnv)
    (hgwt : fx1.getHostGwTokenEnv = fx2.getHostGwTokenEnv)
    (hmcpEnv : fx1.getMcpServersEnv = fx2.getMcpServersEnv)
    (hmcpDisc : fx1.discoverMcpPorts = fx2.discoverMcpPorts)
    (hmcpErr : fx1.onMcpErr = fx2.onMcpErr)
    (hrec : fx1.recallPort = fx2.recallPort)
    (hdbp : fx1.dbQueryPort = fx2.dbQueryPort)
    (hgwp : fx1.hostGwPort = fx2.hostGwPort)
    (hrep : fx1.reportPort = fx2.reportPort)
    (hfin : fx1.finishPort = fx2.finishPort)
    (hsch : fx1.schemaOf = fx2.schemaOf)
    (hparse : fx1.parseData = fx2.parseData)
    (hinb : fx1.getInbox = fx2.getInbox)
    (hres : fx1.buildResult = fx2.buildResult)
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) :
    buildEnvM fx1 sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts none =
      buildEnvM fx2 sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts none := by
  cases fx1; cases fx2
  simp only at hgate hwd hstore hreason hcalls hpers hdb hgwu hgwt hmcpEnv hmcpDisc hmcpErr hrec hdbp hgwp hrep hfin hsch hparse hinb hres
  subst hgate hwd hstore hreason hcalls hpers hdb hgwu hgwt hmcpEnv hmcpDisc hmcpErr hrec hdbp hgwp hrep hfin hsch hparse hinb hres
  rfl

theorem buildEnvM_no_mcp_skips_discover {m : Type → Type} [Monad m] [LawfulMonad m]
    {Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut : Type}
    (fx1 fx2 : BuildEnvEffects m Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut)
    (hgate : fx1.getGate = fx2.getGate)
    (hwd : fx1.getWorkdir = fx2.getWorkdir)
    (hstore : fx1.newStore = fx2.newStore)
    (hreason : fx1.startReason = fx2.startReason)
    (hcalls : fx1.newCalls = fx2.newCalls)
    (hpers : fx1.newPersisted = fx2.newPersisted)
    (hmem : fx1.mkMemPorts = fx2.mkMemPorts)
    (hdb : fx1.getDbQueryEnv = fx2.getDbQueryEnv)
    (hgwu : fx1.getHostGwUrlEnv = fx2.getHostGwUrlEnv)
    (hgwt : fx1.getHostGwTokenEnv = fx2.getHostGwTokenEnv)
    (hmcp1 : fx1.getMcpServersEnv = pure none)
    (hmcp2 : fx2.getMcpServersEnv = pure none)
    (hrec : fx1.recallPort = fx2.recallPort)
    (hdbp : fx1.dbQueryPort = fx2.dbQueryPort)
    (hgwp : fx1.hostGwPort = fx2.hostGwPort)
    (hrep : fx1.reportPort = fx2.reportPort)
    (hfin : fx1.finishPort = fx2.finishPort)
    (hsch : fx1.schemaOf = fx2.schemaOf)
    (hparse : fx1.parseData = fx2.parseData)
    (hinb : fx1.getInbox = fx2.getInbox)
    (hres : fx1.buildResult = fx2.buildResult)
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (mem : Option MemoryWiring.Wiring) :
    buildEnvM fx1 sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts mem =
      buildEnvM fx2 sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts mem := by
  cases fx1; cases fx2
  simp only at hgate hwd hstore hreason hcalls hpers hmem hdb hgwu hgwt hmcp1 hmcp2 hrec hdbp hgwp hrep hfin hsch hparse hinb hres
  subst hgate hwd hstore hreason hcalls hpers hmem hdb hgwu hgwt hrec hdbp hgwp hrep hfin hsch hparse hinb hres
  have hnone : McpClient.parseServerConfigs none = .ok [] :=
    McpClient.parseServerConfigs_empty none rfl
  simp only [buildEnvM, hmcp1, hmcp2, pure_bind, discoverMcpPortsM, hnone]

/-! ## Queue opening, setup, gate, and inbox orchestration (`openQueue`, `setupKit`, `setupFor`, `gateFromEnv`, `inboxFor`) -/

/-- Monadic orchestration of `Lung.Roles.openQueue`: creates the queue directory, opens `queue.journal`,
redacts appended records via `Policy.redactText`, and projects entries via `queueRecords`. -/
def openQueueM {m : Type → Type} [Monad m] {Jr : Type}
    (createDirAll : System.FilePath → m Unit)
    (openJournal : String → m (Jr × Array Entry))
    (appendRecord : Jr → Entry → m Unit)
    (dir : System.FilePath) : m ((String → String → m Unit) × Array (String × String)) := do
  createDirAll dir
  let path := (dir / "queue.journal").toString
  let (jr, entries) ← openJournal path
  pure (fun kind j => appendRecord jr (.record kind (Policy.redactText j)), queueRecords entries)

theorem openQueueM_eq {Jr : Type}
    (createDirAll : System.FilePath → Id Unit)
    (openJournal : String → Id (Jr × Array Entry))
    (appendRecord : Jr → Entry → Id Unit)
    (dir : System.FilePath) :
    (openQueueM createDirAll openJournal appendRecord dir).2 =
      queueRecords (openJournal (dir / "queue.journal").toString).2 := rfl

example :
    (openQueueM (m := Id) (fun _ => ()) (fun _ => ((), #[.header "h", .record "task" "t1"])) (fun _ _ => ()) (System.FilePath.mk "/q")).2 =
      #[("task", "t1")] := by
  decide

/-- Monadic orchestration of `Lung.Roles.natEnv`: reads environment variable `k` and parses it
with `RoleGuard.parseNat`, falling back to `d` when unset or non-decimal. -/
def natEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (k : String) (d : Nat) : m Nat := do
  pure (RoleGuard.parseNat (← getEnv k) d)

theorem natEnvM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (k : String) (d : Nat) :
    natEnvM (fun _ => (pure none : m (Option String))) k d = pure d := by
  simp [natEnvM, RoleGuard.parseNat_none]

theorem natEnvM_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (v k : String) (d : Nat) :
    natEnvM (fun _ => (pure (some v) : m (Option String))) k d = pure (RoleGuard.parseNat (some v) d) := by
  simp [natEnvM]

example : natEnvM (m := Id) (fun _ => some "42") "LUNG_DEPTH" 0 = RoleGuard.parseNat (some "42") 0 := rfl
example : natEnvM (m := Id) (fun _ => none) "LUNG_DEPTH" 7 = 7 := rfl

/-- Effect callbacks for `setupKitM`: every side-effecting step of building a solo role kit. -/
structure SetupKitEffects (m : Type → Type) (Sandbox StopRef SetupOut : Type) where
  getEnv        : String → m (Option String)
  currentDir    : m String
  throwErr      : ∀ {α : Type}, String → m α
  foundSkills   : String → Bool → m (Array Instructions.Skill)
  agentsFiles   : String → m (Array System.FilePath)
  newSandbox    : PyConfigPrep → m Sandbox
  newStop       : m StopRef
  orientation   : Option String → Bool → Bool → Bool → m String
  buildSetup    : Sandbox → StopRef → String → Bool → Bool → SetupOut

/-- Monadic orchestration of `Lung.Roles.setupKit`: resolves `RoleSetup.Plan`, refuses invalid roles,
discovers skills/agents, builds `PyConfigPrep`, starts the sandbox and stop ref, and assembles `SetupOut`. -/
def setupKitM {m : Type → Type} [Monad m] {Sandbox StopRef SetupOut : Type}
    (fx : SetupKitEffects m Sandbox StopRef SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : m SetupOut := do
  let p ← match planOpt with
    | some p => pure p
    | none => do
      let env ← RoleSetup.vars.mapM fun k => do pure (k, ← fx.getEnv k)
      pure (RoleSetup.plan env (← fx.currentDir))
  if let some why := p.refusal then
    fx.throwErr why
  else
    match p.solo with
    | none => fx.throwErr "no role"
    | some s => do
      let skills ← fx.foundSkills s.work noSkills
      let agents ← if noOrient then pure #[] else fx.agentsFiles s.work
      let prep := pyConfigOf s skills agents pyMs (← fx.getEnv "LUNG_OAUTH_DIR")
      let sb ← fx.newSandbox prep
      let stop ← fx.newStop
      let reviewer := ReviewTool.modeOn reviewerFlag
      let orient ← fx.orientation s.workNamed true noOrient noSkills
      let noPyEnv ← fx.getEnv "LUNG_NO_PYTHON"
      let replyEndsEnv ← fx.getEnv "LUNG_REPLY_ENDS_ROUND"
      let pyOn := pythonEnabled && (noPyEnv != some "1")
      let replyOn := replyEnds || (replyEndsEnv == some "1")
      pure (fx.buildSetup sb stop (kitSysText reviewer orient pyOn replyOn) reviewer pyOn)

theorem setupKitM_refusal {Sandbox StopRef SetupOut : Type}
    (fx : SetupKitEffects (Except String) Sandbox StopRef SetupOut)
    (herr : ∀ {α : Type} (why : String), @fx.throwErr α why = Except.error why)
    (p : RoleSetup.Plan) (why : String) (h : p.refusal = some why)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitM fx (some p) pyMs noOrient noSkills reviewerFlag = .error why := by
  simp only [setupKitM, h, bind, pure, Except.bind, Except.pure]
  exact herr why

theorem setupKitM_no_solo {Sandbox StopRef SetupOut : Type}
    (fx : SetupKitEffects (Except String) Sandbox StopRef SetupOut)
    (herr : ∀ {α : Type} (why : String), @fx.throwErr α why = Except.error why)
    (p : RoleSetup.Plan) (href : p.refusal = none) (hsolo : p.solo = none)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitM fx (some p) pyMs noOrient noSkills reviewerFlag = .error "no role" := by
  simp only [setupKitM, href, hsolo, bind, pure, Except.bind, Except.pure]
  exact herr "no role"

theorem setupKitM_noOrient_skips_agents {m : Type → Type} [Monad m] {Sandbox StopRef SetupOut : Type}
    (fx1 fx2 : SetupKitEffects m Sandbox StopRef SetupOut)
    (henv : fx1.getEnv = fx2.getEnv)
    (hcur : fx1.currentDir = fx2.currentDir)
    (herr : @fx1.throwErr = @fx2.throwErr)
    (hsk : fx1.foundSkills = fx2.foundSkills)
    (hsb : fx1.newSandbox = fx2.newSandbox)
    (hst : fx1.newStop = fx2.newStop)
    (hor : fx1.orientation = fx2.orientation)
    (hbld : fx1.buildSetup = fx2.buildSetup)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat) (noSkills reviewerFlag : Bool) :
    setupKitM fx1 planOpt pyMs true noSkills reviewerFlag =
      setupKitM fx2 planOpt pyMs true noSkills reviewerFlag := by
  cases fx1; cases fx2
  simp only at henv hcur herr hsk hsb hst hor hbld
  subst henv hcur herr hsk hsb hst hor hbld
  simp only [setupKitM, ite_true]

example :
    let fx : SetupKitEffects (Except String) Unit Unit Unit :=
      { getEnv := fun _ => .ok none, currentDir := .ok ".", throwErr := fun why => .error why,
        foundSkills := fun _ _ => .ok #[], agentsFiles := fun _ => .ok #[],
        newSandbox := fun _ => .ok (), newStop := .ok (), orientation := fun _ _ _ _ => .ok "",
        buildSetup := fun _ _ _ _ _ => () }
    setupKitM fx (some { refusal := some "bad role" }) 1000 false false false = .error "bad role" := by
  decide

/-- Static effect-callback bundle for `setupKitFromHooksM`, decoupling `Lung.Roles.setupKit`
from constructing `SetupKitEffects` in `impl/`. -/
structure SetupKitHooks (m : Type → Type) (Sandbox StopRef ToolPort SetupOut : Type) where
  getEnv      : String → m (Option String)
  currentDir  : m String
  throwErr    : ∀ {α : Type}, String → m α
  foundSkills : String → Bool → m (Array Instructions.Skill)
  agentsFiles : String → m (Array System.FilePath)
  newSandbox  : PyConfigPrep → m Sandbox
  newStop     : m StopRef
  orientation : Option String → Bool → Bool → Bool → m String
  pythonPort  : Sandbox → StopRef → ToolPort
  mkSetup     : Array ToolPort → String → Sandbox → StopRef → Bool → SetupOut

/-- `docs/composable-engagements/first-contact.md`, “still advertised `python`”:
    the same decision that omits the Python preamble must omit its executable port.
    This concerns the built-in port only, not authority of independently attached tools. -/
def pythonKit {Port : Type} (enabled : Bool) (mk : Unit → Port) : Array Port :=
  if enabled then #[mk ()] else #[]

theorem pythonKit_disabled {Port : Type} (mk : Unit → Port) :
    pythonKit false mk = #[] := rfl

theorem pythonKit_enabled {Port : Type} (mk : Unit → Port) :
    pythonKit true mk = #[mk ()] := rfl

example : pythonKit true (fun _ => "python") = #["python"] ∧
    pythonKit false (fun _ => "python") = #[] := ⟨rfl, rfl⟩

/-- Build `SetupKitEffects` from `SetupKitHooks` and run `setupKitM`. -/
def setupKitFromHooksM {m : Type → Type} [Monad m] {Sandbox StopRef ToolPort SetupOut : Type}
    (h : SetupKitHooks m Sandbox StopRef ToolPort SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : m SetupOut :=
  let fx : SetupKitEffects m Sandbox StopRef SetupOut :=
    { getEnv := h.getEnv
      currentDir := h.currentDir
      throwErr := h.throwErr
      foundSkills := h.foundSkills
      agentsFiles := h.agentsFiles
      newSandbox := h.newSandbox
      newStop := h.newStop
      orientation := h.orientation
      buildSetup := fun sb stop sysText reviewer pyOn =>
        h.mkSetup (pythonKit pyOn (fun _ => h.pythonPort sb stop)) sysText sb stop reviewer }
  setupKitM fx planOpt pyMs noOrient noSkills reviewerFlag pythonEnabled replyEnds

theorem setupKitFromHooksM_eq {m : Type → Type} [Monad m] {Sandbox StopRef ToolPort SetupOut : Type}
    (h : SetupKitHooks m Sandbox StopRef ToolPort SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) :
    setupKitFromHooksM h planOpt pyMs noOrient noSkills reviewerFlag =
      setupKitM
        { getEnv := h.getEnv, currentDir := h.currentDir, throwErr := h.throwErr,
          foundSkills := h.foundSkills, agentsFiles := h.agentsFiles, newSandbox := h.newSandbox,
          newStop := h.newStop, orientation := h.orientation,
          buildSetup := fun sb stop sysText reviewer pyOn =>
            h.mkSetup (pythonKit pyOn (fun _ => h.pythonPort sb stop)) sysText sb stop reviewer }
        planOpt pyMs noOrient noSkills reviewerFlag := rfl

example :
    let h : SetupKitHooks (Except String) Unit Unit Unit Unit :=
      { getEnv := fun _ => .ok none, currentDir := .ok ".", throwErr := fun why => .error why,
        foundSkills := fun _ _ => .ok #[], agentsFiles := fun _ => .ok #[],
        newSandbox := fun _ => .ok (), newStop := .ok (), orientation := fun _ _ _ _ => .ok "",
        pythonPort := fun _ _ => (), mkSetup := fun _ _ _ _ _ => () }
    setupKitFromHooksM h (some { refusal := some "bad role" }) 1000 false false false = .error "bad role" := by
  decide

/-- Monadic orchestration of `Lung.Roles.setupFor`: runs `setupKit`, reads optional `LUNG_INSTRUCTIONS` file,
and appends it to `sysText` via `withInstructions`. -/
def setupForM {m : Type → Type} [Monad m] {SetupOut : Type}
    (mkKit : m SetupOut)
    (getSysText : SetupOut → String)
    (setSysText : SetupOut → String → SetupOut)
    (getInstructionsVar : m (Option String))
    (readFile : String → m String) : m SetupOut := do
  let s ← mkKit
  let extra ← (← getInstructionsVar).mapM readFile
  pure (setSysText s (withInstructions (getSysText s) extra))

theorem setupForM_no_extra_skips_read {m : Type → Type} [Monad m] [LawfulMonad m] {SetupOut : Type}
    (mkKit : m SetupOut) (getSysText : SetupOut → String) (setSysText : SetupOut → String → SetupOut)
    (hset : ∀ s, setSysText s (getSysText s) = s)
    (rf : String → m String) :
    setupForM mkKit getSysText setSysText (pure none) rf = mkKit := by
  simp only [setupForM, Option.mapM_none, pure_bind]
  have hfn : (fun s => pure (setSysText s (withInstructions (getSysText s) none))) = (pure : SetupOut → m SetupOut) := by
    funext s; rw [show withInstructions (getSysText s) none = getSysText s from rfl, hset s]
  rw [hfn, bind_pure]

example :
    setupForM (m := Id) (pure "base") id (fun _ t => t) (pure (some "p")) (fun _ => "extra") = "base

extra" := rfl

/-- Monadic orchestration of `Lung.Roles.gateFromEnv`: reads gate environment variables,
computes `RoleGuard.gateRounds`, and builds the verifier config when enabled. -/
def gateFromEnvM {m : Type → Type} [Monad m] {CfgOut : Type}
    (getEnv : String → m (Option String))
    (getVar : String → m (Option String))
    (mkCfg : Option String → Option String → Bool → String → CfgOut)
    (work : String) (hasMembers : Bool) : m (Option CfgOut × Nat) := do
  let pattern ← getEnv "LUNG_REQUIRE_PATTERN"
  let verify ← getEnv "LUNG_VERIFY"
  let requireChange := (← getEnv "LUNG_REQUIRE_CHANGE").isSome
  let roundsEnv ← getVar "LUNG_VERIFY_ROUNDS"
  match RoleGuard.gateRounds pattern verify requireChange hasMembers roundsEnv with
  | none => pure (none, 0)
  | some rounds => pure (some (mkCfg pattern verify requireChange work), rounds)

theorem gateFromEnvM_off {CfgOut : Type}
    (getEnv : String → Id (Option String)) (getVar : String → Id (Option String))
    (mkCfg : Option String → Option String → Bool → String → CfgOut)
    (work : String)
    (hp : getEnv "LUNG_REQUIRE_PATTERN" = none)
    (hv : getEnv "LUNG_VERIFY" = none)
    (hc : getEnv "LUNG_REQUIRE_CHANGE" = none) :
    gateFromEnvM getEnv getVar mkCfg work false = (none, 0) := by
  show (match RoleGuard.gateRounds (getEnv "LUNG_REQUIRE_PATTERN") (getEnv "LUNG_VERIFY")
      (getEnv "LUNG_REQUIRE_CHANGE").isSome false (getVar "LUNG_VERIFY_ROUNDS") with
      | none => (none, 0) | some rounds => (some (mkCfg _ _ _ work), rounds)) = (none, 0)
  rw [hp, hv, hc]
  rfl

theorem gateFromEnvM_on {CfgOut : Type}
    (getEnv : String → Id (Option String)) (getVar : String → Id (Option String))
    (mkCfg : Option String → Option String → Bool → String → CfgOut)
    (work : String) (hasMembers : Bool) (rounds : Nat)
    (h : RoleGuard.gateRounds (getEnv "LUNG_REQUIRE_PATTERN") (getEnv "LUNG_VERIFY")
        (getEnv "LUNG_REQUIRE_CHANGE").isSome hasMembers (getVar "LUNG_VERIFY_ROUNDS") = some rounds) :
    gateFromEnvM getEnv getVar mkCfg work hasMembers =
      (some (mkCfg (getEnv "LUNG_REQUIRE_PATTERN") (getEnv "LUNG_VERIFY") (getEnv "LUNG_REQUIRE_CHANGE").isSome work), rounds) := by
  change (match RoleGuard.gateRounds (getEnv "LUNG_REQUIRE_PATTERN") (getEnv "LUNG_VERIFY")
      (getEnv "LUNG_REQUIRE_CHANGE").isSome hasMembers (getVar "LUNG_VERIFY_ROUNDS") with
      | none => (none, 0) | some rounds => (some (mkCfg _ _ _ work), rounds)) = _
  rw [h]

example :
    gateFromEnvM (m := Id) (fun _ => none) (fun _ => none) (fun _ _ _ w => w) "/w" false = (none, 0) := rfl

/-- Monadic orchestration of `Lung.Roles.inboxFor`: resolves `Instances.inboxOf` from `LUNG_INBOX`
and `jpath`, and wraps it with the backend constructor. -/
def inboxForM {m : Type → Type} [Monad m] {Backend : Type}
    (getVar : String → m (Option String))
    (dirBackend : String → Backend)
    (jpath : String) : m (Option Backend) := do
  pure (some (dirBackend (Instances.inboxOf (← getVar "LUNG_INBOX") jpath)))

theorem inboxForM_eq {Backend : Type}
    (getVar : String → Id (Option String))
    (dirBackend : String → Backend)
    (jpath : String) :
    inboxForM getVar dirBackend jpath = some (dirBackend (Instances.inboxOf (getVar "LUNG_INBOX") jpath)) := rfl

example :
    inboxForM (m := Id) (fun _ => none) id "/tmp/run.journal" = some "/tmp/run.journal.inbox" := rfl

/-! ## `setupKit` and `buildEnv` hook/effect assembly (`setupKitMFromHooks`, `mkMemPortsM`, `buildEnvFromHooksM`) -/

/-- Run `setupKitFromHooksM` from raw effect callbacks rather than a `SetupKitHooks` record,
keeping `SetupKitHooks` assembly out of `impl/Lung/Roles.lean`. -/
def setupKitMFromHooks {m : Type → Type} [Monad m] {Sandbox StopRef ToolPort SetupOut : Type}
    (getEnv : String → m (Option String))
    (currentDir : m String)
    (throwErr : ∀ {α : Type}, String → m α)
    (foundSkills : String → Bool → m (Array Instructions.Skill))
    (agentsFiles : String → m (Array System.FilePath))
    (newSandbox : PyConfigPrep → m Sandbox)
    (newStop : m StopRef)
    (orientation : Option String → Bool → Bool → Bool → m String)
    (pythonPort : Sandbox → StopRef → ToolPort)
    (mkSetup : Array ToolPort → String → Sandbox → StopRef → Bool → SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : m SetupOut :=
  setupKitFromHooksM
    { getEnv, currentDir, throwErr, foundSkills, agentsFiles, newSandbox, newStop, orientation, pythonPort, mkSetup }
    planOpt pyMs noOrient noSkills reviewerFlag pythonEnabled replyEnds

theorem setupKitMFromHooks_eq {m : Type → Type} [Monad m] {Sandbox StopRef ToolPort SetupOut : Type}
    (getEnv : String → m (Option String)) (currentDir : m String) (throwErr : ∀ {α : Type}, String → m α)
    (foundSkills : String → Bool → m (Array Instructions.Skill)) (agentsFiles : String → m (Array System.FilePath))
    (newSandbox : PyConfigPrep → m Sandbox) (newStop : m StopRef)
    (orientation : Option String → Bool → Bool → Bool → m String)
    (pythonPort : Sandbox → StopRef → ToolPort) (mkSetup : Array ToolPort → String → Sandbox → StopRef → Bool → SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitMFromHooks getEnv currentDir throwErr foundSkills agentsFiles newSandbox newStop orientation pythonPort mkSetup
      planOpt pyMs noOrient noSkills reviewerFlag =
      setupKitFromHooksM
        { getEnv, currentDir, throwErr, foundSkills, agentsFiles, newSandbox, newStop, orientation, pythonPort, mkSetup }
        planOpt pyMs noOrient noSkills reviewerFlag := rfl

theorem setupKitMFromHooks_refusal {Sandbox StopRef ToolPort SetupOut : Type}
    (getEnv : String → Except String (Option String)) (currentDir : Except String String)
    (foundSkills : String → Bool → Except String (Array Instructions.Skill))
    (agentsFiles : String → Except String (Array System.FilePath))
    (newSandbox : PyConfigPrep → Except String Sandbox) (newStop : Except String StopRef)
    (orientation : Option String → Bool → Bool → Bool → Except String String)
    (pythonPort : Sandbox → StopRef → ToolPort) (mkSetup : Array ToolPort → String → Sandbox → StopRef → Bool → SetupOut)
    (p : RoleSetup.Plan) (why : String) (h : p.refusal = some why)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitMFromHooks getEnv currentDir (fun w => .error w) foundSkills agentsFiles newSandbox newStop orientation pythonPort mkSetup
      (some p) pyMs noOrient noSkills reviewerFlag = .error why :=
  setupKitM_refusal _ (fun _ => rfl) p why h pyMs noOrient noSkills reviewerFlag

example :
    setupKitMFromHooks (m := Except String) (fun _ => .ok none) (.ok ".") (fun w => .error w)
      (fun _ _ => .ok #[]) (fun _ => .ok #[]) (fun _ => .ok ()) (.ok ())
      (fun _ _ _ _ => .ok "") (fun _ _ => ()) (fun _ _ _ _ _ => ())
      (some { refusal := some "bad role" }) 1000 false false false = .error "bad role" := by
  decide

/-- Assemble memory tool ports for `buildEnv` over typed effect callbacks: resolves `runId` via
`MemoryRetain.runIdOf` and `MemoryRetain.freshId`, allocates the note counter, increments `persistedR`
on each persist hook and triggers `die n` when `HostDrive.crashesAt crashN n` holds. -/
def mkMemPortsM {m : Type → Type} [Monad m] {Port StoreRef PersistedRef CountRef PayloadT : Type}
    (getEnv : String → m (Option String))
    (randomBytes : Nat → m (List Nat))
    (mkCount : Nat → m CountRef)
    (storePut : StoreRef → String → m PayloadT)
    (modifyPersisted : PersistedRef → (Nat → Nat × Nat) → m Nat)
    (onlyIf : Bool → m Unit → Unit → m Unit)
    (die : Nat → m Unit)
    (portsOf : String → CountRef → (String → m PayloadT) → m Unit → Array Port)
    (priorNotes : Nat) (crashN : Option Nat)
    (storeR : StoreRef) (persistedR : PersistedRef) : m (Array Port) := do
  let runId := MemoryRetain.runIdOf (← getEnv MemoryRetain.runIdVar)
    (MemoryRetain.freshId (← randomBytes 8))
  let count ← mkCount priorNotes
  let put (t : String) : m PayloadT := storePut storeR t
  let hook : m Unit := do
    let n ← modifyPersisted persistedR fun n => (n + 1, n + 1)
    onlyIf (HostDrive.crashesAt crashN n) (die n) ()
  pure (portsOf runId count put hook)

theorem mkMemPortsM_runId {Port StoreRef PersistedRef CountRef PayloadT : Type}
    (envRunId : Option String) (bs : List Nat) (count0 : CountRef)
    (storePut : StoreRef → String → Id PayloadT)
    (modifyPersisted : PersistedRef → (Nat → Nat × Nat) → Id Nat)
    (onlyIf : Bool → Id Unit → Unit → Id Unit)
    (die : Nat → Id Unit)
    (portsOf : String → CountRef → (String → Id PayloadT) → Id Unit → Array Port)
    (priorNotes : Nat) (crashN : Option Nat)
    (storeR : StoreRef) (persistedR : PersistedRef) :
    mkMemPortsM (m := Id) (fun _ => envRunId) (fun _ => bs) (fun _ => count0)
      storePut modifyPersisted onlyIf die portsOf priorNotes crashN storeR persistedR =
      portsOf (MemoryRetain.runIdOf envRunId (MemoryRetain.freshId bs)) count0 (storePut storeR)
        (let n := modifyPersisted persistedR fun n => (n + 1, n + 1)
         onlyIf (HostDrive.crashesAt crashN n) (die n) ()) := rfl

theorem mkMemPortsM_no_crash {Port StoreRef PersistedRef CountRef PayloadT : Type}
    (getEnv : String → Id (Option String)) (randomBytes : Nat → Id (List Nat))
    (mkCount : Nat → Id CountRef) (storePut : StoreRef → String → Id PayloadT)
    (modifyPersisted : PersistedRef → (Nat → Nat × Nat) → Id Nat)
    (die : Nat → Id Unit)
    (portsOf : String → CountRef → (String → Id PayloadT) → Id Unit → Array Port)
    (priorNotes : Nat) (storeR : StoreRef) (persistedR : PersistedRef) :
    mkMemPortsM getEnv randomBytes mkCount storePut modifyPersisted
      (fun flag act dflt => if flag then act else dflt) die portsOf priorNotes none storeR persistedR =
      portsOf (MemoryRetain.runIdOf (getEnv MemoryRetain.runIdVar) (MemoryRetain.freshId (randomBytes 8)))
        (mkCount priorNotes) (storePut storeR) () := by
  simp [mkMemPortsM, HostDrive.crashesAt_none, bind, pure]

example :
    mkMemPortsM (m := Id) (fun _ => some "run-1") (fun _ => [0, 1]) (fun n => n)
      (fun _ _ => ()) (fun _ f => (f 0).1) (fun b a d => if b then a else d) (fun _ => ())
      (fun rid cnt _ _ => #[rid ++ ":" ++ toString cnt]) 3 none () () = #["run-1:3"] := rfl

/-- Bundle of raw effect callbacks for `buildEnvFromHooksM`, keeping `BuildEnvEffects` and `mkMemPorts`
assembly out of `impl/Lung/Roles.lean`. -/
structure BuildEnvHooks (m : Type → Type) (Port StoreRef CallsRef PersistedRef CountRef PayloadT GateCfg InboxBackend EnvOut : Type) where
  startReason     : m Unit
  getWorkdir      : m (Option String)
  getGate         : String → m (Option GateCfg × Nat)
  newStore        : m StoreRef
  newCalls        : m CallsRef
  newPersisted    : m PersistedRef
  getEnv          : String → m (Option String)
  randomBytes     : Nat → m (List Nat)
  mkCount         : Nat → m CountRef
  storePut        : StoreRef → String → m PayloadT
  modifyPersisted : PersistedRef → (Nat → Nat × Nat) → m Nat
  onlyIf          : Bool → m Unit → Unit → m Unit
  die             : Nat → m Unit
  memPortsOf      : String → CountRef → (String → m PayloadT) → m Unit → Array Port
  getDbQueryEnv     : m (Option String)
  getHostGwUrlEnv   : m (Option String)
  getHostGwTokenEnv : m (Option String)
  getMcpServersEnv  : m (Option String)
  discoverMcpPorts  : List McpClient.McpServerConfig → m (Array Port)
  onMcpErr          : String → m (Array Port)
  recallPort        : StoreRef → Port
  dbQueryPort       : Port
  hostGwPort        : Port
  reportPort      : Port
  finishPort      : CallsRef → Port
  schemaOf        : Port → LeanJson.Compat.Json
  parseData       : String → Option LeanJson.Value
  getInbox        : m (Option InboxBackend)
  buildResult     : StoreRef → CallsRef → PersistedRef → Option GateCfg → Nat → Option InboxBackend → BuildEnvPlan Port → m EnvOut

/-- Assemble `BuildEnvEffects` (including `mkMemPortsM`) from `BuildEnvHooks` and run `buildEnvM`. -/
def buildEnvFromHooksM {m : Type → Type} [Monad m]
    {Port StoreRef CallsRef PersistedRef CountRef PayloadT GateCfg InboxBackend EnvOut : Type}
    (h : BuildEnvHooks m Port StoreRef CallsRef PersistedRef CountRef PayloadT GateCfg InboxBackend EnvOut)
    (priorNotes : Nat) (crashN : Option Nat)
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) (mem : Option MemoryWiring.Wiring) : m EnvOut := do
  h.startReason
  let fx : BuildEnvEffects m Port StoreRef CallsRef PersistedRef GateCfg InboxBackend EnvOut :=
    { getWorkdir := h.getWorkdir
      getGate := h.getGate
      newStore := h.newStore
      startReason := pure ()
      newCalls := h.newCalls
      newPersisted := h.newPersisted
      mkMemPorts := mkMemPortsM h.getEnv h.randomBytes h.mkCount h.storePut h.modifyPersisted h.onlyIf h.die h.memPortsOf priorNotes crashN
      getDbQueryEnv := h.getDbQueryEnv
      getHostGwUrlEnv := h.getHostGwUrlEnv
      getHostGwTokenEnv := h.getHostGwTokenEnv
      getMcpServersEnv := h.getMcpServersEnv
      discoverMcpPorts := h.discoverMcpPorts
      onMcpErr := h.onMcpErr
      recallPort := h.recallPort
      dbQueryPort := h.dbQueryPort
      hostGwPort := h.hostGwPort
      reportPort := h.reportPort
      finishPort := h.finishPort
      schemaOf := h.schemaOf
      parseData := h.parseData
      getInbox := h.getInbox
      buildResult := h.buildResult }
  buildEnvM fx sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts mem

theorem buildEnvFromHooksM_no_mem_skips_memPorts {m : Type → Type} [Monad m]
    {Port StoreRef CallsRef PersistedRef CountRef PayloadT GateCfg InboxBackend EnvOut : Type}
    (h1 h2 : BuildEnvHooks m Port StoreRef CallsRef PersistedRef CountRef PayloadT GateCfg InboxBackend EnvOut)
    (hsr : h1.startReason = h2.startReason)
    (hwd : h1.getWorkdir = h2.getWorkdir)
    (hgate : h1.getGate = h2.getGate)
    (hstore : h1.newStore = h2.newStore)
    (hcalls : h1.newCalls = h2.newCalls)
    (hpers : h1.newPersisted = h2.newPersisted)
    (hdb : h1.getDbQueryEnv = h2.getDbQueryEnv)
    (hgwu : h1.getHostGwUrlEnv = h2.getHostGwUrlEnv)
    (hgwt : h1.getHostGwTokenEnv = h2.getHostGwTokenEnv)
    (hmcpEnv : h1.getMcpServersEnv = h2.getMcpServersEnv)
    (hmcpDisc : h1.discoverMcpPorts = h2.discoverMcpPorts)
    (hmcpErr : h1.onMcpErr = h2.onMcpErr)
    (hrec : h1.recallPort = h2.recallPort)
    (hdbp : h1.dbQueryPort = h2.dbQueryPort)
    (hgwp : h1.hostGwPort = h2.hostGwPort)
    (hrep : h1.reportPort = h2.reportPort)
    (hfin : h1.finishPort = h2.finishPort)
    (hsch : h1.schemaOf = h2.schemaOf)
    (hparse : h1.parseData = h2.parseData)
    (hinb : h1.getInbox = h2.getInbox)
    (hres : h1.buildResult = h2.buildResult)
    (priorNotes : Nat) (crashN : Option Nat)
    (sessionFlag chatFlag reviewer hasMembers hasSandbox : Bool)
    (setupPorts : Array Port) :
    buildEnvFromHooksM h1 priorNotes crashN sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts none =
      buildEnvFromHooksM h2 priorNotes crashN sessionFlag chatFlag reviewer hasMembers hasSandbox setupPorts none := by
  cases h1; cases h2
  simp only at hsr hwd hgate hstore hcalls hpers hdb hgwu hgwt hmcpEnv hmcpDisc hmcpErr hrec hdbp hgwp hrep hfin hsch hparse hinb hres
  subst hsr hwd hgate hstore hcalls hpers hdb hgwu hgwt hmcpEnv hmcpDisc hmcpErr hrec hdbp hgwp hrep hfin hsch hparse hinb hres
  simp only [buildEnvFromHooksM]
  congr 1

example :
    let h : BuildEnvHooks Id String Unit Unit Unit Unit Unit Unit Unit (BuildEnvPlan String) :=
      { startReason := (), getWorkdir := none, getGate := fun _ => (none, 0),
        newStore := (), newCalls := (), newPersisted := (),
        getEnv := fun _ => none, randomBytes := fun _ => [], mkCount := fun _ => (),
        storePut := fun _ _ => (), modifyPersisted := fun _ _ => 0,
        onlyIf := fun _ _ _ => (), die := fun _ => (), memPortsOf := fun _ _ _ _ => #[],
        getDbQueryEnv := none, getHostGwUrlEnv := none, getHostGwTokenEnv := none,
        getMcpServersEnv := none, discoverMcpPorts := fun _ => #[], onMcpErr := fun _ => #[],
        recallPort := fun _ => "recall", dbQueryPort := "db", hostGwPort := "gw",
        reportPort := "report", finishPort := fun _ => "finish",
        schemaOf := fun _ => LeanJson.Compat.Json.null, parseData := fun _ => none,
        getInbox := none, buildResult := fun _ _ _ _ _ _ plan => plan }
    (buildEnvFromHooksM h 0 none true false false false true #["py"] none).toolCount = 3 := by
  decide

/-! ## Hook-bundle wiring for `openQueue`, `setupKit`, and `buildEnv` (`pyConfigToStrike`, `openQueueWithFencedM`, `SetupKitWireHooks`, `BuildEnvWireHooks`) -/

/-- Convert `PyConfigPrep` into `PyStrike.Config m`, keeping the 12-field record construction in `LungSpec.RolesRead`. -/
def pyConfigToStrike {m : Type → Type} (p : PyConfigPrep) : PyStrike.Config m :=
  { store := p.store
    workdir := p.workdir
    skills := p.skills
    agentsSeen := p.agentsSeen
    workReadOnly := p.workReadOnly
    protect := p.protect
    roExtra := p.roExtra
    pathExtra := p.pathExtra
    network := p.network
    oauthDir := p.oauthDir
    timeoutMs := p.timeoutMs
    jailMode := p.jailMode }

theorem pyConfigToStrike_store {m : Type → Type} (p : PyConfigPrep) :
    (pyConfigToStrike (m := m) p).store = p.store := rfl

theorem pyConfigToStrike_timeoutMs {m : Type → Type} (p : PyConfigPrep) :
    (pyConfigToStrike (m := m) p).timeoutMs = p.timeoutMs := rfl

theorem pyConfigToStrike_jailMode {m : Type → Type} (p : PyConfigPrep) :
    (pyConfigToStrike (m := m) p).jailMode = p.jailMode := rfl

theorem pyConfigToStrike_policy {m : Type → Type} (p : PyConfigPrep) :
    (pyConfigToStrike (m := m) p).policy =
      { store := p.store.toString
        workdir := p.workdir.toString
        skills := (p.skills.map fun (name, d) => (name, d.toString)).toList
        agentsSeen := p.agentsSeen
        workReadOnly := p.workReadOnly
        protect := (p.protect.map (·.toString)).toList
        roExtra := (p.roExtra.map (·.toString)).toList
        pathExtra := p.pathExtra
        network := p.network
        oauthDir := p.oauthDir
        mode := p.jailMode } := rfl

example :
    let s : RoleSetup.SoloSetup :=
      { work := "/w", state := "/s", readOnlyPaths := ["/ro"], protect := [".git"],
        workReadOnly := false, pathExtra := "", network := false, workNamed := none,
        jailMode := .container }
    let cfg := pyConfigToStrike (m := Id) (pyConfigOf s #[] #[] 5000 (some "/oauth"))
    cfg.oauthDir = "/oauth" ∧ cfg.jailMode = .container ∧ cfg.policy.usesBwrap = false := by
  decide

/-- Monadic orchestration of `Lung.Roles.openQueue` over fenced-log and journal primitives. -/
def openQueueWithFencedM {m : Type → Type} [Monad m] {LogBackend Jr : Type}
    (createDirAll : System.FilePath → m Unit)
    (fileLogFenced : String → m LogBackend)
    (openJournal : LogBackend → Option String → m (Jr × Array Entry))
    (appendRecord : Jr → Entry → m Unit)
    (dir : System.FilePath) : m ((String → String → m Unit) × Array (String × String)) :=
  openQueueM createDirAll
    (fun path => do openJournal (← fileLogFenced path) (some path))
    appendRecord dir

theorem openQueueWithFencedM_eq {LogBackend Jr : Type}
    (createDirAll : System.FilePath → Id Unit)
    (fileLogFenced : String → Id LogBackend)
    (openJournal : LogBackend → Option String → Id (Jr × Array Entry))
    (appendRecord : Jr → Entry → Id Unit)
    (dir : System.FilePath) :
    (openQueueWithFencedM createDirAll fileLogFenced openJournal appendRecord dir).2 =
      queueRecords (openJournal (fileLogFenced (dir / "queue.journal").toString) (some (dir / "queue.journal").toString)).2 := rfl

example :
    (openQueueWithFencedM (m := Id) (fun _ => ()) (fun _ => ())
      (fun _ _ => ((), #[.header "h", .record "task" "t1"])) (fun _ _ => ())
      (System.FilePath.mk "/q")).2 = #[("task", "t1")] := by
  decide

/-- Static hook bundle for `setupKitWithHooksM`, decoupling `Lung.Roles.setupKit` from constructing
`PyStrike.Config`, `StopRef`, and `SetupKitHooks` inline. -/
structure SetupKitWireHooks (m : Type → Type) (Ref : Type → Type)
    (Sandbox OutcomeT ToolPort SetupOut : Type) where
  getEnv      : String → m (Option String)
  currentDir  : m String
  throwErr    : ∀ {α : Type}, String → m α
  foundSkills : String → Bool → m (Array Instructions.Skill)
  agentsFiles : String → m (Array System.FilePath)
  newSandbox  : PyStrike.Config m → m Sandbox
  mkRef       : ∀ {α : Type}, α → m (Ref α)
  orientation : Option String → Bool → Bool → Bool → m String
  pythonPort  : Sandbox → Ref (Option OutcomeT) → ToolPort
  mkSetup     : Array ToolPort → String → Sandbox → Ref (Option OutcomeT) → Bool → SetupOut

/-- Run `setupKitMFromHooks` from a `SetupKitWireHooks` bundle. -/
def setupKitWithHooksM {m : Type → Type} [Monad m] {Ref : Type → Type}
    {Sandbox OutcomeT ToolPort SetupOut : Type}
    (h : SetupKitWireHooks m Ref Sandbox OutcomeT ToolPort SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : m SetupOut :=
  setupKitMFromHooks
    h.getEnv
    h.currentDir
    h.throwErr
    h.foundSkills
    h.agentsFiles
    (fun prep => h.newSandbox (pyConfigToStrike prep))
    (h.mkRef (none : Option OutcomeT))
    h.orientation
    h.pythonPort
    h.mkSetup
    planOpt pyMs noOrient noSkills reviewerFlag pythonEnabled replyEnds

theorem setupKitWithHooksM_refusal {Ref : Type → Type} {Sandbox OutcomeT ToolPort SetupOut : Type}
    (h : SetupKitWireHooks (Except String) Ref Sandbox OutcomeT ToolPort SetupOut)
    (herr : ∀ {α : Type} (why : String), @h.throwErr α why = Except.error why)
    (p : RoleSetup.Plan) (why : String) (href : p.refusal = some why)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitWithHooksM h (some p) pyMs noOrient noSkills reviewerFlag = .error why :=
  setupKitM_refusal _ herr p why href pyMs noOrient noSkills reviewerFlag

theorem setupKitWithHooksM_no_solo {Ref : Type → Type} {Sandbox OutcomeT ToolPort SetupOut : Type}
    (h : SetupKitWireHooks (Except String) Ref Sandbox OutcomeT ToolPort SetupOut)
    (herr : ∀ {α : Type} (why : String), @h.throwErr α why = Except.error why)
    (p : RoleSetup.Plan) (href : p.refusal = none) (hsolo : p.solo = none)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitWithHooksM h (some p) pyMs noOrient noSkills reviewerFlag = .error "no role" :=
  setupKitM_no_solo _ herr p href hsolo pyMs noOrient noSkills reviewerFlag

example :
    let h : SetupKitWireHooks (Except String) (fun α => α) Unit Unit Unit Unit :=
      { getEnv := fun _ => .ok none, currentDir := .ok ".", throwErr := fun why => .error why,
        foundSkills := fun _ _ => .ok #[], agentsFiles := fun _ => .ok #[],
        newSandbox := fun _ => .ok (), mkRef := fun a => .ok a,
        orientation := fun _ _ _ _ => .ok "", pythonPort := fun _ _ => (),
        mkSetup := fun _ _ _ _ _ => () }
    setupKitWithHooksM h (some { refusal := some "bad role" }) 1000 false false false = .error "bad role" := by
  decide

/-- Static hook bundle for `buildEnvWithHooksM`, moving `BuildEnvHooks` assembly, `IO.Ref` allocations,
reasoning start, gate/inbox resolution, `handles` dir, and `Env`/`Profile` construction into `LungSpec.RolesRead`. -/
structure BuildEnvWireHooks (m : Type → Type) (Ref : Type → Type)
    (Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type) where
  startReason     : String → String → m ReasonCfgT
  getEnv          : String → m (Option String)
  mkGateCfg       : Option MembersT → Option String → Option String → Bool → String → GateCfg
  hasMembers      : MembersT → Bool := fun _ => true
  mkRef           : ∀ {α : Type}, α → m (Ref α)
  getRandomBytes  : USizeT → m (ByteArray)
  natToUSize      : Nat → USizeT
  byteToNat       : ByteT → Nat
  byteArrayToList : ByteArray → List ByteT
  storePut        : Ref (Array String) → Option JournalT → String → Option System.FilePath → m Payload
  sandboxStore    : Sandbox → System.FilePath
  modifyGetRef    : ∀ {α β : Type}, Ref α → (α → β × α) → m β
  onlyIf          : Bool → m Unit → Unit → m Unit
  die             : Nat → m Unit
  memTransport    : MemTransport
  memPortsOf      : MemTransport → Option MemoryWiring.Wiring → String → Ref Nat → (String → m Payload) → (Entry → m Unit) → m Unit → Array Port
  journalAppend   : JournalT → Entry → m Unit
  discoverMcpPorts : List McpClient.McpServerConfig → m (Array Port)
  onMcpErr         : String → m (Array Port)
  recallPort      : Ref (Array String) → Port
  dbQueryPort     : Port
  hostGwPort      : Port
  reportPort      : Port
  finishPort      : Ref (Array Stored.Call) → Port
  schemaOf        : Port → LeanJson.Compat.Json
  parseData       : String → Option LeanJson.Value
  dirBackend      : System.FilePath → InboxBackend
  emptyStats      : StatsT
  initialMoney    : SpendCtxT
  routeModel      : RouteT → String
  routeCopilot    : RouteT → Option String
  mkEnv           :
    Ref (Array String) → Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
    Option Sandbox → m (List String) → LimitsT → String → String → String → Option String →
    String → Option JournalT → Option Nat → Ref Nat → Ref StatsT → Option InboxBackend →
    Ref (List String) → Option GateCfg → Ref (Option OutcomeT) → Option ReasonCfgT →
    Bool → Ref Outcome.Reminders → Ref Bool → Bool → Bool → Ref SpendCtxT → String → EnvOut
  mkProfile       : LimitsT → Nat → Nat → ToolName → ProfileOut

/-- Run `buildEnvFromHooksM` from a `BuildEnvWireHooks` bundle and per-call runtime inputs. -/
def buildEnvWithHooksM {m : Type → Type} [Monad m] {Ref : Type → Type}
    {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type}
    (h : BuildEnvWireHooks m Ref Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut)
    (lim : LimitsT) (route : RouteT) (base key : String)
    (setupPorts : Array Port) (setupSysText : String) (setupMembers : Option MembersT)
    (setupPump : m (List String)) (setupSandbox : Option Sandbox)
    (setupStop : Option (Ref (Option OutcomeT))) (setupReviewer : Bool)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → m (Option String))
    (mem : Option MemoryWiring.Wiring) (priorNotes : Nat) (sessionFlag chatFlag : Bool) :
    m (EnvOut × ProfileOut) := do
  let reasoning := some (← h.startReason jpath key)
  buildEnvFromHooksM
    { startReason := pure ()
      getWorkdir := h.getEnv "LUNG_WORKDIR"
      getGate := fun wd =>
        gateFromEnvM h.getEnv get (h.mkGateCfg setupMembers) wd setupMembers.isSome
      newStore := h.mkRef texts
      newCalls := h.mkRef #[]
      newPersisted := h.mkRef 0
      getEnv := h.getEnv
      randomBytes := fun n => do
        let bs ← h.getRandomBytes (h.natToUSize n)
        pure ((h.byteArrayToList bs).map h.byteToNat)
      mkCount := fun n => h.mkRef n
      storePut := fun storeR t =>
        h.storePut storeR (some jr) t (setupSandbox.map fun sb => h.sandboxStore sb / "handles")
      modifyPersisted := fun persistedR f => h.modifyGetRef persistedR f
      onlyIf := h.onlyIf
      die := h.die
      memPortsOf := fun runId count put hook =>
        h.memPortsOf h.memTransport mem runId count put (h.journalAppend jr) hook
      getDbQueryEnv := get "LUNG_DB_QUERY"
      getHostGwUrlEnv := get "LUNG_HOST_GW_URL"
      getHostGwTokenEnv := get "LUNG_HOST_GW_TOKEN"
      getMcpServersEnv := get "LUNG_MCP_SERVERS"
      discoverMcpPorts := h.discoverMcpPorts
      onMcpErr := h.onMcpErr
      recallPort := h.recallPort
      dbQueryPort := h.dbQueryPort
      hostGwPort := h.hostGwPort
      reportPort := h.reportPort
      finishPort := h.finishPort
      schemaOf := h.schemaOf
      parseData := h.parseData
      getInbox := inboxForM get (fun p => h.dirBackend p) jpath
      buildResult := fun storeR callsR persistedR gateCfg gateRounds inbox plan => do
        let stats ← h.mkRef h.emptyStats
        let seenR ← h.mkRef seen
        let stopR ← match setupStop with
          | some r => pure r
          | none => h.mkRef none
        let reminders ← h.mkRef initialReminders
        let reported ← h.mkRef false
        let money ← h.mkRef h.initialMoney
        let env := h.mkEnv storeR callsR plan.toolPorts plan.toolDecls setupSandbox setupPump
          lim (h.routeModel route) base key (h.routeCopilot route) setupSysText (some jr) crashN
          persistedR stats inbox seenR gateCfg stopR reasoning plan.outcomes reminders reported
          plan.session plan.replyEnds money intent
        pure (env, h.mkProfile lim plan.toolCount gateRounds plan.endSlot) }
    priorNotes crashN sessionFlag chatFlag setupReviewer setupMembers.isSome setupSandbox.isSome setupPorts mem

theorem buildEnvWithHooksM_no_mem_skips_memPorts {m : Type → Type} [Monad m] [LawfulMonad m] {Ref : Type → Type}
    {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type}
    (h1 h2 : BuildEnvWireHooks m Ref Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut)
    (hsr : h1.startReason = h2.startReason)
    (henv : h1.getEnv = h2.getEnv)
    (hgate : h1.mkGateCfg = h2.mkGateCfg)
    (hmref : @h1.mkRef = @h2.mkRef)
    (hmcpDisc : h1.discoverMcpPorts = h2.discoverMcpPorts)
    (hmcpErr : h1.onMcpErr = h2.onMcpErr)
    (hrec : h1.recallPort = h2.recallPort)
    (hdbp : h1.dbQueryPort = h2.dbQueryPort)
    (hgwp : h1.hostGwPort = h2.hostGwPort)
    (hrep : h1.reportPort = h2.reportPort)
    (hfin : h1.finishPort = h2.finishPort)
    (hsch : h1.schemaOf = h2.schemaOf)
    (hparse : h1.parseData = h2.parseData)
    (hdir : h1.dirBackend = h2.dirBackend)
    (hest : h1.emptyStats = h2.emptyStats)
    (hmoney : h1.initialMoney = h2.initialMoney)
    (hrm : h1.routeModel = h2.routeModel)
    (hrcp : h1.routeCopilot = h2.routeCopilot)
    (henvMk : h1.mkEnv = h2.mkEnv)
    (hprof : h1.mkProfile = h2.mkProfile)
    (lim : LimitsT) (route : RouteT) (base key : String)
    (setupPorts : Array Port) (setupSysText : String) (setupMembers : Option MembersT)
    (setupPump : m (List String)) (setupSandbox : Option Sandbox)
    (setupStop : Option (Ref (Option OutcomeT))) (setupReviewer : Bool)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → m (Option String))
    (priorNotes : Nat) (sessionFlag chatFlag : Bool) :
    buildEnvWithHooksM h1 lim route base key setupPorts setupSysText setupMembers setupPump setupSandbox
      setupStop setupReviewer texts jr jpath seen crashN intent get none priorNotes sessionFlag chatFlag =
    buildEnvWithHooksM h2 lim route base key setupPorts setupSysText setupMembers setupPump setupSandbox
      setupStop setupReviewer texts jr jpath seen crashN intent get none priorNotes sessionFlag chatFlag := by
  cases h1; cases h2
  simp only at hsr henv hgate hmref hmcpDisc hmcpErr hrec hdbp hgwp hrep hfin hsch hparse hdir hest hmoney hrm hrcp henvMk hprof
  subst hsr henv hgate hmref hmcpDisc hmcpErr hrec hdbp hgwp hrep hfin hsch hparse hdir hest hmoney hrm hrcp henvMk hprof
  simp only [buildEnvWithHooksM]
  congr 1

example :
    let h : BuildEnvWireHooks Id (fun α => α) String Unit Unit String Unit Unit Unit Unit Unit Unit Unit Unit Unit Nat Nat (BuildEnvPlan String) (Nat × ToolName) :=
      { startReason := fun _ _ => ()
        getEnv := fun _ => none
        mkGateCfg := fun _ _ _ _ _ => ()
        mkRef := fun a => a
        getRandomBytes := fun _ => ByteArray.empty
        natToUSize := fun n => n
        byteToNat := fun b => b
        byteArrayToList := fun _ => []
        storePut := fun _ _ _ _ => .ref 0 0
        sandboxStore := fun _ => System.FilePath.mk "/s"
        modifyGetRef := fun r f => (f r).1
        onlyIf := fun _ _ _ => ()
        die := fun _ => ()
        memTransport := ()
        memPortsOf := fun _ _ _ _ _ _ _ => #[]
        journalAppend := fun _ _ => ()
        discoverMcpPorts := fun _ => #[]
        onMcpErr := fun _ => #[]
        recallPort := fun _ => "recall"
        dbQueryPort := "db"
        hostGwPort := "gw"
        reportPort := "report"
        finishPort := fun _ => "finish"
        schemaOf := fun _ => LeanJson.Compat.Json.null
        parseData := fun _ => none
        dirBackend := fun _ => ()
        emptyStats := ()
        initialMoney := ()
        routeModel := fun r => r
        routeCopilot := fun _ => none
        mkEnv := fun _ _ toolPorts toolDecls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ outcomes _ _ session replyEnds _ _ =>
          { session, replyEnds, outcomes, base0 := #[], toolPorts, toolDecls, toolCount := 0, endSlot := 0 }
        mkProfile := fun _ n _ s => (n, s) }
    (buildEnvWithHooksM h () "m" "b" "k" #["py"] "sys" none [] (some ()) (some none) false #[] () "/j" [] none "" (fun _ => none) none 0 true false).2 = (3, 3) := by
  decide

/-! ## Wrapper & hook-bundle constructors (`metricsLine`, `printMetricsM`, `openQueueWithFencedH`, `mkSetupKitWireHooks`, `mkBuildEnvWireHooks`) -/

/-- Format the `[metrics]` stderr summary line from run counters and store size. -/
def metricsLine (calls prompt cached breaks drift storeSize : Nat) : String :=
  s!"[metrics] model calls {calls}, prompt tokens {prompt}, cached {cached} ({cachedPercent prompt cached}%), explicit cache breaks {breaks}, model drift {drift}, store {storeSize} records"

theorem metricsLine_zero :
    metricsLine 0 0 0 0 0 0 =
      "[metrics] model calls 0, prompt tokens 0, cached 0 (0%), explicit cache breaks 0, model drift 0, store 0 records" := by
  decide

theorem metricsLine_zero_prompt (calls cached breaks drift storeSize : Nat) :
    metricsLine calls 0 cached breaks drift storeSize =
      s!"[metrics] model calls {calls}, prompt tokens {0}, cached {cached} ({0}%), explicit cache breaks {breaks}, model drift {drift}, store {storeSize} records" := by
  unfold metricsLine
  rw [cachedPercent_zero_prompt]

example :
    metricsLine 4 200 50 1 0 7 =
      "[metrics] model calls 4, prompt tokens 200, cached 50 (25%), explicit cache breaks 1, model drift 0, store 7 records" := by
  decide

/-- Monadic orchestration of `Lung.Roles.printMetrics`: reads stats and store refs and emits `metricsLine`. -/
def printMetricsM {m : Type → Type} [Monad m] {Ref : Type → Type} {StatsT : Type}
    (eprintln : String → m Unit)
    (getRef : ∀ {α : Type}, Ref α → m α)
    (getStatsRef : StatsT → Nat)
    (getPrompt : StatsT → Nat)
    (getCached : StatsT → Nat)
    (getBreaks : StatsT → Nat)
    (getDrift : StatsT → Nat)
    (statsR : Ref StatsT) (storeR : Ref (Array String)) : m Unit := do
  let x ← getRef statsR
  let st ← getRef storeR
  eprintln (metricsLine (getStatsRef x) (getPrompt x) (getCached x) (getBreaks x) (getDrift x) st.size)

theorem printMetricsM_eq {StatsT : Type}
    (eprintln : String → Id Unit)
    (getCalls getPrompt getCached getBreaks getDrift : StatsT → Nat)
    (x : StatsT) (st : Array String) :
    printMetricsM (m := Id) (Ref := fun α => α) eprintln (fun a => a)
      getCalls getPrompt getCached getBreaks getDrift x st =
      eprintln (metricsLine (getCalls x) (getPrompt x) (getCached x) (getBreaks x) (getDrift x) st.size) := rfl

example :
    (StateT.run (printMetricsM (m := StateM String) (Ref := fun α => α)
      (fun s => set s) (fun a => pure a)
      (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2.1) (fun p => p.2.2.2.2)
      (1, 200, 50, 0, 0) #["a", "b"]) "").2 =
      "[metrics] model calls 1, prompt tokens 200, cached 50 (25%), explicit cache breaks 0, model drift 0, store 2 records" := rfl

/-- Monadic orchestration of `Lung.Roles.openQueue` over `Journal.open`-shaped callbacks with default flags. -/
def openQueueWithFencedH {m : Type → Type} [Monad m] {LogBackend Jr : Type}
    (createDirAll : System.FilePath → m Unit)
    (fileLogFenced : String → m LogBackend)
    (openJournal : LogBackend → Option String → Bool → Bool → Bool → Option String → m (Jr × Array Entry))
    (appendRecord : Jr → Entry → m Unit)
    (dir : System.FilePath) : m ((String → String → m Unit) × Array (String × String)) :=
  openQueueWithFencedM createDirAll fileLogFenced
    (fun log path => openJournal log path true false true none)
    appendRecord dir

theorem openQueueWithFencedH_eq {LogBackend Jr : Type}
    (createDirAll : System.FilePath → Id Unit)
    (fileLogFenced : String → Id LogBackend)
    (openJournal : LogBackend → Option String → Bool → Bool → Bool → Option String → Id (Jr × Array Entry))
    (appendRecord : Jr → Entry → Id Unit)
    (dir : System.FilePath) :
    (openQueueWithFencedH createDirAll fileLogFenced openJournal appendRecord dir).2 =
      queueRecords (openJournal (fileLogFenced (dir / "queue.journal").toString) (some (dir / "queue.journal").toString) true false true none).2 := rfl

example :
    (openQueueWithFencedH (m := Id) (fun _ => ()) (fun _ => ())
      (fun _ _ _ _ _ _ => ((), #[.header "h", .record "task" "t1"])) (fun _ _ => ())
      (System.FilePath.mk "/q")).2 = #[("task", "t1")] := by
  decide

/-- Assemble `SetupKitWireHooks` from raw I/O port callbacks, keeping `IO.currentDir.toString`,
`IO.userError` wrapping, `System.FilePath.mk` coercions, and `Setup.mk` defaults inside `LungSpec.RolesRead`. -/
def mkSetupKitWireHooks {m : Type → Type} [Monad m] {Ref : Type → Type}
    {Err Sandbox MembersT OutcomeT ToolPort SetupOut : Type}
    (getEnv : String → m (Option String))
    (currentDir : m System.FilePath)
    (throwErr : ∀ {α : Type}, Err → m α)
    (userErr : String → Err)
    (foundSkills : System.FilePath → Bool → m (Array Instructions.Skill))
    (agentsFiles : System.FilePath → m (Array System.FilePath))
    (newSandbox : PyStrike.Config m → m Sandbox)
    (mkRef : ∀ {α : Type}, α → m (Ref α))
    (orientation : Option String → Bool → Bool → Bool → m String)
    (pythonPort : Sandbox → Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → m (List String) →
      Option Sandbox → Bool → Option (Ref (Option OutcomeT)) → Bool → SetupOut) :
    SetupKitWireHooks m Ref Sandbox OutcomeT ToolPort SetupOut where
  getEnv := getEnv
  currentDir := do pure (← currentDir).toString
  throwErr := fun why => throwErr (userErr why)
  foundSkills := fun w ns => foundSkills (System.FilePath.mk w) ns
  agentsFiles := fun w => agentsFiles (System.FilePath.mk w)
  newSandbox := newSandbox
  mkRef := mkRef
  orientation := orientation
  pythonPort := pythonPort
  mkSetup := fun ports sysText sb stop reviewer =>
    mkSetup ports sysText none (pure []) (some sb) false (some stop) reviewer

theorem mkSetupKitWireHooks_refusal {Ref : Type → Type} {Sandbox MembersT OutcomeT ToolPort SetupOut : Type}
    (getEnv : String → Except String (Option String)) (currentDir : Except String System.FilePath)
    (foundSkills : System.FilePath → Bool → Except String (Array Instructions.Skill))
    (agentsFiles : System.FilePath → Except String (Array System.FilePath))
    (newSandbox : PyStrike.Config (Except String) → Except String Sandbox)
    (mkRef : ∀ {α : Type}, α → Except String (Ref α))
    (orientation : Option String → Bool → Bool → Bool → Except String String)
    (pythonPort : Sandbox → Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → Except String (List String) →
      Option Sandbox → Bool → Option (Ref (Option OutcomeT)) → Bool → SetupOut)
    (p : RoleSetup.Plan) (why : String) (href : p.refusal = some why)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitWithHooksM
      (mkSetupKitWireHooks getEnv currentDir (fun e => .error e) id foundSkills agentsFiles
        newSandbox mkRef orientation pythonPort mkSetup)
      (some p) pyMs noOrient noSkills reviewerFlag = .error why :=
  setupKitWithHooksM_refusal _ (fun _ => rfl) p why href pyMs noOrient noSkills reviewerFlag

theorem mkSetupKitWireHooks_no_solo {Ref : Type → Type} {Sandbox MembersT OutcomeT ToolPort SetupOut : Type}
    (getEnv : String → Except String (Option String)) (currentDir : Except String System.FilePath)
    (foundSkills : System.FilePath → Bool → Except String (Array Instructions.Skill))
    (agentsFiles : System.FilePath → Except String (Array System.FilePath))
    (newSandbox : PyStrike.Config (Except String) → Except String Sandbox)
    (mkRef : ∀ {α : Type}, α → Except String (Ref α))
    (orientation : Option String → Bool → Bool → Bool → Except String String)
    (pythonPort : Sandbox → Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → Except String (List String) →
      Option Sandbox → Bool → Option (Ref (Option OutcomeT)) → Bool → SetupOut)
    (p : RoleSetup.Plan) (href : p.refusal = none) (hsolo : p.solo = none)
    (pyMs : Nat) (noOrient noSkills reviewerFlag : Bool) :
    setupKitWithHooksM
      (mkSetupKitWireHooks getEnv currentDir (fun e => .error e) id foundSkills agentsFiles
        newSandbox mkRef orientation pythonPort mkSetup)
      (some p) pyMs noOrient noSkills reviewerFlag = .error "no role" :=
  setupKitWithHooksM_no_solo _ (fun _ => rfl) p href hsolo pyMs noOrient noSkills reviewerFlag

example :
    let h := mkSetupKitWireHooks (m := Except String) (Ref := fun α => α) (MembersT := Unit) (OutcomeT := Unit)
      (fun _ => .ok none) (.ok (System.FilePath.mk ".")) (fun e => .error e) id
      (fun _ _ => .ok #[]) (fun _ => .ok #[]) (fun _ => .ok ()) (fun a => .ok a)
      (fun _ _ _ _ => .ok "") (fun _ _ => ()) (fun _ _ _ _ _ _ _ _ => ())
    setupKitWithHooksM h (some { refusal := some "bad role" }) 1000 false false false = .error "bad role" := by
  decide

/-- Assemble `BuildEnvWireHooks` from raw I/O port callbacks, keeping the 29-field record construction
and `sandboxCfg.store` projection inside `LungSpec.RolesRead`. -/
def mkBuildEnvWireHooks {m : Type → Type} [Monad m] {Ref : Type → Type}
    {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type}
    (startReason     : String → String → m ReasonCfgT)
    (getEnv          : String → m (Option String))
    (mkGateCfg       : Option MembersT → Option String → Option String → Bool → String → GateCfg)
    (mkRef           : ∀ {α : Type}, α → m (Ref α))
    (getRandomBytes  : USizeT → m ByteArray)
    (natToUSize      : Nat → USizeT)
    (byteToNat       : ByteT → Nat)
    (byteArrayToList : ByteArray → List ByteT)
    (storePut        : Ref (Array String) → Option JournalT → String → Option System.FilePath → m Payload)
    (sandboxCfg      : Sandbox → PyStrike.Config m)
    (modifyGetRef    : ∀ {α β : Type}, Ref α → (α → β × α) → m β)
    (onlyIf          : Bool → m Unit → Unit → m Unit)
    (die             : Nat → m Unit)
    (memTransport    : MemTransport)
    (memPortsOf      : MemTransport → Option MemoryWiring.Wiring → String → Ref Nat → (String → m Payload) → (Entry → m Unit) → m Unit → Array Port)
    (journalAppend   : JournalT → Entry → m Unit)
    (recallPort      : Ref (Array String) → Port)
    (dbQueryPort     : Port)
    (hostGwPort      : Port)
    (reportPort      : Port)
    (finishPort      : Ref (Array Stored.Call) → Port)
    (schemaOf        : Port → LeanJson.Compat.Json)
    (parseData       : String → Option LeanJson.Value)
    (dirBackend      : System.FilePath → InboxBackend)
    (emptyStats      : StatsT)
    (initialMoney    : SpendCtxT)
    (routeModel      : RouteT → String)
    (routeCopilot    : RouteT → Option String)
    (mkEnv           :
      Ref (Array String) → Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
      Option Sandbox → m (List String) → LimitsT → String → String → String → Option String →
      String → Option JournalT → Option Nat → Ref Nat → Ref StatsT → Option InboxBackend →
      Ref (List String) → Option GateCfg → Ref (Option OutcomeT) → Option ReasonCfgT →
      Bool → Ref Outcome.Reminders → Ref Bool → Bool → Bool → Ref SpendCtxT → String → EnvOut)
    (mkProfile       : LimitsT → Nat → Nat → ToolName → ProfileOut) :
    BuildEnvWireHooks m Ref Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut where
  startReason := startReason
  getEnv := getEnv
  mkGateCfg := mkGateCfg
  mkRef := mkRef
  getRandomBytes := getRandomBytes
  natToUSize := natToUSize
  byteToNat := byteToNat
  byteArrayToList := byteArrayToList
  storePut := storePut
  sandboxStore := fun sb => (sandboxCfg sb).store
  modifyGetRef := modifyGetRef
  onlyIf := onlyIf
  die := die
  memTransport := memTransport
  memPortsOf := memPortsOf
  journalAppend := journalAppend
  discoverMcpPorts := fun _ => pure (f := m) #[]
  onMcpErr := fun _ => pure (f := m) #[]
  recallPort := recallPort
  dbQueryPort := dbQueryPort
  hostGwPort := hostGwPort
  reportPort := reportPort
  finishPort := finishPort
  schemaOf := schemaOf
  parseData := parseData
  dirBackend := dirBackend
  emptyStats := emptyStats
  initialMoney := initialMoney
  routeModel := routeModel
  routeCopilot := routeCopilot
  mkEnv := mkEnv
  mkProfile := mkProfile

theorem mkBuildEnvWireHooks_no_mem_skips_memPorts {m : Type → Type} [Monad m] [LawfulMonad m] {Ref : Type → Type}
    {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type}
    (startReason : String → String → m ReasonCfgT)
    (getEnv : String → m (Option String))
    (mkGateCfg : Option MembersT → Option String → Option String → Bool → String → GateCfg)
    (mkRef : ∀ {α : Type}, α → m (Ref α))
    (getRandomBytes1 getRandomBytes2 : USizeT → m ByteArray)
    (natToUSize : Nat → USizeT) (byteToNat : ByteT → Nat) (byteArrayToList : ByteArray → List ByteT)
    (storePut : Ref (Array String) → Option JournalT → String → Option System.FilePath → m Payload)
    (sandboxCfg : Sandbox → PyStrike.Config m)
    (modifyGetRef : ∀ {α β : Type}, Ref α → (α → β × α) → m β)
    (onlyIf : Bool → m Unit → Unit → m Unit) (die : Nat → m Unit)
    (memTransport : MemTransport)
    (memPortsOf1 memPortsOf2 : MemTransport → Option MemoryWiring.Wiring → String → Ref Nat → (String → m Payload) → (Entry → m Unit) → m Unit → Array Port)
    (journalAppend : JournalT → Entry → m Unit)
    (recallPort : Ref (Array String) → Port) (dbQueryPort hostGwPort reportPort : Port) (finishPort : Ref (Array Stored.Call) → Port)
    (schemaOf : Port → LeanJson.Compat.Json) (parseData : String → Option LeanJson.Value)
    (dirBackend : System.FilePath → InboxBackend)
    (emptyStats : StatsT) (initialMoney : SpendCtxT)
    (routeModel : RouteT → String) (routeCopilot : RouteT → Option String)
    (mkEnv :
      Ref (Array String) → Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
      Option Sandbox → m (List String) → LimitsT → String → String → String → Option String →
      String → Option JournalT → Option Nat → Ref Nat → Ref StatsT → Option InboxBackend →
      Ref (List String) → Option GateCfg → Ref (Option OutcomeT) → Option ReasonCfgT →
      Bool → Ref Outcome.Reminders → Ref Bool → Bool → Bool → Ref SpendCtxT → String → EnvOut)
    (mkProfile : LimitsT → Nat → Nat → ToolName → ProfileOut)
    (lim : LimitsT) (route : RouteT) (base key : String)
    (setupPorts : Array Port) (setupSysText : String) (setupMembers : Option MembersT)
    (setupPump : m (List String)) (setupSandbox : Option Sandbox)
    (setupStop : Option (Ref (Option OutcomeT))) (setupReviewer : Bool)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → m (Option String))
    (priorNotes : Nat) (sessionFlag chatFlag : Bool) :
    buildEnvWithHooksM
      (mkBuildEnvWireHooks startReason getEnv mkGateCfg mkRef getRandomBytes1 natToUSize byteToNat byteArrayToList
        storePut sandboxCfg modifyGetRef onlyIf die memTransport memPortsOf1 journalAppend
        recallPort dbQueryPort hostGwPort reportPort finishPort schemaOf parseData dirBackend
        emptyStats initialMoney routeModel routeCopilot mkEnv mkProfile)
      lim route base key setupPorts setupSysText setupMembers setupPump setupSandbox
      setupStop setupReviewer texts jr jpath seen crashN intent get none priorNotes sessionFlag chatFlag =
    buildEnvWithHooksM
      (mkBuildEnvWireHooks startReason getEnv mkGateCfg mkRef getRandomBytes2 natToUSize byteToNat byteArrayToList
        storePut sandboxCfg modifyGetRef onlyIf die memTransport memPortsOf2 journalAppend
        recallPort dbQueryPort hostGwPort reportPort finishPort schemaOf parseData dirBackend
        emptyStats initialMoney routeModel routeCopilot mkEnv mkProfile)
      lim route base key setupPorts setupSysText setupMembers setupPump setupSandbox
      setupStop setupReviewer texts jr jpath seen crashN intent get none priorNotes sessionFlag chatFlag :=
  buildEnvWithHooksM_no_mem_skips_memPorts _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    lim route base key setupPorts setupSysText setupMembers setupPump setupSandbox
    setupStop setupReviewer texts jr jpath seen crashN intent get priorNotes sessionFlag chatFlag

example :
    let h := mkBuildEnvWireHooks (m := Id) (Ref := fun α => α) (Sandbox := Unit) (MembersT := Unit) (OutcomeT := Unit)
      (fun _ _ => ()) (fun _ => none) (fun _ _ _ _ _ => ()) (fun a => a)
      (fun _ => ByteArray.empty) (fun n => n) (fun b => b) (fun _ => [])
      (fun _ _ _ _ => .ref 0 0) (fun _ => (pyConfigToStrike (pyConfigOf { work := "/w", state := "/s", readOnlyPaths := [], protect := [], workReadOnly := false, pathExtra := "", network := false, workNamed := none } #[] #[] 0 none)))
      (fun r f => (f r).1) (fun _ _ _ => ()) (fun _ => ())
      () (fun _ _ _ _ _ _ _ => #[]) (fun _ _ => ())
      (fun _ => "recall") "db" "gw" "report" (fun _ => "finish")
      (fun _ => LeanJson.Compat.Json.null) (fun _ => none) (fun _ => ())
      () () (fun r => r) (fun _ => none)
      (fun _ _ toolPorts toolDecls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ outcomes _ _ session replyEnds _ _ =>
        ({ session, replyEnds, outcomes, base0 := #[], toolPorts, toolDecls, toolCount := 0, endSlot := 0 } : BuildEnvPlan String))
      (fun _ n _ s => (n, s))
    (buildEnvWithHooksM h () "m" "b" "k" #["py"] "sys" none [] (some ()) (some none) false #[] () "/j" [] none "" (fun _ => none) none 0 true false).2 = (3, 3) := by
  decide

/-! ## `IO` hook-bundle constructors & wrappers (`ioNatEnv`, `ioSetupKitHooks`, `ioSetupKit`, `ioSetupFor`, `ioGateFromEnv`, `ioInboxFor`, `ioPrintMetrics`, `ioBuildEnvHooks`, `ioBuildEnv`) -/

/-- `IO` wrapper for `natEnvM`, reading `IO.getEnv`. -/
def ioNatEnv (k : String) (d : Nat) : IO Nat :=
  natEnvM (fun x => (IO.getEnv x : IO (Option String))) k d

theorem ioNatEnv_eq (k : String) (d : Nat) :
    ioNatEnv k d = natEnvM (fun x => (IO.getEnv x : IO (Option String))) k d := rfl

/-- Assemble `SetupKitWireHooks IO IO.Ref` from the domain callbacks, keeping `IO.getEnv`,
`IO.currentDir`, `@throw`, `IO.userError`, and `IO.mkRef` inside `LungSpec.RolesRead`. -/
def ioSetupKitHooks {Sandbox MembersT OutcomeT ToolPort SetupOut : Type}
    (foundSkills : System.FilePath → Bool → IO (Array Instructions.Skill))
    (agentsFiles : System.FilePath → IO (Array System.FilePath))
    (newSandbox : PyStrike.Config IO → IO Sandbox)
    (orientation : Option String → Bool → Bool → Bool → IO String)
    (pythonPort : Sandbox → IO.Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → IO (List String) →
      Option Sandbox → Bool → Option (IO.Ref (Option OutcomeT)) → Bool → SetupOut) :
    SetupKitWireHooks IO IO.Ref Sandbox OutcomeT ToolPort SetupOut :=
  mkSetupKitWireHooks
    (fun k => (IO.getEnv k : IO (Option String)))
    IO.currentDir
    (@throw IO.Error IO _)
    IO.userError
    foundSkills
    agentsFiles
    newSandbox
    (fun a => IO.mkRef a)
    orientation
    pythonPort
    mkSetup

theorem ioSetupKitHooks_fields {Sandbox MembersT OutcomeT ToolPort SetupOut : Type}
    (foundSkills : System.FilePath → Bool → IO (Array Instructions.Skill))
    (agentsFiles : System.FilePath → IO (Array System.FilePath))
    (newSandbox : PyStrike.Config IO → IO Sandbox)
    (orientation : Option String → Bool → Bool → Bool → IO String)
    (pythonPort : Sandbox → IO.Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → IO (List String) →
      Option Sandbox → Bool → Option (IO.Ref (Option OutcomeT)) → Bool → SetupOut) :
    let h := ioSetupKitHooks foundSkills agentsFiles newSandbox orientation pythonPort mkSetup
    h.newSandbox = newSandbox ∧ h.orientation = orientation ∧ h.pythonPort = pythonPort :=
  ⟨rfl, rfl, rfl⟩

/-- `IO` wrapper for `setupKitWithHooksM` over `SetupKitWireHooks`. -/
def ioSetupKit {Sandbox OutcomeT ToolPort SetupOut : Type}
    (h : SetupKitWireHooks IO IO.Ref Sandbox OutcomeT ToolPort SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : IO SetupOut :=
  setupKitWithHooksM h planOpt pyMs noOrient noSkills reviewerFlag pythonEnabled replyEnds

theorem ioSetupKit_eq {Sandbox OutcomeT ToolPort SetupOut : Type}
    (h : SetupKitWireHooks IO IO.Ref Sandbox OutcomeT ToolPort SetupOut)
    (planOpt : Option RoleSetup.Plan) (pyMs : Nat)
    (noOrient noSkills reviewerFlag : Bool) :
    ioSetupKit h planOpt pyMs noOrient noSkills reviewerFlag =
      setupKitWithHooksM h planOpt pyMs noOrient noSkills reviewerFlag := rfl

/-- `IO` wrapper for `setupForM`, reading `LUNG_INSTRUCTIONS` with `IO.FS.readFile`. -/
def ioSetupFor {SetupOut : Type}
    (mkKit : IO SetupOut)
    (getSysText : SetupOut → String)
    (setSysText : SetupOut → String → SetupOut)
    (getInstructionsVar : IO (Option String)) : IO SetupOut :=
  setupForM mkKit getSysText setSysText getInstructionsVar (fun p => IO.FS.readFile p)

theorem ioSetupFor_eq {SetupOut : Type}
    (mkKit : IO SetupOut)
    (getSysText : SetupOut → String)
    (setSysText : SetupOut → String → SetupOut)
    (getInstructionsVar : IO (Option String)) :
    ioSetupFor mkKit getSysText setSysText getInstructionsVar =
      setupForM mkKit getSysText setSysText getInstructionsVar (fun p => IO.FS.readFile p) := rfl

/-- `IO` wrapper for `gateFromEnvM`, reading `IO.getEnv`. -/
def ioGateFromEnv {CfgOut : Type}
    (mkCfg : Option String → Option String → Bool → String → CfgOut)
    (work : String) (hasMembers : Bool) (get : String → IO (Option String)) :
    IO (Option CfgOut × Nat) :=
  gateFromEnvM (fun k => (IO.getEnv k : IO (Option String))) get mkCfg work hasMembers

theorem ioGateFromEnv_eq {CfgOut : Type}
    (mkCfg : Option String → Option String → Bool → String → CfgOut)
    (work : String) (hasMembers : Bool) (get : String → IO (Option String)) :
    ioGateFromEnv mkCfg work hasMembers get =
      gateFromEnvM (fun k => (IO.getEnv k : IO (Option String))) get mkCfg work hasMembers := rfl

/-- `IO` wrapper for `inboxForM`. -/
def ioInboxFor {Backend : Type}
    (dirBackend : System.FilePath → Backend)
    (jpath : String) (get : String → IO (Option String)) : IO (Option Backend) :=
  inboxForM get (fun p => dirBackend p) jpath

theorem ioInboxFor_eq {Backend : Type}
    (dirBackend : System.FilePath → Backend)
    (jpath : String) (get : String → IO (Option String)) :
    ioInboxFor dirBackend jpath get =
      inboxForM get (fun p => dirBackend p) jpath := rfl

/-- `IO` wrapper for `printMetricsM`, using `IO.eprintln` and `ST.Ref.get`. -/
def ioPrintMetrics {StatsT : Type}
    (getCalls getPrompt getCached getBreaks getDrift : StatsT → Nat)
    (statsR : IO.Ref StatsT) (storeR : IO.Ref (Array String)) : IO Unit :=
  printMetricsM (fun s => IO.eprintln s) ST.Ref.get
    getCalls getPrompt getCached getBreaks getDrift statsR storeR

theorem ioPrintMetrics_eq {StatsT : Type}
    (getCalls getPrompt getCached getBreaks getDrift : StatsT → Nat)
    (statsR : IO.Ref StatsT) (storeR : IO.Ref (Array String)) :
    ioPrintMetrics getCalls getPrompt getCached getBreaks getDrift statsR storeR =
      printMetricsM (fun s => IO.eprintln s) ST.Ref.get
        getCalls getPrompt getCached getBreaks getDrift statsR storeR := rfl

/-- Assemble `BuildEnvWireHooks IO IO.Ref` from the domain callbacks, keeping `IO.getEnv`,
`IO.mkRef`, `IO.getRandomBytes`, `USize.ofNat`, `UInt8.toNat`, `ByteArray.toList`, and `ST.Ref.modifyGet`
inside `LungSpec.RolesRead`. -/
def ioBuildEnvHooks {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport EnvOut ProfileOut : Type}
    (startReason     : String → String → IO ReasonCfgT)
    (mkGateCfg       : Option MembersT → Option String → Option String → Bool → String → GateCfg)
    (storePut        : IO.Ref (Array String) → Option JournalT → String → Option System.FilePath → IO Payload)
    (sandboxCfg      : Sandbox → PyStrike.Config IO)
    (onlyIf          : Bool → IO Unit → Unit → IO Unit)
    (die             : Nat → IO Unit)
    (memTransport    : MemTransport)
    (memPortsOf      : MemTransport → Option MemoryWiring.Wiring → String → IO.Ref Nat → (String → IO Payload) → (Entry → IO Unit) → IO Unit → Array Port)
    (journalAppend   : JournalT → Entry → IO Unit)
    (recallPort      : IO.Ref (Array String) → Port)
    (dbQueryPort     : Port)
    (hostGwPort      : Port)
    (reportPort      : Port)
    (finishPort      : IO.Ref (Array Stored.Call) → Port)
    (schemaOf        : Port → LeanJson.Compat.Json)
    (parseData       : String → Option LeanJson.Value)
    (dirBackend      : System.FilePath → InboxBackend)
    (emptyStats      : StatsT)
    (initialMoney    : SpendCtxT)
    (routeModel      : RouteT → String)
    (routeCopilot    : RouteT → Option String)
    (mkEnv           :
      IO.Ref (Array String) → IO.Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
      Option Sandbox → IO (List String) → LimitsT → String → String → String → Option String →
      String → Option JournalT → Option Nat → IO.Ref Nat → IO.Ref StatsT → Option InboxBackend →
      IO.Ref (List String) → Option GateCfg → IO.Ref (Option OutcomeT) → Option ReasonCfgT →
      Bool → IO.Ref Outcome.Reminders → IO.Ref Bool → Bool → Bool → IO.Ref SpendCtxT → String → EnvOut)
    (mkProfile       : LimitsT → Nat → Nat → ToolName → ProfileOut) :
    BuildEnvWireHooks IO IO.Ref Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport UInt8 USize EnvOut ProfileOut :=
  mkBuildEnvWireHooks
    startReason
    (fun k => (IO.getEnv k : IO (Option String)))
    mkGateCfg
    (fun a => IO.mkRef a)
    IO.getRandomBytes
    USize.ofNat
    UInt8.toNat
    ByteArray.toList
    storePut
    sandboxCfg
    ST.Ref.modifyGet
    onlyIf
    die
    memTransport
    memPortsOf
    journalAppend
    recallPort
    dbQueryPort
    hostGwPort
    reportPort
    finishPort
    schemaOf
    parseData
    dirBackend
    emptyStats
    initialMoney
    routeModel
    routeCopilot
    mkEnv
    mkProfile

theorem ioBuildEnvHooks_fields {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport EnvOut ProfileOut : Type}
    (startReason : String → String → IO ReasonCfgT)
    (mkGateCfg : Option MembersT → Option String → Option String → Bool → String → GateCfg)
    (storePut : IO.Ref (Array String) → Option JournalT → String → Option System.FilePath → IO Payload)
    (sandboxCfg : Sandbox → PyStrike.Config IO)
    (onlyIf : Bool → IO Unit → Unit → IO Unit) (die : Nat → IO Unit)
    (memTransport : MemTransport)
    (memPortsOf : MemTransport → Option MemoryWiring.Wiring → String → IO.Ref Nat → (String → IO Payload) → (Entry → IO Unit) → IO Unit → Array Port)
    (journalAppend : JournalT → Entry → IO Unit)
    (recallPort : IO.Ref (Array String) → Port) (dbQueryPort hostGwPort reportPort : Port)
    (finishPort : IO.Ref (Array Stored.Call) → Port)
    (schemaOf : Port → LeanJson.Compat.Json) (parseData : String → Option LeanJson.Value)
    (dirBackend : System.FilePath → InboxBackend)
    (emptyStats : StatsT) (initialMoney : SpendCtxT)
    (routeModel : RouteT → String) (routeCopilot : RouteT → Option String)
    (mkEnv :
      IO.Ref (Array String) → IO.Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
      Option Sandbox → IO (List String) → LimitsT → String → String → String → Option String →
      String → Option JournalT → Option Nat → IO.Ref Nat → IO.Ref StatsT → Option InboxBackend →
      IO.Ref (List String) → Option GateCfg → IO.Ref (Option OutcomeT) → Option ReasonCfgT →
      Bool → IO.Ref Outcome.Reminders → IO.Ref Bool → Bool → Bool → IO.Ref SpendCtxT → String → EnvOut)
    (mkProfile : LimitsT → Nat → Nat → ToolName → ProfileOut) :
    let h := ioBuildEnvHooks startReason mkGateCfg storePut sandboxCfg onlyIf die memTransport memPortsOf
      journalAppend recallPort dbQueryPort hostGwPort reportPort finishPort schemaOf parseData dirBackend
      emptyStats initialMoney routeModel routeCopilot mkEnv mkProfile
    h.startReason = startReason ∧ h.mkGateCfg = mkGateCfg ∧ h.recallPort = recallPort ∧
      h.dbQueryPort = dbQueryPort ∧ h.reportPort = reportPort :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `IO` wrapper for `buildEnvWithHooksM` over `BuildEnvWireHooks`. -/
def ioBuildEnv {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type}
    (h : BuildEnvWireHooks IO IO.Ref Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut)
    (lim : LimitsT) (route : RouteT) (base key : String)
    (setupPorts : Array Port) (setupSysText : String) (setupMembers : Option MembersT)
    (setupPump : IO (List String)) (setupSandbox : Option Sandbox)
    (setupStop : Option (IO.Ref (Option OutcomeT))) (setupReviewer : Bool)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → IO (Option String))
    (mem : Option MemoryWiring.Wiring) (priorNotes : Nat) (sessionFlag chatFlag : Bool) :
    IO (EnvOut × ProfileOut) :=
  buildEnvWithHooksM h lim route base key
    setupPorts setupSysText setupMembers setupPump setupSandbox setupStop setupReviewer
    texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag

theorem ioBuildEnv_eq {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut : Type}
    (h : BuildEnvWireHooks IO IO.Ref Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport ByteT USizeT EnvOut ProfileOut)
    (lim : LimitsT) (route : RouteT) (base key : String)
    (setupPorts : Array Port) (setupSysText : String) (setupMembers : Option MembersT)
    (setupPump : IO (List String)) (setupSandbox : Option Sandbox)
    (setupStop : Option (IO.Ref (Option OutcomeT))) (setupReviewer : Bool)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → IO (Option String))
    (mem : Option MemoryWiring.Wiring) (priorNotes : Nat) (sessionFlag chatFlag : Bool) :
    ioBuildEnv h lim route base key
      setupPorts setupSysText setupMembers setupPump setupSandbox setupStop setupReviewer
      texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag =
      buildEnvWithHooksM h lim route base key
        setupPorts setupSysText setupMembers setupPump setupSandbox setupStop setupReviewer
        texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag := rfl

/-- Assemble `ioSetupKitHooks` and run `ioSetupKit` in one spec call, extracting `plan` and `pyMs`
via `planOf` / `pyMsOf` so `impl/Lung/Roles.lean` holds no `setupKitHooks` or `setupKit` body. -/
def ioSetupKitRun {Sandbox MembersT OutcomeT ToolPort LimitsT VarsT SetupOut : Type}
    (foundSkills : System.FilePath → Bool → IO (Array Instructions.Skill))
    (agentsFiles : System.FilePath → IO (Array System.FilePath))
    (newSandbox : PyStrike.Config IO → IO Sandbox)
    (orientation : Option String → Bool → Bool → Bool → IO String)
    (pythonPort : Sandbox → IO.Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → IO (List String) →
      Option Sandbox → Bool → Option (IO.Ref (Option OutcomeT)) → Bool → SetupOut)
    (planOf : VarsT → Option RoleSetup.Plan)
    (pyMsOf : LimitsT → Nat)
    (lim : LimitsT) (vars : VarsT)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : IO SetupOut :=
  ioSetupKit
    (ioSetupKitHooks foundSkills agentsFiles newSandbox orientation pythonPort mkSetup)
    (planOf vars) (pyMsOf lim) noOrient noSkills reviewerFlag pythonEnabled replyEnds

theorem ioSetupKitRun_eq {Sandbox MembersT OutcomeT ToolPort LimitsT VarsT SetupOut : Type}
    (foundSkills : System.FilePath → Bool → IO (Array Instructions.Skill))
    (agentsFiles : System.FilePath → IO (Array System.FilePath))
    (newSandbox : PyStrike.Config IO → IO Sandbox)
    (orientation : Option String → Bool → Bool → Bool → IO String)
    (pythonPort : Sandbox → IO.Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → IO (List String) →
      Option Sandbox → Bool → Option (IO.Ref (Option OutcomeT)) → Bool → SetupOut)
    (planOf : VarsT → Option RoleSetup.Plan)
    (pyMsOf : LimitsT → Nat)
    (lim : LimitsT) (vars : VarsT)
    (noOrient noSkills reviewerFlag : Bool) :
    ioSetupKitRun foundSkills agentsFiles newSandbox orientation pythonPort mkSetup
      planOf pyMsOf lim vars noOrient noSkills reviewerFlag =
      setupKitWithHooksM
        (ioSetupKitHooks foundSkills agentsFiles newSandbox orientation pythonPort mkSetup)
        (planOf vars) (pyMsOf lim) noOrient noSkills reviewerFlag := rfl

/-- Run `ioSetupKitRun` and `ioSetupFor` in one spec call, reading `LUNG_INSTRUCTIONS` via `getVar`
so `impl/Lung/Roles.lean` holds no `setupFor` wrapper body. -/
def ioSetupForKit {Sandbox MembersT OutcomeT ToolPort LimitsT VarsT SetupOut : Type}
    (foundSkills : System.FilePath → Bool → IO (Array Instructions.Skill))
    (agentsFiles : System.FilePath → IO (Array System.FilePath))
    (newSandbox : PyStrike.Config IO → IO Sandbox)
    (orientation : Option String → Bool → Bool → Bool → IO String)
    (pythonPort : Sandbox → IO.Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → IO (List String) →
      Option Sandbox → Bool → Option (IO.Ref (Option OutcomeT)) → Bool → SetupOut)
    (planOf : VarsT → Option RoleSetup.Plan)
    (pyMsOf : LimitsT → Nat)
    (getSysText : SetupOut → String)
    (setSysText : SetupOut → String → SetupOut)
    (getVar : VarsT → String → IO (Option String))
    (lim : LimitsT) (vars : VarsT)
    (noOrient noSkills reviewerFlag : Bool) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : IO SetupOut :=
  ioSetupFor
    (ioSetupKitRun foundSkills agentsFiles newSandbox orientation pythonPort mkSetup
      planOf pyMsOf lim vars noOrient noSkills reviewerFlag pythonEnabled replyEnds)
    getSysText
    setSysText
    (getVar vars "LUNG_INSTRUCTIONS")

theorem ioSetupForKit_eq {Sandbox MembersT OutcomeT ToolPort LimitsT VarsT SetupOut : Type}
    (foundSkills : System.FilePath → Bool → IO (Array Instructions.Skill))
    (agentsFiles : System.FilePath → IO (Array System.FilePath))
    (newSandbox : PyStrike.Config IO → IO Sandbox)
    (orientation : Option String → Bool → Bool → Bool → IO String)
    (pythonPort : Sandbox → IO.Ref (Option OutcomeT) → ToolPort)
    (mkSetup : Array ToolPort → String → Option MembersT → IO (List String) →
      Option Sandbox → Bool → Option (IO.Ref (Option OutcomeT)) → Bool → SetupOut)
    (planOf : VarsT → Option RoleSetup.Plan)
    (pyMsOf : LimitsT → Nat)
    (getSysText : SetupOut → String)
    (setSysText : SetupOut → String → SetupOut)
    (getVar : VarsT → String → IO (Option String))
    (lim : LimitsT) (vars : VarsT)
    (noOrient noSkills reviewerFlag : Bool) :
    ioSetupForKit foundSkills agentsFiles newSandbox orientation pythonPort mkSetup
      planOf pyMsOf getSysText setSysText getVar lim vars noOrient noSkills reviewerFlag =
      setupForM
        (ioSetupKitRun foundSkills agentsFiles newSandbox orientation pythonPort mkSetup
          planOf pyMsOf lim vars noOrient noSkills reviewerFlag)
        getSysText setSysText (getVar vars "LUNG_INSTRUCTIONS") (fun p => IO.FS.readFile p) := rfl

/-- Assemble `ioBuildEnvHooks` and run `ioBuildEnv` in one spec call, projecting `SetupOut` fields
inside `LungSpec.RolesRead` so `impl/Lung/Roles.lean` holds no `buildEnvHooks` or `buildEnv` body. -/
def ioBuildEnvRun {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport SetupOut EnvOut ProfileOut : Type}
    (startReason     : String → String → IO ReasonCfgT)
    (mkGateCfg       : Option MembersT → Option String → Option String → Bool → String → GateCfg)
    (storePut        : IO.Ref (Array String) → Option JournalT → String → Option System.FilePath → IO Payload)
    (sandboxCfg      : Sandbox → PyStrike.Config IO)
    (onlyIf          : Bool → IO Unit → Unit → IO Unit)
    (die             : Nat → IO Unit)
    (memTransport    : MemTransport)
    (memPortsOf      : MemTransport → Option MemoryWiring.Wiring → String → IO.Ref Nat → (String → IO Payload) → (Entry → IO Unit) → IO Unit → Array Port)
    (journalAppend   : JournalT → Entry → IO Unit)
    (recallPort      : IO.Ref (Array String) → Port)
    (dbQueryPort     : Port)
    (hostGwPort      : Port)
    (reportPort      : Port)
    (finishPort      : IO.Ref (Array Stored.Call) → Port)
    (schemaOf        : Port → LeanJson.Compat.Json)
    (parseData       : String → Option LeanJson.Value)
    (dirBackend      : System.FilePath → InboxBackend)
    (emptyStats      : StatsT)
    (initialMoney    : SpendCtxT)
    (routeModel      : RouteT → String)
    (routeCopilot    : RouteT → Option String)
    (mkEnv           :
      IO.Ref (Array String) → IO.Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
      Option Sandbox → IO (List String) → LimitsT → String → String → String → Option String →
      String → Option JournalT → Option Nat → IO.Ref Nat → IO.Ref StatsT → Option InboxBackend →
      IO.Ref (List String) → Option GateCfg → IO.Ref (Option OutcomeT) → Option ReasonCfgT →
      Bool → IO.Ref Outcome.Reminders → IO.Ref Bool → Bool → Bool → IO.Ref SpendCtxT → String → EnvOut)
    (mkProfile       : LimitsT → Nat → Nat → ToolName → ProfileOut)
    (setupPorts      : SetupOut → Array Port)
    (setupSysText    : SetupOut → String)
    (setupMembers    : SetupOut → Option MembersT)
    (setupPump       : SetupOut → IO (List String))
    (setupSandbox    : SetupOut → Option Sandbox)
    (setupStop       : SetupOut → Option (IO.Ref (Option OutcomeT)))
    (setupReviewer   : SetupOut → Bool)
    (lim : LimitsT) (route : RouteT) (base key : String) (setup : SetupOut)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → IO (Option String))
    (mem : Option MemoryWiring.Wiring) (priorNotes : Nat) (sessionFlag chatFlag : Bool)
    (discoverMcpPorts : List McpClient.McpServerConfig → IO (Array Port) := fun _ => pure #[])
    (onMcpErr         : String → IO (Array Port) := fun msg => throw (IO.userError msg)) :
    IO (EnvOut × ProfileOut) :=
  ioBuildEnv
    { ioBuildEnvHooks startReason mkGateCfg storePut sandboxCfg onlyIf die memTransport memPortsOf
        journalAppend recallPort dbQueryPort hostGwPort reportPort finishPort schemaOf parseData dirBackend
        emptyStats initialMoney routeModel routeCopilot mkEnv mkProfile with
      discoverMcpPorts := discoverMcpPorts
      onMcpErr := onMcpErr }
    lim route base key
    (setupPorts setup) (setupSysText setup) (setupMembers setup) (setupPump setup)
    (setupSandbox setup) (setupStop setup) (setupReviewer setup)
    texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag

theorem ioBuildEnvRun_eq {Port Sandbox LimitsT RouteT JournalT ReasonCfgT StatsT SpendCtxT OutcomeT MembersT GateCfg InboxBackend MemTransport SetupOut EnvOut ProfileOut : Type}
    (startReason     : String → String → IO ReasonCfgT)
    (mkGateCfg       : Option MembersT → Option String → Option String → Bool → String → GateCfg)
    (storePut        : IO.Ref (Array String) → Option JournalT → String → Option System.FilePath → IO Payload)
    (sandboxCfg      : Sandbox → PyStrike.Config IO)
    (onlyIf          : Bool → IO Unit → Unit → IO Unit)
    (die             : Nat → IO Unit)
    (memTransport    : MemTransport)
    (memPortsOf      : MemTransport → Option MemoryWiring.Wiring → String → IO.Ref Nat → (String → IO Payload) → (Entry → IO Unit) → IO Unit → Array Port)
    (journalAppend   : JournalT → Entry → IO Unit)
    (recallPort      : IO.Ref (Array String) → Port)
    (dbQueryPort     : Port)
    (hostGwPort      : Port)
    (reportPort      : Port)
    (finishPort      : IO.Ref (Array Stored.Call) → Port)
    (schemaOf        : Port → LeanJson.Compat.Json)
    (parseData       : String → Option LeanJson.Value)
    (dirBackend      : System.FilePath → InboxBackend)
    (emptyStats      : StatsT)
    (initialMoney    : SpendCtxT)
    (routeModel      : RouteT → String)
    (routeCopilot    : RouteT → Option String)
    (mkEnv           :
      IO.Ref (Array String) → IO.Ref (Array Stored.Call) → Array Port → List VbmLlm.OpenAI.Tool →
      Option Sandbox → IO (List String) → LimitsT → String → String → String → Option String →
      String → Option JournalT → Option Nat → IO.Ref Nat → IO.Ref StatsT → Option InboxBackend →
      IO.Ref (List String) → Option GateCfg → IO.Ref (Option OutcomeT) → Option ReasonCfgT →
      Bool → IO.Ref Outcome.Reminders → IO.Ref Bool → Bool → Bool → IO.Ref SpendCtxT → String → EnvOut)
    (mkProfile       : LimitsT → Nat → Nat → ToolName → ProfileOut)
    (setupPorts      : SetupOut → Array Port)
    (setupSysText    : SetupOut → String)
    (setupMembers    : SetupOut → Option MembersT)
    (setupPump       : SetupOut → IO (List String))
    (setupSandbox    : SetupOut → Option Sandbox)
    (setupStop       : SetupOut → Option (IO.Ref (Option OutcomeT)))
    (setupReviewer   : SetupOut → Bool)
    (lim : LimitsT) (route : RouteT) (base key : String) (setup : SetupOut)
    (texts : Array String) (jr : JournalT) (jpath : String) (seen : List String)
    (crashN : Option Nat) (intent : String) (get : String → IO (Option String))
    (mem : Option MemoryWiring.Wiring) (priorNotes : Nat) (sessionFlag chatFlag : Bool)
    (discoverMcpPorts : List McpClient.McpServerConfig → IO (Array Port) := fun _ => pure #[])
    (onMcpErr         : String → IO (Array Port) := fun msg => throw (IO.userError msg)) :
    ioBuildEnvRun startReason mkGateCfg storePut sandboxCfg onlyIf die memTransport memPortsOf
      journalAppend recallPort dbQueryPort hostGwPort reportPort finishPort schemaOf parseData dirBackend
      emptyStats initialMoney routeModel routeCopilot mkEnv mkProfile
      setupPorts setupSysText setupMembers setupPump setupSandbox setupStop setupReviewer
      lim route base key setup texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag
      discoverMcpPorts onMcpErr =
      buildEnvWithHooksM
        { ioBuildEnvHooks startReason mkGateCfg storePut sandboxCfg onlyIf die memTransport memPortsOf
            journalAppend recallPort dbQueryPort hostGwPort reportPort finishPort schemaOf parseData dirBackend
            emptyStats initialMoney routeModel routeCopilot mkEnv mkProfile with
          discoverMcpPorts := discoverMcpPorts
          onMcpErr := onMcpErr }
        lim route base key
        (setupPorts setup) (setupSysText setup) (setupMembers setup) (setupPump setup)
        (setupSandbox setup) (setupStop setup) (setupReviewer setup)
        texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag := rfl

/-- Non-vacuity witness for `ioNatEnv_eq`, `ioSetupKit_eq`, `ioSetupKitRun_eq`, `ioSetupForKit_eq`, and `ioBuildEnvRun_eq`. -/
example :
    ioNatEnv "LUNG_UNSET_NONVAC" 7 = natEnvM (fun x => (IO.getEnv x : IO (Option String))) "LUNG_UNSET_NONVAC" 7 :=
  ioNatEnv_eq _ _
example :
    let h := ioSetupKitHooks (Sandbox := Unit) (MembersT := Unit) (OutcomeT := Unit) (ToolPort := Unit) (SetupOut := Unit)
      (fun _ _ => pure #[]) (fun _ => pure #[]) (fun _ => pure ()) (fun _ _ _ _ => pure "")
      (fun _ _ => ()) (fun _ _ _ _ _ _ _ _ => ())
    ioSetupKit h (some { refusal := some "bad role" }) 1000 false false false =
      setupKitWithHooksM h (some { refusal := some "bad role" }) 1000 false false false :=
  ioSetupKit_eq _ _ _ _ _ _
example :
    ioSetupKitRun (Sandbox := Unit) (MembersT := Unit) (OutcomeT := Unit) (ToolPort := Unit) (LimitsT := Nat) (VarsT := Option RoleSetup.Plan) (SetupOut := Unit)
      (fun _ _ => pure #[]) (fun _ => pure #[]) (fun _ => pure ()) (fun _ _ _ _ => pure "")
      (fun _ _ => ()) (fun _ _ _ _ _ _ _ _ => ()) id id 1000 (some { refusal := some "bad role" }) false false false =
      setupKitWithHooksM
        (ioSetupKitHooks (Sandbox := Unit) (MembersT := Unit) (OutcomeT := Unit) (ToolPort := Unit) (SetupOut := Unit)
          (fun _ _ => pure #[]) (fun _ => pure #[]) (fun _ => pure ()) (fun _ _ _ _ => pure "")
          (fun _ _ => ()) (fun _ _ _ _ _ _ _ _ => ()))
        (some { refusal := some "bad role" }) 1000 false false false :=
  ioSetupKitRun_eq _ _ _ _ _ _ _ _ _ _ _ _ _
example :
    ioSetupForKit (Sandbox := Unit) (MembersT := Unit) (OutcomeT := Unit) (ToolPort := Unit) (LimitsT := Nat) (VarsT := Option RoleSetup.Plan) (SetupOut := String)
      (fun _ _ => pure #[]) (fun _ => pure #[]) (fun _ => pure ()) (fun _ _ _ _ => pure "")
      (fun _ _ => ()) (fun _ sys _ _ _ _ _ _ => sys) id id id (fun _ t => t) (fun _ _ => pure none)
      1000 (some { refusal := some "bad role" }) false false false =
      setupForM
        (ioSetupKitRun (Sandbox := Unit) (MembersT := Unit) (OutcomeT := Unit) (ToolPort := Unit) (LimitsT := Nat) (VarsT := Option RoleSetup.Plan) (SetupOut := String)
          (fun _ _ => pure #[]) (fun _ => pure #[]) (fun _ => pure ()) (fun _ _ _ _ => pure "")
          (fun _ _ => ()) (fun _ sys _ _ _ _ _ _ => sys) id id 1000 (some { refusal := some "bad role" }) false false false)
        id (fun _ t => t) (pure none) (fun p => IO.FS.readFile p) :=
  ioSetupForKit_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
example :
    ioBuildEnvRun (Port := Unit) (Sandbox := Unit) (LimitsT := Unit) (RouteT := Unit) (JournalT := Unit)
      (ReasonCfgT := Unit) (StatsT := Unit) (SpendCtxT := Unit) (OutcomeT := Unit) (MembersT := Unit)
      (GateCfg := Unit) (InboxBackend := Unit) (MemTransport := Unit) (SetupOut := Unit) (EnvOut := Unit) (ProfileOut := Unit)
      (fun _ _ => pure ()) (fun _ _ _ _ _ => ()) (fun _ _ _ _ => pure (.ref 0 0))
      (fun _ => pyConfigToStrike (pyConfigOf { work := "/w", state := "/s", readOnlyPaths := [], protect := [], workReadOnly := false, pathExtra := "", network := false, workNamed := none } #[] #[] 0 none))
      (fun _ _ _ => pure ()) (fun _ => pure ()) () (fun _ _ _ _ _ _ _ => #[]) (fun _ _ => pure ())
      (fun _ => ()) () () () (fun _ => ()) (fun _ => LeanJson.Compat.Json.null) (fun _ => none) (fun _ => ())
      () () (fun _ => "") (fun _ => none)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ()) (fun _ _ _ _ => ())
      (fun _ => #[]) (fun _ => "") (fun _ => none) (fun _ => pure []) (fun _ => none) (fun _ => none) (fun _ => false)
      () () "" "" () #[] () "" [] none "" (fun _ => pure none) none 0 false false
      (fun _ => pure #[]) (fun msg => throw (IO.userError msg)) =
      buildEnvWithHooksM
        { ioBuildEnvHooks (Port := Unit) (Sandbox := Unit) (LimitsT := Unit) (RouteT := Unit) (JournalT := Unit)
            (ReasonCfgT := Unit) (StatsT := Unit) (SpendCtxT := Unit) (OutcomeT := Unit) (MembersT := Unit)
            (GateCfg := Unit) (InboxBackend := Unit) (MemTransport := Unit) (EnvOut := Unit) (ProfileOut := Unit)
            (fun _ _ => pure ()) (fun _ _ _ _ _ => ()) (fun _ _ _ _ => pure (.ref 0 0))
            (fun _ => pyConfigToStrike (pyConfigOf { work := "/w", state := "/s", readOnlyPaths := [], protect := [], workReadOnly := false, pathExtra := "", network := false, workNamed := none } #[] #[] 0 none))
            (fun _ _ _ => pure ()) (fun _ => pure ()) () (fun _ _ _ _ _ _ _ => #[]) (fun _ _ => pure ())
            (fun _ => ()) () () () (fun _ => ()) (fun _ => LeanJson.Compat.Json.null) (fun _ => none) (fun _ => ())
            () () (fun _ => "") (fun _ => none)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ()) (fun _ _ _ _ => ()) with
          discoverMcpPorts := fun _ => pure #[]
          onMcpErr := fun msg => throw (IO.userError msg) }
        () () "" "" #[] "" none (pure []) none none false #[] () "" [] none "" (fun _ => pure none) none 0 false false :=
  rfl

/-- `IO` wrapper for `openQueueWithFencedH`, supplying `IO.FS.createDirAll` so `impl/Lung/Roles.lean` holds no `openQueue` wrapper body. -/
def ioOpenQueue {LogBackend Jr : Type}
    (fileLogFenced : String → IO LogBackend)
    (openJournal : LogBackend → Option String → Bool → Bool → Bool → Option String → IO (Jr × Array Entry))
    (appendRecord : Jr → Entry → IO Unit)
    (dir : System.FilePath) : IO ((String → String → IO Unit) × Array (String × String)) :=
  openQueueWithFencedH IO.FS.createDirAll fileLogFenced openJournal appendRecord dir

theorem ioOpenQueue_eq {LogBackend Jr : Type}
    (fileLogFenced : String → IO LogBackend)
    (openJournal : LogBackend → Option String → Bool → Bool → Bool → Option String → IO (Jr × Array Entry))
    (appendRecord : Jr → Entry → IO Unit)
    (dir : System.FilePath) :
    ioOpenQueue fileLogFenced openJournal appendRecord dir =
      openQueueWithFencedH IO.FS.createDirAll fileLogFenced openJournal appendRecord dir := rfl

/-- `IO` wrapper for `ioGateFromEnv` that takes `mkCfg` with `members` first and computes `members.isSome`
inside `LungSpec.RolesRead`, so `impl/Lung/Roles.lean` holds no `gateFromEnv` wrapper body. -/
def ioGateFromEnvRun {MembersT CfgOut : Type}
    (mkCfg : Option MembersT → Option String → Option String → Bool → String → CfgOut)
    (work : String) (members : Option MembersT)
    (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) :
    IO (Option CfgOut × Nat) :=
  ioGateFromEnv (mkCfg members) work members.isSome get

theorem ioGateFromEnvRun_eq {MembersT CfgOut : Type}
    (mkCfg : Option MembersT → Option String → Option String → Bool → String → CfgOut)
    (work : String) (members : Option MembersT) (get : String → IO (Option String)) :
    ioGateFromEnvRun mkCfg work members get =
      gateFromEnvM (fun k => (IO.getEnv k : IO (Option String))) get (mkCfg members) work members.isSome := rfl

/-- `IO` wrapper for `ioInboxFor` that accepts `_setup` and defaults `get` to `IO.getEnv` inside
`LungSpec.RolesRead`, so `impl/Lung/Roles.lean` holds no `inboxFor` wrapper body. -/
def ioInboxForRun {SetupOut Backend : Type}
    (dirBackend : System.FilePath → Backend)
    (_setup : SetupOut) (jpath : String)
    (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) :
    IO (Option Backend) :=
  ioInboxFor dirBackend jpath get

theorem ioInboxForRun_eq {SetupOut Backend : Type}
    (dirBackend : System.FilePath → Backend)
    (setup : SetupOut) (jpath : String) (get : String → IO (Option String)) :
    ioInboxForRun dirBackend setup jpath get =
      inboxForM get (fun p => dirBackend p) jpath := rfl

/-- `IO` wrapper for `ioPrintMetrics` that projects `statsR` and `storeR` from `Env` inside
`LungSpec.RolesRead`, so `impl/Lung/Roles.lean` holds no `printMetrics` wrapper body. -/
def ioPrintMetricsRun {EnvT StatsT : Type}
    (getCalls getPrompt getCached getBreaks getDrift : StatsT → Nat)
    (envStats : EnvT → IO.Ref StatsT)
    (envStore : EnvT → IO.Ref (Array String))
    (env : EnvT) : IO Unit :=
  ioPrintMetrics getCalls getPrompt getCached getBreaks getDrift (envStats env) (envStore env)

theorem ioPrintMetricsRun_eq {EnvT StatsT : Type}
    (getCalls getPrompt getCached getBreaks getDrift : StatsT → Nat)
    (envStats : EnvT → IO.Ref StatsT)
    (envStore : EnvT → IO.Ref (Array String))
    (env : EnvT) :
    ioPrintMetricsRun getCalls getPrompt getCached getBreaks getDrift envStats envStore env =
      printMetricsM (fun s => IO.eprintln s) ST.Ref.get
        getCalls getPrompt getCached getBreaks getDrift (envStats env) (envStore env) := rfl

/-- Non-vacuity witness for `ioOpenQueue_eq`, `ioGateFromEnvRun_eq`, `ioInboxForRun_eq`, and `ioPrintMetricsRun_eq`. -/
example :
    ioOpenQueue (LogBackend := Unit) (Jr := Unit) (fun _ => pure ()) (fun _ _ _ _ _ _ => pure ((), #[])) (fun _ _ => pure ()) (System.FilePath.mk "/q") =
      openQueueWithFencedH IO.FS.createDirAll (fun _ => pure ()) (fun _ _ _ _ _ _ => pure ((), #[])) (fun _ _ => pure ()) (System.FilePath.mk "/q") :=
  ioOpenQueue_eq _ _ _ _
example :
    ioGateFromEnvRun (MembersT := Unit) (CfgOut := String) (fun _ _ _ _ w => w) "/w" none (fun _ => pure none) =
      gateFromEnvM (fun k => (IO.getEnv k : IO (Option String))) (fun _ => pure none) (fun _ _ _ w => w) "/w" false :=
  ioGateFromEnvRun_eq _ _ _ _
example :
    ioInboxForRun (SetupOut := Unit) (Backend := System.FilePath) (fun p => p) () "/j" (fun _ => pure none) =
      inboxForM (m := IO) (fun _ => pure none) (fun p => System.FilePath.mk p) "/j" :=
  ioInboxForRun_eq _ _ _ _
example (statsR : IO.Ref (Nat × Nat × Nat × Nat × Nat)) (storeR : IO.Ref (Array String)) :
    ioPrintMetricsRun (EnvT := IO.Ref (Nat × Nat × Nat × Nat × Nat) × IO.Ref (Array String))
      (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2.1) (fun p => p.2.2.2.2)
      Prod.fst Prod.snd (statsR, storeR) =
      printMetricsM (fun s => IO.eprintln s) ST.Ref.get
        (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2.1) (fun p => p.2.2.2.2)
        statsR storeR :=
  ioPrintMetricsRun_eq _ _ _ _ _ _ _ _

end LungSpec.RolesRead
