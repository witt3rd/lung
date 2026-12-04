import Lung.Vars
import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.CopilotNet
import Lung.Memory
import LungSpec.Actor
import LungSpec.HostDrive
import LungSpec.Instances
import LungSpec.Instructions
import LungSpec.MemoryRetain
import LungSpec.MemoryTools
import LungSpec.MemoryWiring
import LungSpec.Outcome
import LungSpec.Policy
import LungSpec.Preamble
import LungSpec.ReviewTool
import LungSpec.RoleGuard
import LungSpec.RoleSetup
import LungSpec.RolesRead
import LungSpec.SessionRound
import LungSpec.System
import LungSpec.WireRequest
/-! # Roles are profiles (decision 0007)

What a role is, built from the environment: its tool ports, its system text, its members, its door for messages from outside, the verifier's
checks, the inbox, and the environment the interpreter runs in. A solo coder has `python`; a steward the fleet verbs; a chief the ledger
and steward verbs. The machine is the same for all of them. -/
open LungSpec LungSpec.System Lean

/-- What a role is: its tools, its words, its members, its door for messages from outside. -/
structure Setup where
  ports   : Array Lung.Ports.ToolPort
  sysText : String
  members : Option Lung.Verifier.Members := none
  pump    : IO (List String) := pure []
  sandbox : Option Lung.Py.Sandbox := none
  roleInbox : Bool := false              -- a role with members keeps an inbox even when nobody steers it
  stop    : Option (IO.Ref (Option VbmWork.Outcome)) := none   -- a coder's first-write stop (`Interp.drive` makes no further model call once it is set)
  reviewer : Bool := false               -- the reviewer profile (`--reviewer`): `report_findings` in the tool list, and the text that says so

/-- A natural from the environment; how it is read (unset or not a decimal is the default) is `LungSpec.RoleGuard.parseNat`. -/
def natEnv (k : String) (d : Nat) : IO Nat := do
  pure (LungSpec.RoleGuard.parseNat (← IO.getEnv k) d)

/-- Open a member's queue journal: its tasks or asks (and the chief's away state), as records in a chained, signed journal with one live writer,
kept across runs. The queue is a projection of it (the last record for an id wins). -/
def openQueue (dir : System.FilePath) : IO ((String → String → IO Unit) × Array (String × String)) :=
  LungSpec.RolesRead.openQueueM
    IO.FS.createDirAll
    (fun path => do Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path))
    (fun jr e => jr.append e)
    dir

abbrev ofKind := LungSpec.RolesRead.ofKind

/-- What a role is built from: the spec's plan of the process (`LungSpec.RoleSetup.plan`: its refusal, or the one role it is, with every directory, number and default),
and this performs the one role that is set: it opens the ledger, the queue, the port, the sandbox. -/
def setupKit (lim : Lung.Limits) (vars : Lung.Vars) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO Setup :=
  let fx : LungSpec.RolesRead.SetupKitEffects IO Lung.Py.Sandbox (IO.Ref (Option VbmWork.Outcome)) Setup :=
    { getEnv := fun k => (IO.getEnv k : IO (Option String))
      currentDir := do pure (← IO.currentDir).toString
      throwErr := fun why => throw (IO.userError why)
      foundSkills := fun w ns => Lung.Instructions.foundSkills w ns
      agentsFiles := fun w => Lung.Instructions.agentsFiles w
      newSandbox := fun prep =>
        Lung.Py.Sandbox.new
          { skills := prep.skills, agentsSeen := prep.agentsSeen, store := prep.store, workdir := prep.workdir,
            workReadOnly := prep.workReadOnly, protect := prep.protect, roExtra := prep.roExtra,
            pathExtra := prep.pathExtra, network := prep.network, timeoutMs := prep.timeoutMs,
            oauthDir := prep.oauthDir }
      newStop := IO.mkRef none
      orientation := fun wn ws no ns => Lung.Instructions.orientation wn ws no ns
      buildSetup := fun sb stop sysText reviewer =>
        { ports := #[Lung.Ports.pythonPort sb stop], sysText, sandbox := some sb, stop := some stop, reviewer } }
  LungSpec.RolesRead.setupKitM fx vars.plan lim.pyMs noOrient noSkills reviewerFlag

/-- The run's kit, with its profile's instructions (`LUNG_INSTRUCTIONS`, a file) after the kit's own text. -/
def setupFor (lim : Lung.Limits) (vars : Lung.Vars := {}) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO Setup :=
  LungSpec.RolesRead.setupForM
    (setupKit lim vars noOrient noSkills reviewerFlag)
    (·.sysText)
    (fun s t => { s with sysText := t })
    (vars.get "LUNG_INSTRUCTIONS")
    (fun p => IO.FS.readFile p)

/-- The verifier's checks for this run: the role's members, and whatever the environment asks for. -/
def gateFromEnv (work : String) (members : Option Lung.Verifier.Members) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO (Option Lung.Verifier.Cfg × Nat) :=
  LungSpec.RolesRead.gateFromEnvM
    (fun k => (IO.getEnv k : IO (Option String)))
    get
    (fun pattern verify requireChange workdir => { members, pattern, verify, requireChange, workdir })
    work
    members.isSome

def inboxFor (_setup : Setup) (jpath : String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO (Option Lung.InboxPort.Backend) :=
  LungSpec.RolesRead.inboxForM get (fun p => Lung.InboxPort.dirBackend p) jpath

def printMetrics (env : Lung.Interp.Env) : IO Unit := do
  let x ← env.stats.get
  IO.eprintln s!"[metrics] model calls {x.calls}, prompt tokens {x.prompt}, cached {x.cached} ({LungSpec.RolesRead.cachedPercent x.prompt x.cached}%), explicit cache breaks {x.breaks}, model drift {x.drift}, store {(← env.store.get).size} records"

/-- The environment a run works in: the store, the tools, the journal, the limits and the switches. `intent` is the item's
**INTENT** — the first message of the run, as it was given — which a money checkpoint hands to the decision model
(`LungSpec.SpendQuestions.taskKey`): the request as it was given, never the agent's account of itself. -/
def buildEnv (lim : Lung.Limits) (route : Lung.Models.Route) (base key : String) (setup : Setup) (texts : Array String)
    (jr : Lung.Jnl.Journal) (jpath : String) (seen : List String) (crashN : Option Nat)
    (intent : String := "") (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String)))
    (mem : Option LungSpec.MemoryWiring.Wiring := none) (priorNotes : Nat := 0) (sessionFlag : Bool := false) (chatFlag : Bool := false) :
    IO (Lung.Interp.Env × Profile) := do
  let reasoning := some (← Lung.Reasoning.start jpath key)
  let fx : LungSpec.RolesRead.BuildEnvEffects IO Lung.Ports.ToolPort (IO.Ref (Array String)) (IO.Ref (Array Lung.Native.Call))
      (IO.Ref Nat) Lung.Verifier.Cfg Lung.InboxPort.Backend (Lung.Interp.Env × Profile) :=
    { getWorkdir := IO.getEnv "LUNG_WORKDIR"
      getGate := fun wd => gateFromEnv wd setup.members get
      newStore := IO.mkRef texts
      startReason := pure ()
      newCalls := IO.mkRef #[]
      newPersisted := IO.mkRef 0
      mkMemPorts := fun storeR persistedR => do
        let runId := LungSpec.MemoryRetain.runIdOf (← IO.getEnv LungSpec.MemoryRetain.runIdVar)
          (LungSpec.MemoryRetain.freshId ((← IO.getRandomBytes 8).toList.map (·.toNat)))
        let count ← IO.mkRef priorNotes
        let put (t : String) : IO Payload := Lung.Store.put storeR (some jr) t (setup.sandbox.map (·.cfg.store / "handles"))
        let hook : IO Unit := do
          let n ← persistedR.modifyGet fun n => (n + 1, n + 1)
          Lung.Interp.onlyIf (LungSpec.HostDrive.crashesAt crashN n) (Lung.Interp.die n) ()
        pure (Lung.Memory.portsOf Lung.Memory.http mem runId count put jr.append hook)
      getDbQueryEnv := get "LUNG_DB_QUERY"
      recallPort := Lung.Ports.recallPort
      dbQueryPort := Lung.Ports.dbQueryPort
      reportPort := Lung.Ports.reportPort
      finishPort := Lung.Ports.finishPort
      schemaOf := (·.schema)
      parseData := Lung.Native.parseData
      getInbox := inboxFor setup jpath get
      buildResult := fun storeR callsR persistedR gateCfg gateRounds inbox plan => do
        let env : Lung.Interp.Env :=
          { store := storeR, calls := callsR, tools := plan.toolPorts, toolDecls := plan.toolDecls, sandbox := setup.sandbox,
            pump := setup.pump, lim := lim, model := route.model, base := base, key := key, cp := route.copilot,
            sysText := setup.sysText, journal := some jr, crashAfter := crashN, persisted := persistedR, stats := (← IO.mkRef {}),
            inbox, seen := (← IO.mkRef seen), gate := gateCfg, stop := (← setup.stop.getDM (IO.mkRef none)),
            outcomes := plan.outcomes, reasoning,
            reminders := (← IO.mkRef LungSpec.RolesRead.initialReminders), reported := (← IO.mkRef false),
            session := plan.session, replyEnds := plan.replyEnds,
            money := (← IO.mkRef Lung.Spend.Ctx.initial), intent := intent }
        pure (env, Lung.Interp.profileOf lim plan.toolCount gateRounds plan.endSlot) }
  LungSpec.RolesRead.buildEnvM fx sessionFlag chatFlag setup.reviewer setup.members.isSome setup.sandbox.isSome setup.ports mem

