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
  reviewer : Bool := false               -- the reviewer profile (`LUNG_REVIEWER=1`): `report_findings` in the tool list, and the text that says so

/-- A natural from the environment; how it is read (unset or not a decimal is the default) is `LungSpec.RoleGuard.parseNat`. -/
def natEnv (k : String) (d : Nat) : IO Nat := do
  pure (LungSpec.RoleGuard.parseNat (← IO.getEnv k) d)

/-- Open a member's queue journal: its tasks or asks (and the chief's away state), as records in a chained, signed journal with one live writer,
kept across runs. The queue is a projection of it (the last record for an id wins). -/
def openQueue (dir : System.FilePath) : IO ((String → String → IO Unit) × Array (String × String)) := do
  IO.FS.createDirAll dir
  let path := (dir / "queue.journal").toString
  let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path)
  pure (fun kind j => jr.append (.record kind (Policy.redactText j)), LungSpec.RolesRead.queueRecords entries)

abbrev ofKind := LungSpec.RolesRead.ofKind

/-- What a role is built from: the spec's plan of the process (`LungSpec.RoleSetup.plan`: its refusal, or the one role it is, with every directory, number and default),
and this performs the one role that is set: it opens the ledger, the queue, the port, the sandbox. -/
def setupKit (lim : Lung.Limits) (vars : Lung.Vars) (noOrient : Bool := false) (noSkills : Bool := false) : IO Setup := do
  -- a run started as an instance was booted from the mesh (`Lung.Vars.load`); otherwise the role's environment, as before
  let p ← match vars.plan with
    | some p => pure p
    | none => do
      let env ← LungSpec.RoleSetup.vars.mapM fun k => do pure (k, ← IO.getEnv k)
      pure (LungSpec.RoleSetup.plan env (← IO.currentDir).toString)
  if let some why := p.refusal then throw (IO.userError why)
  let some s := p.solo | throw (IO.userError "no role")
  let skills ← Lung.Instructions.foundSkills s.work noSkills
  let agents ← if noOrient then pure #[] else Lung.Instructions.agentsFiles s.work
  let prep := LungSpec.RolesRead.pyConfigOf s skills agents lim.pyMs (← IO.getEnv "LUNG_OAUTH_DIR")
  let cfg : Lung.Py.Config :=
    { skills := prep.skills, agentsSeen := prep.agentsSeen, store := prep.store, workdir := prep.workdir,
      workReadOnly := prep.workReadOnly, protect := prep.protect, roExtra := prep.roExtra,
      pathExtra := prep.pathExtra, network := prep.network, timeoutMs := prep.timeoutMs,
      oauthDir := prep.oauthDir }
  let sb ← Lung.Py.Sandbox.new cfg
  let stop ← IO.mkRef none
  -- a reviewer (`LUNG_REVIEWER=1`, decision 0031) is an ordinary solo agent whose run ends with the typed `report_findings`: its system text says so and its
  -- tool list gains that tool after `python` and `recall`. Off, the text and the tool list are byte for byte what a solo coder always had.
  let reviewer := LungSpec.ReviewTool.enabled (← IO.getEnv "LUNG_REVIEWER")
  -- the stable prefix (decision 0002): instructions stacked in the system text, byte for byte across restarts
  let orient ← Lung.Instructions.orientation s.workNamed true noOrient noSkills
  pure { ports := #[Lung.Ports.pythonPort sb stop], sysText := LungSpec.RolesRead.kitSysText reviewer orient, sandbox := some sb, stop := some stop, reviewer := reviewer }

/-- The run's kit, with its profile's instructions (`LUNG_INSTRUCTIONS`, a file) after the kit's own text. -/
def setupFor (lim : Lung.Limits) (vars : Lung.Vars := {}) (noOrient : Bool := false) (noSkills : Bool := false) : IO Setup := do
  let s ← setupKit lim vars noOrient noSkills
  let extra ← (← vars.get "LUNG_INSTRUCTIONS").mapM IO.FS.readFile
  pure { s with sysText := LungSpec.RolesRead.withInstructions s.sysText extra }

/-- The verifier's checks for this run: the role's members, and whatever the environment asks for. -/
def gateFromEnv (work : String) (members : Option Lung.Verifier.Members) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO (Option Lung.Verifier.Cfg × Nat) := do
  let pattern ← IO.getEnv "LUNG_REQUIRE_PATTERN"
  let verify ← IO.getEnv "LUNG_VERIFY"
  let requireChange := (← IO.getEnv "LUNG_REQUIRE_CHANGE").isSome
  -- whether there is a gate, and for how many rounds, is `LungSpec.RoleGuard.gateRounds` (`gateRounds_on_iff`)
  let some rounds := LungSpec.RoleGuard.gateRounds pattern verify requireChange members.isSome (← get "LUNG_VERIFY_ROUNDS") | return (none, 0)
  pure (some { members, pattern, verify, requireChange, workdir := work }, rounds)

def inboxFor (_setup : Setup) (jpath : String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO (Option Lung.InboxPort.Backend) := do
  -- every agent has an inbox: it is how it is steered and stopped; the index records this same directory (`LungSpec.Instances.inboxOf`)
  pure (some (Lung.InboxPort.dirBackend (LungSpec.Instances.inboxOf (← get "LUNG_INBOX") jpath)))

def printMetrics (env : Lung.Interp.Env) : IO Unit := do
  let x ← env.stats.get
  IO.eprintln s!"[metrics] model calls {x.calls}, prompt tokens {x.prompt}, cached {x.cached} ({LungSpec.RolesRead.cachedPercent x.prompt x.cached}%), explicit cache breaks {x.breaks}, model drift {x.drift}, store {(← env.store.get).size} records"

def crashAfter : IO (Option Nat) := do pure (LungSpec.RolesRead.crashAfterOf (← IO.getEnv "LUNG_CRASH_AFTER"))

/-- The environment a run works in: the store, the tools, the journal, the limits and the switches. `intent` is the item's
**INTENT** — the first message of the run, as it was given — which a money checkpoint hands to the decision model
(`LungSpec.SpendQuestions.taskKey`): the request as it was given, never the agent's account of itself. -/
def buildEnv (lim : Lung.Limits) (route : Lung.Models.Route) (base key : String) (setup : Setup) (texts : Array String)
    (jr : Lung.Jnl.Journal) (jpath : String) (seen : List String) (crashN : Option Nat)
    (intent : String := "") (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String)))
    (mem : Option LungSpec.MemoryWiring.Wiring := none) (priorNotes : Nat := 0) (sessionFlag : Bool := false) :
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
      getReplyEnds := LungSpec.SessionRound.replyEndsIO get
      buildResult := fun storeR callsR persistedR gateCfg gateRounds inbox replyEnds plan => do
        let env : Lung.Interp.Env :=
          { store := storeR, calls := callsR, tools := plan.toolPorts, toolDecls := plan.toolDecls, sandbox := setup.sandbox,
            pump := setup.pump, lim := lim, model := route.model, base := base, key := key, cp := route.copilot,
            sysText := setup.sysText, journal := some jr, crashAfter := crashN, persisted := persistedR, stats := (← IO.mkRef {}),
            inbox, seen := (← IO.mkRef seen), gate := gateCfg, stop := (← setup.stop.getDM (IO.mkRef none)),
            outcomes := plan.outcomes, reasoning,
            reminders := (← IO.mkRef LungSpec.RolesRead.initialReminders), reported := (← IO.mkRef false),
            session := plan.session, replyEnds,
            money := (← IO.mkRef Lung.Spend.Ctx.initial), intent := intent }
        pure (env, Lung.Interp.profileOf lim plan.toolCount gateRounds plan.endSlot) }
  LungSpec.RolesRead.buildEnvM fx sessionFlag setup.reviewer setup.members.isSome setup.sandbox.isSome setup.ports mem

