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

/-- A natural from the environment, delegating orchestration to `LungSpec.RolesRead.natEnvM`. -/
def natEnv (k : String) (d : Nat) : IO Nat :=
  LungSpec.RolesRead.natEnvM (fun x => (IO.getEnv x : IO (Option String))) k d

/-- Open a member's queue journal: its tasks or asks (and the chief's away state), as records in a chained, signed journal with one live writer,
kept across runs. The queue is a projection of it (the last record for an id wins). -/
def openQueue (dir : System.FilePath) : IO ((String → String → IO Unit) × Array (String × String)) :=
  LungSpec.RolesRead.openQueueWithFencedH
    IO.FS.createDirAll
    Lung.Jnl.fileLogFenced
    @Lung.Jnl.Journal.open
    Lung.Jnl.Journal.append
    dir

abbrev ofKind := LungSpec.RolesRead.ofKind

private abbrev setupKitHooks :
    LungSpec.RolesRead.SetupKitWireHooks IO IO.Ref Lung.Py.Sandbox VbmWork.Outcome Lung.Ports.ToolPort Setup :=
  LungSpec.RolesRead.mkSetupKitWireHooks
    (fun k => (IO.getEnv k : IO (Option String)))
    IO.currentDir
    (@throw IO.Error IO _)
    IO.userError
    @Lung.Instructions.foundSkills
    Lung.Instructions.agentsFiles
    Lung.Py.Sandbox.new
    (fun a => IO.mkRef a)
    @Lung.Instructions.orientation
    Lung.Ports.pythonPort
    Setup.mk

/-- What a role is built from: the spec's plan of the process (`LungSpec.RoleSetup.plan`: its refusal, or the one role it is, with every directory, number and default),
delegating hook assembly and orchestration to `LungSpec.RolesRead.setupKitWithHooksM`. -/
def setupKit (lim : Lung.Limits) (vars : Lung.Vars) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO Setup :=
  LungSpec.RolesRead.setupKitWithHooksM setupKitHooks vars.plan lim.pyMs noOrient noSkills reviewerFlag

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

def printMetrics (env : Lung.Interp.Env) : IO Unit :=
  LungSpec.RolesRead.printMetricsM
    IO.eprintln
    ST.Ref.get
    Lung.Interp.Stats.calls
    Lung.Interp.Stats.prompt
    Lung.Interp.Stats.cached
    Lung.Interp.Stats.breaks
    Lung.Interp.Stats.drift
    env.stats
    env.store

private abbrev buildEnvHooks :
    LungSpec.RolesRead.BuildEnvWireHooks IO IO.Ref Lung.Ports.ToolPort Lung.Py.Sandbox Lung.Limits Lung.Models.Route
      Lung.Jnl.Journal Lung.Reasoning.Cfg Lung.Interp.Stats Lung.Spend.Ctx VbmWork.Outcome Lung.Verifier.Members
      Lung.Verifier.Cfg Lung.InboxPort.Backend Lung.Memory.Transport UInt8 USize Lung.Interp.Env Profile :=
  LungSpec.RolesRead.mkBuildEnvWireHooks
    Lung.Reasoning.start
    (fun k => (IO.getEnv k : IO (Option String)))
    Lung.Verifier.Cfg.mk
    (fun a => IO.mkRef a)
    IO.getRandomBytes
    USize.ofNat
    UInt8.toNat
    ByteArray.toList
    @Lung.Store.put
    LungSpec.PyStrike.Sandbox.cfg
    ST.Ref.modifyGet
    Lung.Interp.onlyIf
    Lung.Interp.die
    Lung.Memory.http
    Lung.Memory.portsOf
    Lung.Jnl.Journal.append
    Lung.Ports.recallPort
    Lung.Ports.dbQueryPort
    Lung.Ports.reportPort
    Lung.Ports.finishPort
    LungSpec.ToolPorts.ToolPortM.schema
    Lung.Native.parseData
    Lung.InboxPort.dirBackend
    {}
    Lung.Spend.Ctx.initial
    LungSpec.Policy.Route.model
    LungSpec.Policy.Route.copilot
    Lung.Interp.Env.mk
    @Lung.Interp.profileOf

/-- The environment a run works in: the store, the tools, the journal, the limits and the switches. `intent` is the item's
**INTENT** — the first message of the run, as it was given — which a money checkpoint hands to the decision model
(`LungSpec.SpendQuestions.taskKey`): the request as it was given, never the agent's account of itself. -/
def buildEnv (lim : Lung.Limits) (route : Lung.Models.Route) (base key : String) (setup : Setup) (texts : Array String)
    (jr : Lung.Jnl.Journal) (jpath : String) (seen : List String) (crashN : Option Nat)
    (intent : String := "") (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String)))
    (mem : Option LungSpec.MemoryWiring.Wiring := none) (priorNotes : Nat := 0) (sessionFlag : Bool := false) (chatFlag : Bool := false) :
    IO (Lung.Interp.Env × Profile) :=
  LungSpec.RolesRead.buildEnvWithHooksM buildEnvHooks lim route base key
    setup.ports setup.sysText setup.members setup.pump setup.sandbox setup.stop setup.reviewer
    texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag
