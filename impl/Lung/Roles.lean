import Lung.Vars
import Lung.Delegation
import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.CopilotNet
import Lung.Memory
import Lung.McpPort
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

/-- A natural from the environment, delegating orchestration to `LungSpec.RolesRead.ioNatEnv`. -/
abbrev natEnv : String → Nat → IO Nat :=
  LungSpec.RolesRead.ioNatEnv

/-- Open a member's queue journal: its tasks or asks (and the chief's away state), as records in a chained, signed journal with one live writer,
kept across runs. The queue is a projection of it (the last record for an id wins). -/
abbrev openQueue (dir : System.FilePath) : IO ((String → String → IO Unit) × Array (String × String)) :=
  LungSpec.RolesRead.ioOpenQueue
    Lung.Jnl.fileLogFenced
    @Lung.Jnl.Journal.open
    Lung.Jnl.Journal.append
    dir

abbrev ofKind := LungSpec.RolesRead.ofKind

/-- What a role is built from: the spec's plan of the process (`LungSpec.RoleSetup.plan`: its refusal, or the one role it is, with every directory, number and default),
delegating hook assembly and orchestration to `LungSpec.RolesRead.ioSetupKitRun`. -/
abbrev setupKit (lim : Lung.Limits) (vars : Lung.Vars) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) (pythonEnabled : Bool := true) (replyEnds : Bool := false) : IO Setup :=
  LungSpec.RolesRead.ioSetupKitRun
    @Lung.Instructions.foundSkills
    Lung.Instructions.agentsFiles
    Lung.Py.Sandbox.new
    @Lung.Instructions.orientation
    Lung.Ports.pythonPort
    Setup.mk
    LungSpec.Mesh.LoadedVars.plan
    LungSpec.RunLimits.Limits.pyMs
    lim vars noOrient noSkills reviewerFlag pythonEnabled replyEnds

/-- The run's kit, with its profile's instructions (`LUNG_INSTRUCTIONS`, a file) after the kit's own text. -/
abbrev setupFor (lim : Lung.Limits) (vars : Lung.Vars := {}) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) (pythonEnabled : Bool := true) (replyEnds : Bool := false)
    (python := Lung.Ports.pythonPort) : IO Setup :=
  LungSpec.RolesRead.ioSetupForKit
    @Lung.Instructions.foundSkills
    Lung.Instructions.agentsFiles
    Lung.Py.Sandbox.new
    @Lung.Instructions.orientation
    python
    Setup.mk
    LungSpec.Mesh.LoadedVars.plan
    LungSpec.RunLimits.Limits.pyMs
    Setup.sysText
    (fun s t => { s with sysText := t })
    Lung.Vars.get
    lim vars noOrient noSkills reviewerFlag pythonEnabled replyEnds

/-- The verifier's checks for this run: the role's members, and whatever the environment asks for. -/
abbrev gateFromEnv (work : String) (members : Option Lung.Verifier.Members) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO (Option Lung.Verifier.Cfg × Nat) :=
  LungSpec.RolesRead.ioGateFromEnvRun
    Lung.Verifier.Cfg.mk
    work
    members
    get

abbrev inboxFor (_setup : Setup) (jpath : String) (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) : IO (Option Lung.InboxPort.Backend) :=
  LungSpec.RolesRead.ioInboxForRun Lung.InboxPort.dirBackend _setup jpath get

abbrev printMetrics (env : Lung.Interp.Env) : IO Unit :=
  LungSpec.RolesRead.ioPrintMetricsRun
    Lung.Interp.Stats.calls
    Lung.Interp.Stats.prompt
    Lung.Interp.Stats.cached
    Lung.Interp.Stats.breaks
    Lung.Interp.Stats.drift
    Lung.Interp.Env.stats
    Lung.Interp.Env.store
    env

/-- The environment a run works in: the store, the tools, the journal, the limits and the switches. `intent` is the item's
**INTENT** — the first message of the run, as it was given — which a money checkpoint hands to the decision model
(`LungSpec.SpendQuestions.taskKey`): the request as it was given, never the agent's account of itself. -/
def buildEnv (lim : Lung.Limits) (route : Lung.Models.Route) (base key : String) (setup : Setup) (texts : Array String)
    (jr : Lung.Jnl.Journal) (jpath : String) (seen : List String) (crashN : Option Nat)
    (intent : String := "") (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String)))
    (mem : Option LungSpec.MemoryWiring.Wiring := none) (priorNotes : Nat := 0) (sessionFlag : Bool := false) (chatFlag : Bool := false)
    (append : Lung.Jnl.Journal → LungSpec.Entry → IO Unit := Lung.Jnl.Journal.append) :
    IO (Lung.Interp.Env × Profile) := do
  let authorizeSend ← Lung.Delegation.transport jpath
  let docs ← if mem.isSome then Lung.Memory.docHydrationOfEnv get else pure {}
  LungSpec.RolesRead.ioBuildEnvRun
    Lung.Reasoning.start
    Lung.Verifier.Cfg.mk
    (@Lung.Store.putWith append)
    LungSpec.PyStrike.Sandbox.cfg
    Lung.Interp.onlyIf
    Lung.Interp.die
    Lung.Memory.http
    (fun tr w runId count store note hook => Lung.Memory.allPortsOf tr w docs runId count store note hook ++ Lung.Memory.probePortsOf tr w note)
    append
    Lung.Ports.recallPort
    Lung.Ports.dbQueryPort
    Lung.Ports.hostGwPort
    Lung.Ports.reportPort
    Lung.Ports.finishPort
    LungSpec.ToolPorts.ToolPortM.schema
    Lung.Native.parseData
    Lung.InboxPort.dirBackend
    {}
    Lung.Spend.Ctx.initial
    LungSpec.Policy.Route.model
    LungSpec.Policy.Route.copilot
    (fun a b c d e f g h i j k l m n o p q r s t u v w x y z aa ab =>
      Lung.Interp.Env.mk a b c d e f g h i j k l m n o p q r s t u v w x y z aa ab append authorizeSend Lung.Llm.direct)
    @Lung.Interp.profileOf
    Setup.ports
    Setup.sysText
    Setup.members
    Setup.pump
    Setup.sandbox
    Setup.stop
    Setup.reviewer
    lim route base key setup texts jr jpath seen crashN intent get mem priorNotes sessionFlag chatFlag
    Lung.McpPort.discoverPorts
