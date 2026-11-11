import Lean.Data.Json
import Lung.Native
import Lung.Python
import Lung.Fleet
import Lung.Chief
import Lung.Verifier
import LungSpec.ToolPorts
import LungSpec.ReviewTool
/-! # Tool ports (decision 0007 section 11): what a profile's tools are

A tool is a port: a name, the schema the model sees, a cheap check that the arguments fit, and a runner. The machine decides whether a
call may run (known, valid, granted, not a repeat: `refusal`); the port only runs it. A role is a profile that bundles ports: a solo
coder has `python`; a steward has the fleet verbs; a chief has the ledger and steward verbs. The fleet and chief runners are the
existing state machines (`Fleet`, `Chief`), which use the proved delegation ladder; they are unverified handlers. -/
open Lean

namespace Lung.Ports

structure ToolPort where
  name   : String
  schema : Json                          -- the provider's function declaration
  valid  : Json → Bool                   -- do the arguments fit the schema (the machine refuses a call that does not)
  run    : String → IO (Bool × String)   -- the arguments exactly as the model sent them → (it ran, the text for the model)

instance : Inhabited ToolPort := ⟨{ name := "", schema := Json.null, valid := fun _ => false, run := fun _ => pure (false, "") }⟩

def schemaName (entry : Json) : String := LungSpec.ToolPorts.schemaName entry

/-- The one native tool of a coder: Python in the jail. -/
def pythonPort (sb : Lung.Py.Sandbox) (stop : IO.Ref (Option LungSpec.Outcome.Outcome)) : ToolPort where
  name := "python"
  schema := LungSpec.ToolPorts.firstDeclared Lung.Native.tools
  valid := LungSpec.ToolPorts.pyValid
  run args := do
    let r ← sb.strike (LungSpec.ToolPorts.pyCode args)
    -- the first write the jail refuses, read from the strike's STRUCTURE (its uncaught exception, a failed command's output), never from text that quotes the words: the spec's report ends the run (`Interp.drive`)
    for m in LungSpec.PyStrike.Reply.writeStop (sb.cfg.protect.toList.map (·.toString)) sb.cfg.workdir.toString r do
      stop.modify (·.or (some m))
    pure (r.ok, r.render)

/-- The tool that ends a run with its typed outcome (`LungSpec.Outcome`): the arguments are the outcome; it ran, and so ends the run, iff they read and cite only calls the run made (`LungSpec.Outcome.finishRun`). -/
def finishPort (calls : IO.Ref (Array Lung.Native.Call)) : ToolPort where
  name := LungSpec.Outcome.finishName
  schema := LungSpec.Outcome.schema
  valid j := (LungSpec.Outcome.parse j).isSome
  run args := do pure (LungSpec.Outcome.finishRun ((← calls.get).toList.map (·.id)) args)

/-- The tool that ends a reviewer's run with its typed result (`LungSpec.ReviewTool`, decision 0031): the arguments are a `ReviewWire` review. It ran, and so
ends the run, iff they read (`LungSpec.ReviewTool.reportRun`); an invalid report is refused **by the tool**, with the reason the wire named and the advice to
call again, so the reviewer learns what to correct and the run goes on. So the machine is not asked to refuse a call whose JSON parsed (`valid := true`): the
spec's own answer is the one the model reads. Arguments that are no JSON at all never reach it: the reply's reader stores no handle for them, and the machine
refuses the call as bad arguments (`LungSpec.Reply.callCheck`, `LungSpec.ModelPlan.callCheck_refused`). -/
def reportPort : ToolPort where
  name := LungSpec.ReviewTool.reportName
  schema := LungSpec.ReviewTool.schema
  valid := fun _ => true
  run args := do pure (LungSpec.ReviewTool.reportRun args)

/-- Read back a text that was elided from the context (decision 0004): the whole stored text, un-paged (what the model is shown of a long
one is bounded at admission, not here). Every profile has it: context management is part of the one core. What the arguments say and what
is answered is `LungSpec.ToolPorts`. -/
def recallPort (store : IO.Ref (Array String)) : ToolPort where
  name := "recall"
  schema := LungSpec.ToolPorts.recallSchema
  valid := LungSpec.ToolPorts.recallValid
  run args := do
    let h := LungSpec.ToolPorts.recallArgs args
    pure (LungSpec.ToolPorts.readBack (← store.get) h)

/-- Ports for every function a verb set declares. `tag` prefixes the log line (`chief`, `fleet`). -/
def verbPorts (tag : String) (tools : Json) (call : String → String → IO String) : Array ToolPort :=
  (LungSpec.ToolPorts.declared tools).map fun entry =>
    let name := LungSpec.ToolPorts.schemaName entry
    { name, schema := entry, valid := fun _ => true,
      run := fun args => do
        let msg ← call name args
        IO.eprintln (LungSpec.ToolPorts.verbLog tag name msg)
        pure (true, msg) }

def fleetPorts (fl : Lung.Fleet.Fleet) : Array ToolPort := verbPorts "fleet" Lung.Fleet.tools fl.call
def chiefPorts (ch : Lung.Chief.Chief) : Array ToolPort := verbPorts "chief" Lung.Chief.tools ch.call

/-- The members' side of the verifier, and the source of completion messages. -/
def fleetMembers (fl : Lung.Fleet.Fleet) : Lung.Verifier.Members where
  awaitAll := do pure (← fl.awaitAll).toList
  unsettled := do pure ((← fl.unsettled).toList.map LungSpec.Projection.fleetOpenLine)

def chiefMembers (ch : Lung.Chief.Chief) : Lung.Verifier.Members where
  awaitAll := do pure (← ch.awaitAll).toList
  unsettled := do pure ((← ch.unsettled).toList.map LungSpec.Projection.chiefOpenLine)

/-! ## The conformance suite (the recall port; the python port is covered by the python executor's suite) -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[ports conformance] FAILED: {what}"
    pure c
  let long := String.ofList ((List.range 4500).map fun i => Char.ofNat (0x61 + i % 26))
  let store ← IO.mkRef #["sys", long]
  let r := recallPort store
  ok := (← chk "recall declares its own name and a handle argument" (r.name == "recall" && r.valid (Json.mkObj [("handle", 1)]) && !r.valid (Json.mkObj []))) && ok
  let (ok0, p0) ← r.run "{\"handle\":0}"
  ok := (← chk "a known handle answers its stored text" (ok0 && p0 == "sys")) && ok
  let (ok1, p1) ← r.run "{\"handle\":1}"
  ok := (← chk "a long text is answered whole, not paged" (ok1 && p1 == long && p1.length == 4500)) && ok
  let (okn, pn) ← r.run "{\"handle\":1,\"page\":2}"
  ok := (← chk "a page argument is ignored: the whole text, still" (okn && pn == long)) && ok
  let (oku, pu) ← r.run "{\"handle\":99}"
  ok := (← chk "an unknown handle is refused, naming the handle" (!oku && pu == "[recall: there is no stored text with handle 99]")) && ok
  let ps := verbPorts "t" (Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "v1")])]]) (fun n a => pure s!"{n}:{a}")
  ok := (← chk "a verb port takes its name from the schema and passes the arguments through" (ps.size == 1 && ps[0]!.name == "v1" && (← ps[0]!.run "{}") == (true, "v1:{}"))) && ok
  if ok then IO.println "ports conformance: recall answers a stored text whole and refuses an unknown handle; a verb port keeps its name and arguments: ok"; return 0
  else return 1

end Lung.Ports
