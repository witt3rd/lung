import Lean.Data.Json
import Lung.Native
import Lung.Python
import Lung.Fleet
import Lung.Chief
import Lung.Verifier
import LungSpec.ToolPorts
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
def pythonPort (sb : Lung.Py.Sandbox) (excerpt : String → IO String) (stop : IO.Ref (Option LungSpec.Outcome.Outcome)) : ToolPort where
  name := "python"
  schema := LungSpec.ToolPorts.firstDeclared Lung.Native.tools
  valid := LungSpec.ToolPorts.pyValid
  run args := do
    let r ← sb.strike (LungSpec.ToolPorts.pyCode args)
    -- the first write the jail refuses, read from the strike's STRUCTURE (its uncaught exception, a failed command's output), never from text that quotes the words: the spec's report ends the run (`Interp.drive`)
    for m in LungSpec.PyStrike.Reply.writeStop (sb.cfg.protect.toList.map (·.toString)) sb.cfg.workdir.toString r do
      stop.modify (·.or (some m))
    let msg ← excerpt r.render
    pure (r.ok, msg)

/-- The tool that ends a run with its typed outcome (`LungSpec.Outcome`): the arguments are the outcome; it ran, and so ends the run, iff they read and cite only calls the run made (`LungSpec.Outcome.finishRun`). -/
def finishPort (calls : IO.Ref (Array Lung.Native.Call)) : ToolPort where
  name := LungSpec.Outcome.finishName
  schema := LungSpec.Outcome.schema
  valid j := (LungSpec.Outcome.parse j).isSome
  run args := do pure (LungSpec.Outcome.finishRun ((← calls.get).toList.map (·.id)) args)

/-- Read back a text that was elided from the context (decision 0004): a page of 2000 characters, with the page count. Every profile
has it: context management is part of the one core. What the arguments say and what is answered is `LungSpec.ToolPorts`. -/
def recallPort (store : IO.Ref (Array String)) : ToolPort where
  name := "recall"
  schema := LungSpec.ToolPorts.recallSchema
  valid := LungSpec.ToolPorts.recallValid
  run args := do
    let (h, pg) := LungSpec.ToolPorts.recallArgs args
    pure (LungSpec.ToolPorts.readBack (← store.get) h pg)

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
  let store ← IO.mkRef #["sys", String.ofList (List.replicate 4500 'a')]
  let r := recallPort store
  ok := (← chk "recall declares its own name and a handle argument" (r.name == "recall" && r.valid (Json.mkObj [("handle", 1)]) && !r.valid (Json.mkObj []))) && ok
  let (ok0, p0) ← r.run "{\"handle\":1}"
  ok := (← chk "page 0 is the first 2000 characters, with the page count" (ok0 && p0.contains "page 1 of 3" && p0.length < 2100)) && ok
  let (ok2, p2) ← r.run "{\"handle\":1,\"page\":2}"
  ok := (← chk "the last page is the rest" (ok2 && p2.contains "page 3 of 3")) && ok
  let (okp, _) ← r.run "{\"handle\":1,\"page\":3}"
  ok := (← chk "a page past the end is refused" (!okp)) && ok
  let (oku, _) ← r.run "{\"handle\":99}"
  ok := (← chk "an unknown handle is refused" (!oku)) && ok
  let ps := verbPorts "t" (Json.arr #[Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", "v1")])]]) (fun n a => pure s!"{n}:{a}")
  ok := (← chk "a verb port takes its name from the schema and passes the arguments through" (ps.size == 1 && ps[0]!.name == "v1" && (← ps[0]!.run "{}") == (true, "v1:{}"))) && ok
  if ok then IO.println "ports conformance: recall pages a stored text and refuses a bad handle or page; a verb port keeps its name and arguments: ok"; return 0
  else return 1

end Lung.Ports
