import LeanJson.Compat
import Lung.Native
import Lung.Python
import Lung.Verifier
import LungSpec.ToolPorts
/-! # Tool ports (decision 0007 section 11): what a profile's tools are

A tool is a port: a name, the schema the model sees, a cheap check that the arguments fit, and a runner.
All orchestration lives in `LungSpec.ToolPorts`; this module is a thin IO binding. -/
open LeanJson.Compat

namespace Lung.Ports

abbrev ToolPort := LungSpec.ToolPorts.ToolPortM IO

def schemaName (entry : Json) : String := LungSpec.ToolPorts.schemaName entry

/-- The one native tool of a coder: Python in the jail. -/
def pythonPort (sb : Lung.Py.Sandbox) (stop : IO.Ref (Option VbmWork.Outcome)) : ToolPort :=
  LungSpec.ToolPorts.pythonPortM
    (LungSpec.ToolPorts.firstDeclared Lung.Native.tools)
    sb.strike
    (sb.cfg.protect.toList.map (·.toString))
    sb.cfg.workdir.toString
    (fun m => stop.modify (·.or (some m)))

/-- The tool that ends a run with its typed outcome (`LungSpec.Outcome`). -/
def finishPort (calls : IO.Ref (Array Lung.Native.Call)) : ToolPort :=
  LungSpec.ToolPorts.finishPortM (do pure ((← calls.get).toList.map (·.id)))

/-- The tool that ends a reviewer's run with its typed result (`LungSpec.ReviewTool`, decision 0031). -/
def reportPort : ToolPort :=
  LungSpec.ToolPorts.reportPortM

/-- Read back a text that was elided from the context (decision 0004). -/
def recallPort (store : IO.Ref (Array String)) : ToolPort :=
  LungSpec.ToolPorts.recallPortM store.get

/-- Harness-mediated read-only Postgres query (`db_query`): runs `psql` on the host (never inside the offline sandbox). -/
def dbQueryPort : ToolPort :=
  LungSpec.ToolPorts.dbQueryPortM
    (IO.getEnv "LUNG_POOL_PSQL")
    (fun cmd args => do
      let out ← IO.Process.output { cmd, args }
      pure { exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr })

end Lung.Ports
