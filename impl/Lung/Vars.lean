import LungSpec.MeshPlan
/-! # The run's knobs, read once, first

Thin IO wrapper over `LungSpec.Mesh.getVarM` and `LungSpec.Mesh.loadVarsM`. -/
namespace Lung

abbrev Vars := LungSpec.Mesh.LoadedVars

def Vars.get (v : Vars) (k : String) : IO (Option String) :=
  LungSpec.Mesh.getVarM (fun x => (IO.getEnv x : IO (Option String))) v.mesh k

def Vars.load : IO Vars :=
  LungSpec.Mesh.loadVarsM
    (fun x => (IO.getEnv x : IO (Option String)))
    (fun p => IO.FS.readFile p)
    (do pure (← IO.currentDir).toString)
    (fun d => IO.FS.createDirAll d)
    (fun why => throw (IO.userError why))

end Lung
