import LungSpec.MeshPlan
/-! # The run's knobs, read once, first

A run started as an instance (`LUNG_INSTANCE`; with `LUNG_POOL`, a commission to that pool and its fresh id) boots from the deployment's mesh (`LUNG_MESH`, else `mesh.json` in lung's home) before
anything else (`LungSpec.Mesh.bootFromConfig`), and its knobs are its profile's: `get` reads the environment first (an explicit override), then the
mesh (`LungSpec.Mesh.pick`). A run that is not an instance reads nothing here: every knob is the environment's, as before. -/
namespace Lung

structure Vars where
  mesh : List (String × String) := []
  plan : Option LungSpec.RoleSetup.Plan := none

def Vars.get (v : Vars) (k : String) : IO (Option String) := do
  pure (LungSpec.Mesh.pick (← IO.getEnv k) (v.mesh.lookup k))

def Vars.load : IO Vars := do
  let some inst ← IO.getEnv "LUNG_INSTANCE" | return {}
  let home := (← IO.getEnv "LUNG_HOME").getD ((← IO.getEnv "HOME").getD "." ++ "/.lung")   -- lung's home, as `Lung.Instances.home` reads it
  let path := LungSpec.Mesh.meshPath (← IO.getEnv "LUNG_MESH") home
  let text ← IO.FS.readFile path
  let env ← LungSpec.RoleSetup.vars.mapM fun k => do pure (k, ← IO.getEnv k)
  match LungSpec.Mesh.bootFromConfig text inst (← IO.getEnv "LUNG_POOL") home env (← IO.currentDir).toString with
  | .ok (b, p) =>
    IO.FS.createDirAll b.stateDir
    pure { mesh := LungSpec.Mesh.varsOf b, plan := some p }
  | .error why => throw (IO.userError s!"mesh {path}: {why}")

end Lung
