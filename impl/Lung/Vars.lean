import LungSpec.MeshPlan
/-! # The run's knobs, read once, first

Thin `abbrev` over `LungSpec.Mesh.ioGetVar` and `LungSpec.Mesh.ioLoadVars`. -/
namespace Lung

abbrev Vars := LungSpec.Mesh.LoadedVars

abbrev Vars.get : Vars → String → IO (Option String) :=
  LungSpec.Mesh.ioGetVar

abbrev Vars.load : IO Vars :=
  LungSpec.Mesh.ioLoadVars

end Lung
