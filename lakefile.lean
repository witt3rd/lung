import Lake
open Lake DSL

package lung where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Lung where
  srcDir := "impl"

lean_lib LungSpec where
  srcDir := "spec"

lean_exe skeleton where
  root := `Lung.Skeleton
  srcDir := "impl"

lean_exe «lung-agent» where
  root := `Lung.Main
  srcDir := "impl"
