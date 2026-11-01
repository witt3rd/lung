import Lake
open System Lake DSL

package lung where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Lung where
  srcDir := "impl"

lean_lib LungSpec where
  srcDir := "spec"

/-- Trusted C23 substrate (docs/trust-boundary.md): HTTP/1.1 over TLS, OpenSSL linked statically
from the Lean toolchain. -/
target substrate.o pkg : FilePath := do
  let oFile := pkg.buildDir / "substrate" / "http.o"
  let src ← inputTextFile (pkg.dir / "substrate" / "http.c")
  buildO oFile src #["-I", (← getLeanIncludeDir).toString]
    #["-std=c23", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"] "cc"

extern_lib liblungsubstrate pkg := do
  let o ← substrate.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "lungsubstrate") #[o]

lean_exe skeleton where
  root := `Lung.Skeleton
  srcDir := "impl"

lean_exe «lung-agent» where
  root := `Lung.Main
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto"]
