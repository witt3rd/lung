import Lake
open System Lake DSL

package lung where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Lung where
  srcDir := "impl"

lean_lib LungSpec where
  srcDir := "spec"
  -- every module under spec/ is built, imported by the umbrella or not: a spec island cannot hide from the build
  globs := #[.andSubmodules `LungSpec]

/-- Trusted C23 substrate (docs/trust-boundary.md): HTTP/1.1 over TLS and durable journal
appends, OpenSSL linked statically from the Lean toolchain. -/
def substrateObj (name : String) : FetchM (Job FilePath) := do
  let pkg ← getRootPackage
  let src ← inputTextFile (pkg.dir / "substrate" / s!"{name}.c")
  buildO (pkg.buildDir / "substrate" / s!"{name}.o") src #["-I", (← getLeanIncludeDir).toString]
    #["-std=c2x", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"] "cc"

target httpO pkg : FilePath := substrateObj "http"
target journalO pkg : FilePath := substrateObj "journal"

extern_lib liblungsubstrate pkg := do
  let a ← httpO.fetch
  let b ← journalO.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "lungsubstrate") #[a, b]

lean_exe skeleton where
  root := `Lung.Skeleton
  srcDir := "impl"

/-- The agent: the interpreter over the proved machine (decision 0007). One binary; a role is a profile (`LUNG_ROLE`). -/
lean_exe «lung-agent» where
  root := `Lung.CoreMain
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto"]

/-- Scale and fleet simulations of the verified actor runtime (not the agent). -/
lean_exe «lung-sim» where
  root := `Lung.Sim
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto"]

/-- The conformance suites of the ports (Tier 1); the agent itself carries no test code. -/
lean_exe «lung-check» where
  root := `Lung.Check
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto"]
