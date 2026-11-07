import Lake
open System Lake DSL

package lung where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- The pinned library (decision 0015): the verified JSON parser. The rev is the one `scripts/pinned-libs.lock` names; the closure gate counts its code as specified only while the checkout matches the lock. -/
require «vbm-json» from git "https://github.com/witt3rd/vbm-json.git" @ "c0d7830e775a5af5a41886981973faf7b19032e2"

/-- The second pinned library (decision 0015, lane R3): the wire contract of the LLM provider conventions (reply decode, stream fold, usage, finish class, error classes). Its one dependency is `vbm-json`, the same pin as above: no diamond. -/
require «vbm-llm» from git "https://github.com/witt3rd/vbm-llm.git" @ "0614900ac01346b1005c682613cf188b231fc59a"

/-- The third pinned library (decision 0015, slice 3 of the journal migration): the verified journal, a model and an implementation over six OS operations plus SHA-256, proved equal step for step (`impl_step_eq`). Its C shim table is `native/vbm_journal.c`. Imported by `Lung.JnlLib` (the adapter, unwired). -/
require «vbm-journal» from git "https://github.com/witt3rd/vbm-journal.git" @ "059ce826ca88a49e59bd3ac2c2e1c00152c70bed"

/-- The fourth pinned library (decision 0015, the context lane): context reduction under fixed budgets that read no model window (the pointer excerpt, old-block elision, the primary prompt, the typed state, the ephemeral tail). It has no dependency. -/
require «vbm-context» from git "https://github.com/witt3rd/vbm-context.git" @ "47aa8f445a5ad9a110b828d2508f4c731e7b26a4"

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
  -- `-no-pie`: a PIE pays one copy-on-write page fault (and one private 4 kB page per agent) for every page of relocated pointers (.data.rel.ro: 2.6 MB, ~690 of the ~2,020
  -- startup faults, scripts/fgate.sh m5); a fixed-address image has none. Nothing here relies on the image's ASLR: tools run in the jail (docs/trust-boundary.md).
  moreLinkArgs := #["-lssl", "-lcrypto", "-no-pie"]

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

/-- Test-only counting allocator for the footprint gate (scripts/fgate.sh): never linked into a shipped binary. -/
target fgateShimO : FilePath := do
  let pkg ← getRootPackage
  let src ← inputTextFile (pkg.dir / "scripts" / "fgate-shim.c")
  buildO (pkg.buildDir / "scripts" / "fgate-shim.o") src #["-I", (← getLeanIncludeDir).toString]
    #["-std=c2x", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"] "cc"

/-- The per-agent footprint probe (impl/Lung/Footprint.lean): the pure machine under the counting allocator. Imported by nothing; `lung-agent` never reaches it. -/
lean_exe «lung-footprint» where
  root := `Lung.Footprint
  srcDir := "impl"
  moreLinkObjs := #[fgateShimO]
  moreLinkArgs := #["-Wl,--wrap=lean_alloc_small_object_core,--wrap=mi_malloc,--wrap=mi_free"]
