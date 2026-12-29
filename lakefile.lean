import Lake
open System Lake DSL

package lung where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- The pinned libraries (decision 0015; vbm-land docs/pin.md): each is VENDORED at vendor/NAME at a signed release and locked in .land/pins.lock (tag, commit, tree hash), required by path, never fetched. The closure gate counts a library's code as specified only while the vendored tree matches the lock. The closure is listed flat, so the gate sees every root: vbm-json and vbm-sse share the same SIMD dependency (`land-pin verify` refuses a difference). -/
require «vbm-simd» from "vendor/vbm-simd"

/-- The verified JSON parser. -/
require «vbm-json» from "vendor/vbm-json"

require «vbm-sse» from "vendor/vbm-sse"

/-- Provider wire contracts over the pinned JSON codec and SSE reader. -/
require «vbm-llm» from "vendor/vbm-llm"

/-- The verified journal, a model and an implementation over six OS operations plus SHA-256, proved equal step for step (`impl_step_eq`). Its C shim table is `native/vbm_journal.c`. Imported by `Lung.JnlLib` (the adapter, unwired). -/
require «vbm-journal» from "vendor/vbm-journal"

/-- Context reduction under fixed budgets that read no model window (the pointer excerpt, old-block elision, the primary prompt, the typed state, the ephemeral tail). It has no dependency. -/
require «vbm-context» from "vendor/vbm-context"

/-- The vocabulary of work (decision 0037; vbm-work docs/decisions/0001): the typed outcome's alphabet and the review words. -/
require «vbm-work» from "vendor/vbm-work"

/-- The orchestrator: the task cycle as a pure state machine (decisions 0039, 0040), with its wire and its conformance vectors. -/
require «vbm-orchestrator» from "vendor/vbm-orchestrator"

/-- The work dispatcher (decision 0042; vbm-dispatcher docs/decisions/0001): the pool's guard and chooser with the store's port laws, and the two machines of a host (its tick, a claimed item's run). -/
require «vbm-dispatcher» from "vendor/vbm-dispatcher"

/-- Verified agent memory (decision 0028; vbm-memory docs/decisions/0001): scopes, notes, the append-only bank, recall's eligibility and derived notes, and an instance's attachment. `LungSpec.MemoryPort` is lung's port restated over it. -/
require «vbm-memory» from "vendor/vbm-memory"

target guestPy : FilePath := do
  let pkg ← getRootPackage
  inputTextFile (pkg.dir / "impl" / "Lung" / "guest.py")

@[default_target]
lean_lib Lung where
  srcDir := "impl"
  extraDepTargets := #[`guestPy]

require «land-ledger» from ".land/tool/lean"   -- the landing tool's Lean modules (the ledger vocabulary and the reach walk), a package it ships

lean_lib LungSpec where
  srcDir := "spec"
  -- every module under spec/ is built, imported by the umbrella or not: a spec island cannot hide from the build
  globs := #[.andSubmodules `LungSpec]

/-- Trusted C23 substrate (docs/trust-boundary.md): HTTP/1.1 over TLS, OpenSSL linked statically from the Lean toolchain (the journal's durable I/O and SHA-256 are the pinned library's shim table, `vbm-journal`). -/
def substrateObj (name : String) : FetchM (Job FilePath) := do
  let pkg ← getRootPackage
  let src ← inputTextFile (pkg.dir / "substrate" / s!"{name}.c")
  buildO (pkg.buildDir / "substrate" / s!"{name}.o") src #["-I", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "substrate" / "openssl-4.1").toString]
    #["-std=c2x", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"] "cc"

target httpO : FilePath := substrateObj "http"
target agentExitO : FilePath := substrateObj "agent_exit"

extern_lib liblungsubstrate pkg := do
  let a ← httpO.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "lungsubstrate") #[a]

lean_exe skeleton where
  root := `Lung.Skeleton
  srcDir := "impl"

-- `-s` (strip) on every executable: symbol tables and debug info were 40 of 118 MB of the agent and nothing reads them at run time (docs/trust-boundary.md, "Footprint"). `--gc-sections` is already in leanc's own link line (measured: the .rsp files), so it is not repeated.
/-- The agent: the interpreter over the proved machine (decision 0007). One binary; a role is a profile (`LUNG_ROLE`). -/
lean_exe «lung-agent» where
  root := `Lung.CoreMain
  srcDir := "impl"
  moreLinkObjs := #[agentExitO]
  -- `-no-pie`: a PIE pays one copy-on-write page fault (and one private 4 kB page per agent) for every page of relocated pointers (.data.rel.ro: 2.6 MB, ~690 of the ~2,020
  -- startup faults, scripts/fgate.sh m5); a fixed-address image has none. Nothing here relies on the image's ASLR: tools run in the jail (docs/trust-boundary.md).
  moreLinkArgs := #["-lssl", "-lcrypto", "-no-pie", "-s", "-Wl,--wrap=main"]

/-- The orchestrated worker: one claimed task driven by the orchestrator's machine (decision 0041, group 1). Not test code, not the agent. -/
lean_exe «lung-orchestrate» where
  root := `Lung.OrchestrateExe
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-no-pie", "-s"]

/-- The pool's queue port as a command: the verbs and exit codes of `pool/lung-q`, over `psql`, so `LUNG_Q=lung-queue pool/conformance.sh` runs the store's laws against it. -/
lean_exe «lung-queue» where
  root := `Lung.QueueExe
  srcDir := "impl"
  moreLinkArgs := #["-s"]

/-- The project steward handler in shadow mode: reads plan state & queue snapshot, runs `StewardWakes`/`StewardPlan`, writes proposals & owner report, posts delayed successor `timerWake`, never sends to `pool`. -/
lean_exe «lung-steward» where
  root := `Lung.StewardExe
  srcDir := "impl"
  moreLinkArgs := #["-s"]

/-- The pool's supervised worker as a program: prepare one claimed item, run `lung-orchestrate` on it, write the typed report, keep the evidence, destroy what it made (decision 0043). -/
lean_exe «lung-work» where
  root := `Lung.WorkExe
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-s"]

/-- A pool host's tick as one program: reap dead workers, tick, and run what it claims with `lung-work` (decision 0043 slice 5: replaces `pool/claim --run`). -/
lean_exe «lung-serve» where
  root := `Lung.ServeExe
  srcDir := "impl"
  moreLinkArgs := #["-s"]

/-- The dispatcher: a host's tick (read the host, choose, claim) over the vendored vbm-dispatcher machines; `lung-dispatch tick PROFILE QUEUE LEASE_S` (decision 0042). -/
lean_exe «lung-dispatch» where
  root := `Lung.DispatchExe
  srcDir := "impl"
  moreLinkArgs := #["-s"]

/-- The crew jail's read-only set of a repository, from `LungSpec.JailProtect` (decision 0043); `lung-protected ROOT [REV]`. -/
lean_exe «lung-protected» where
  root := `Lung.ProtectedExe
  srcDir := "impl"
  moreLinkArgs := #["-s"]

/-- How often the judge's shadow would have said `stuck`, and how those tasks ended, over the judge's trail; `lung-judge-report [TRAIL]` (`LungSpec.JudgeReport`). -/
lean_exe «lung-judge-report» where
  root := `Lung.JudgeReportExe
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-s"]

/-- The telemetry spool shipper (`lung-telemetry ship [PROFILE.json] [--once]`): reads a host's spool, keeps a cursor per file, batches and ships to the configured telemetry sink (`LungSpec.TelemetryShip`, `Lung.SinkClickHouse`). -/
lean_exe «lung-telemetry» where
  root := `Lung.TelemetryExe
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-s"]

/-- One-command onboarding, cloud probe, and OpenRouter Broadcast registration (`lung-onboard preflight|apply|deactivate|cloud-probe|broadcast-register`). -/
lean_exe «lung-onboard» where
  root := `Lung.OnboardExe
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-s"]

/-- Scale and fleet simulations of the verified actor runtime (not the agent). -/
lean_exe «lung-sim» where
  root := `Lung.Sim
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-s"]

/-- The conformance suites of the ports (Tier 1); the agent itself carries no test code. -/
lean_exe «lung-check» where
  root := `Lung.Check
  srcDir := "impl"
  moreLinkArgs := #["-lssl", "-lcrypto", "-s"]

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
  moreLinkArgs := #["-Wl,--wrap=lean_alloc_small_object_core,--wrap=mi_malloc,--wrap=mi_free", "-s"]
