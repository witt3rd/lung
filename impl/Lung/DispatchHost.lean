import VbmDispatcher.Pool
import LungSpec.DispatchHostRead
/-! # The dispatcher's "read the host" port: the guard's readings, typed

`VbmDispatcher.Pool.Local` is what the guard `Pool.ready` reads about this host now, and `Pool.ready` is the decision: the ceilings, the floors and the off switch are the host profile's data, applied there. This module
performs only the READING, field for field as `pool/claim`'s guard computes it (one `awk`, one integer division, one `df`), so that the number `ready` sees is the number the shell saw. It decides nothing: which slice is
the pool's slice is the caller's question and arrives here as `Paths.cgroupSlice` (`none`: a manual run outside the slice, nothing to read, both slice figures 0).

Every pure reader below is total: a missing, empty or malformed input is 0, never a guess; no cap, floor or default is added here (`docs/limits.md`).

* `pressureOf`: the `some` line's `avg10` of a `cpu.pressure` file, truncated then times ten (permille of the last 10 s); the `full` line is ignored.
* `permille`: `memory.current * 1000 / memory.max`, integer division; `none` (the word `max`, or a missing file) is 0.
* `memAvailableGb`: `MemAvailable` of a meminfo in KiB divided by 1048576, truncated.
* `dfGb`: the figure of `df --output=avail -BG`'s data line, truncated.

The pure readers (`pressureOf`, `pressureLine`, `permille`, `memAvailableGb`, `dfGb`, `natOf`), `Paths`, `slicePaths`, `procPaths`, `offSwitchParts`, `dfSpawnArgs`, `dfOutputOf`, `dirFileNames`, `hasEntry`, `localOf`, `guardOf`, and `guardFromReadings` live in `LungSpec.DispatchHostRead` with their theorems.

Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchHost
open VbmDispatcher Pool LungSpec.DispatchHostRead

/-- Where the readings come from (defined in `LungSpec.DispatchHostRead.Paths`). -/
abbrev Paths := LungSpec.DispatchHostRead.Paths

-- The pure readers keep their names here (aliases of the spec's, no new definitions), for the callers and suites that open this namespace.
export LungSpec.DispatchHostRead (numericPrefix tenths fields pressureLine pressureOf permille memAvailableGb dfGb natOf)

/-! ## The readings the filesystem holds -/

/-- A directory's entry names: the file's existence IS one of them, so the off switch is the presence of its name and nothing else (no `stat`, no reading of what is in it). `[]` when the directory
cannot be read: a directory that cannot be listed has no file in it as far as this reading goes. -/
def listing (dir : System.FilePath) : IO (List String) :=
  try pure (dirFileNames (← dir.readDir)) catch _ => pure []

/-- A file's whole text, `none` when it is missing or cannot be read (the shell's `2>/dev/null`). -/
def readIf (f : System.FilePath) : IO (Option String) :=
  try pure (some (← IO.FS.readFile f)) catch _ => pure none

/-- `df --output=avail -BG DIR`'s output as the df of this host printed it, `none` when `df` could not be run or refused (a non-zero exit printed an error, not a figure). -/
def dfOut (dir : String) : IO (Option String) :=
  try
    let out ← IO.Process.output (dfSpawnArgs dir)
    pure (dfOutputOf out.exitCode out.stdout)
  catch _ => pure none

/-- THE PORT: this host's own facts as `Pool.ready` reads them. It delegates orchestration to `LungSpec.DispatchHostRead.readLocalM` over `readIf`, `listing`, and `dfOut`. -/
def readLocal (p : Paths) : IO Local :=
  readLocalM readIf (fun d => listing d) dfOut p

end Lung.DispatchHost
