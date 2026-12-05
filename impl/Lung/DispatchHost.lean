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

/-- A directory's entry names: delegates to `LungSpec.DispatchHostRead.listingM` over `System.FilePath.readDir`. -/
abbrev listing : System.FilePath → IO (List String) :=
  listingM System.FilePath.readDir

/-- A file's whole text, `none` when missing or unreadable: delegates to `LungSpec.DispatchHostRead.readIfM` over `IO.FS.readFile`. -/
abbrev readIf : System.FilePath → IO (Option String) :=
  readIfM IO.FS.readFile

/-- `df --output=avail -BG DIR`'s output: delegates to `LungSpec.DispatchHostRead.dfOutM` over `IO.Process.output`. -/
abbrev dfOut : String → IO (Option String) :=
  dfOutM IO.Process.output

/-- THE PORT: this host's own facts as `Pool.ready` reads them. It delegates orchestration to `LungSpec.DispatchHostRead.readLocalFromRawM` over `IO.FS.readFile`, `System.FilePath.readDir`, and `IO.Process.output`. -/
abbrev readLocal : Paths → IO Local :=
  readLocalFromRawM IO.FS.readFile System.FilePath.readDir IO.Process.output

end Lung.DispatchHost
