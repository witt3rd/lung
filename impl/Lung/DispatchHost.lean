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

The pure readers (`pressureOf`, `pressureLine`, `permille`, `memAvailableGb`, `dfGb`, `natOf`) and `localOf` and `guardOf`, which turn the files' text into the guard's input, live in `LungSpec.DispatchHostRead` with their theorems.

Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchHost
open VbmDispatcher Pool LungSpec.DispatchHostRead

/-- Where the readings come from. `cgroupSlice` is the pool slice's directory, already decided by the caller (`none` outside it); `offSwitch` is the host profile's off file; `now` is the tick as the caller reads it. -/
structure Paths where
  cgroupSlice : Option String
  meminfo     : String := "/proc/meminfo"
  procPressure : String := "/proc/pressure"   -- the kernel's pressure files for the WHOLE machine: `cpu` and `memory` under it
  offSwitch   : String
  diskDir     : String
  now         : Nat
  /-- The host profile's `claim_reserve_gb` (`none`: absent, the guard is what it was) and the number of this host's run records that are live (`LungSpec.DispatchHostRead.liveCount`, counted by the caller from the run records it already reads to re-attach). -/
  reserveGb   : Option Nat := none
  running     : Nat := 0


-- The pure readers keep their names here (aliases of the spec's, no new definitions), for the callers and suites that open this namespace.
export LungSpec.DispatchHostRead (numericPrefix tenths fields pressureLine pressureOf permille memAvailableGb dfGb natOf)

/-! ## The readings the filesystem holds -/

/-- A directory's entry names: the file's existence IS one of them, so the off switch is the presence of its name and nothing else (no `stat`, no reading of what is in it). `[]` when the directory
cannot be read: a directory that cannot be listed has no file in it as far as this reading goes. -/
def listing (dir : System.FilePath) : IO (List String) :=
  try pure ((← dir.readDir).map (·.fileName)).toList catch _ => pure []

/-- A file's whole text, `none` when it is missing or cannot be read (the shell's `2>/dev/null`). -/
def readIf (f : System.FilePath) : IO (Option String) :=
  try pure (some (← IO.FS.readFile f)) catch _ => pure none

/-- `df --output=avail -BG DIR`'s output as the df of this host printed it, `none` when `df` could not be run or refused (a non-zero exit printed an error, not a figure). -/
def dfOut (dir : String) : IO (Option String) :=
  try
    let out ← IO.Process.output { cmd := "df", args := #["--output=avail", "-BG", dir] }
    pure (if out.exitCode == 0 then some out.stdout else none)
  catch _ => pure none

/-- The file's existence in its directory: its exact name among the directory's entries (the shell's `[ -e FILE ]`; an entry is what exists, symlinks included, as `-e` follows them). -/
def existsIn (dir : String) (file : String) : IO Bool :=
  listing dir |>.map (·.contains file)


/-- THE PORT: this host's own facts as `Pool.ready` reads them. It reads the files and hands their text to `LungSpec.DispatchHostRead.guardOf` (`localOf`, and the reserve of `claim_reserve_gb`), which decides every figure. The slice's files are read only when the caller
named the slice: `none` (a manual run outside it) hands over no slice, and choosing the slice is the caller's decision, not this reader's. -/
def readLocal (p : Paths) : IO Local := do
  let slice ← match p.cgroupSlice with
    | none => pure none
    | some sl =>
      let dir : System.FilePath := sl
      pure (some { cpuPressure := ← readIf (dir / "cpu.pressure"), memoryCurrent := ← readIf (dir / "memory.current"), memoryMax := ← readIf (dir / "memory.max") : SliceText })
  -- the MACHINE's pressure stall (the kernel's PSI for the whole box), which an idle slice cannot feel. A kernel without PSI has no file: `none`, which reads 0.
  let procDir : System.FilePath := p.procPressure
  pure (guardOf { slice, sysCpu := ← readIf (procDir / "cpu"), sysMem := ← readIf (procDir / "memory"), meminfo := ← readIf p.meminfo,
                  dfOut := ← dfOut p.diskDir,
                  off := ← existsIn ((System.FilePath.mk p.offSwitch).parent.getD ".").toString ((System.FilePath.mk p.offSwitch).fileName.getD ""),
                  now := p.now, reserveGb := p.reserveGb, running := p.running })

end Lung.DispatchHost
