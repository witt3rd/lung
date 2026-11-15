import VbmDispatcher.Pool
/-! # The dispatcher's "read the host" port: the guard's readings, typed

`VbmDispatcher.Pool.Local` is what the guard `Pool.ready` reads about this host now, and `Pool.ready` is the decision: the ceilings, the floors and the off switch are the host profile's data, applied there. This module
performs only the READING, field for field as `pool/claim`'s guard computes it (one `awk`, one integer division, one `df`), so that the number `ready` sees is the number the shell saw. It decides nothing: which slice is
the pool's slice is the caller's question and arrives here as `Paths.cgroupSlice` (`none`: a manual run outside the slice, nothing to read, both slice figures 0).

Every pure reader below is total: a missing, empty or malformed input is 0, never a guess; no cap, floor or default is added here (`docs/limits.md`).

* `pressureOf`: the `some` line's `avg10` of a `cpu.pressure` file, truncated then times ten (permille of the last 10 s); the `full` line is ignored.
* `permille`: `memory.current * 1000 / memory.max`, integer division; `none` (the word `max`, or a missing file) is 0.
* `memAvailableGb`: `MemAvailable` of a meminfo in KiB divided by 1048576, truncated.
* `dfGb`: the figure of `df --output=avail -BG`'s data line, truncated.

Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchHost
open VbmDispatcher Pool

/-- Where the readings come from. `cgroupSlice` is the pool slice's directory, already decided by the caller (`none` outside it); `offSwitch` is the host profile's off file; `now` is the tick as the caller reads it. -/
structure Paths where
  cgroupSlice : Option String
  meminfo     : String := "/proc/meminfo"
  procPressure : String := "/proc/pressure"   -- the kernel's pressure files for the WHOLE machine: `cpu` and `memory` under it
  offSwitch   : String
  diskDir     : String
  now         : Nat

/-! ## The pure readers (one per shell reading) -/

/-- The digits of `s` up to its first character that is neither a digit nor a dot, and after that character. -/
def numericPrefix (s : String) : List Char := s.trimAscii.toString.toList.takeWhile fun c => c == '.' || ('0' ≤ c ∧ c ≤ '9')

/-- Ten times the first number of `s`, read exactly as the shell's `printf "%d" (s * 10)` reads it: the digits of its integer part, then the first digit after the dot, then nothing (so `25.50` is 255 and
`25.55` is 255: truncation, never rounding). A number with no digits left of the dot, no dot, or one with nothing either side of the dot is malformed and reads `none`: the caller turns a malformed figure
into 0, never into a guess. The integer part has no bound here (this reader adds no cap). -/
def tenths (s : String) : Option Nat :=
  let part := numericPrefix s
  let whole := part.takeWhile (· != '.')
  let frac := (part.dropWhile (· != '.')).drop 1
  if whole.isEmpty ∨ frac.isEmpty then none
  else some (whole.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0 * 10 + (frac.headD '0').toNat - '0'.toNat)

/-- The non-empty space-separated fields of a line (the shell's word splitting under `LC_ALL=C`). -/
def fields (l : String) : List String := (l.splitOn " ").filter (· != "")

/-- The slice's CPU pressure in permille: ten times the `avg10` of the line whose first field is `some`, read by `tenths` (the shell: `awk '$1=="some"{sub("avg10=","",$2); printf "%d", $2*10}'`).
Every other line is ignored, the `full` line among them (it is another figure: the tasks that ALL waited). A file that is missing, empty, holds no `some` line or whose `avg10` is malformed reads 0:
an unreadable reading is 0, never a guess. -/
def pressureLine (kind : String) (text : String) : Nat :=
  let line := (text.splitOn "\n").find? fun l => (fields l)[0]? == some kind
  match line.bind (fun l => (fields l)[1]?) with
  | none => 0
  | some key =>
    if key.startsWith "avg10=" then (tenths ((key.drop 6).toString)).getD 0 else 0

/-- The slice's `cpu.pressure` figure: the `some` line (see `pressureLine`, which reads either line of any kernel pressure file, the machine's `/proc/pressure/cpu` and `/proc/pressure/memory` included). -/
def pressureOf (text : String) : Nat := pressureLine "some" text

/-- `memory.current` in permille of `memory.max`, integer division, exactly the shell's `mcur * 1000 / mmax` (truncated: 1234 of 5000 is 246). `none` for the limit (the word `max`, or a missing file) is 0:
the slice has no limit to be measured against, and a limit of 0 gives the division no meaning, so it is 0 too (the shell's `cat ... || echo 0` would fail there, and 0 is the reading that adds no ceiling of
this module's own). -/
def permille (current : Nat) (limit : Option Nat) : Nat :=
  match limit with
  | none => 0
  | some 0 => 0
  | some m => current * 1000 / m

/-- `MemAvailable` of a meminfo (in KiB) in GiB, truncated (the shell: `awk '/MemAvailable/{print int($2/1048576)}'`): matched on the line whose FIRST field is `MemAvailable:` alone, never on an infix (a line whose
first word is `MemTotal` does not answer it). A file without that line, or with a malformed figure, reads 0. -/
def memAvailableGb (text : String) : Nat :=
  let line := (text.splitOn "\n").find? fun l => (fields l)[0]? == some "MemAvailable:"
  match line.bind (fun l => (fields l)[1]?) with
  | none => 0
  | some kib => (String.toNat? kib).getD 0 / 1048576

/-- `df --output=avail -BG DIR`'s answer in GiB: the figure of the answer's one data line (`NNN G`, right-aligned by `df`, so a line's fields are read whatever blanks precede them), truncated to the
figure's digits (the shell: `tail -1 | tr -dc 0-9`). `df`'s format is its own grammar (a header line, then the data); a line whose last field is not the byte-size `G` is not the data. An answer with no data
line reads 0, and so does a malformed figure or a `df` that could not run: a disk reading that cannot be understood is 0, which no host profile's floor accepts. -/
def dfGb (out : String) : Nat :=
  let figure (l : String) : Option Nat :=
    let fs := fields l
    let joined := fs.foldr (fun x acc => x ++ acc) ""
    let glued := (joined.dropEnd 1).toString
    if joined.endsWith "G" then String.toNat? glued else none
  (((out.splitOn "\n").map figure).filterMap id).getLast?.getD 0

/-! ## The readings the filesystem holds -/

/-- A directory's entry names: the file's existence IS one of them, so the off switch is the presence of its name and nothing else (no `stat`, no reading of what is in it). `[]` when the directory
cannot be read: a directory that cannot be listed has no file in it as far as this reading goes. -/
def listing (dir : System.FilePath) : IO (List String) :=
  try pure ((← dir.readDir).map (·.fileName)).toList catch _ => pure []

/-- A file's whole text, `none` when it is missing or cannot be read (the shell's `2>/dev/null`). -/
def readIf (f : System.FilePath) : IO (Option String) :=
  try pure (some (← IO.FS.readFile f)) catch _ => pure none

/-- The whole number a cgroup file holds (`memory.current`, `memory.max`), `none` when it is missing, unreadable or not a whole number: the word `max` among them, which is the shell's `max` sentinel and
not a figure. -/
def natOf (text : Option String) : Option Nat := text.bind fun t => t.trimAscii.toString.toNat?

/-- `df --output=avail -BG DIR`'s output as the df of this host printed it, `none` when `df` could not be run or refused (a non-zero exit printed an error, not a figure). -/
def dfOut (dir : String) : IO (Option String) :=
  try
    let out ← IO.Process.output { cmd := "df", args := #["--output=avail", "-BG", dir] }
    pure (if out.exitCode == 0 then some out.stdout else none)
  catch _ => pure none

/-- The file's existence in its directory: its exact name among the directory's entries (the shell's `[ -e FILE ]`; an entry is what exists, symlinks included, as `-e` follows them). -/
def existsIn (dir : String) (file : String) : IO Bool :=
  listing dir |>.map (·.contains file)

/-- THE PORT: this host's own facts as `Pool.ready` reads them, each field exactly as `pool/claim`'s guard computes it. The slice's two figures are read only when the caller named the slice: `none`
(a manual run outside it) is 0 and 0, and choosing the slice is the caller's decision, not this reader's. -/
def readLocal (p : Paths) : IO Local := do
  let (cpuPressure, memUsedPermille) ←
    match p.cgroupSlice with
    | none => pure (0, 0)
    | some sl =>
      let dir : System.FilePath := sl
      pure (pressureOf ((← readIf (dir / "cpu.pressure")).getD ""),
            permille ((natOf (← readIf (dir / "memory.current"))).getD 0) (natOf (← readIf (dir / "memory.max"))))
  -- the MACHINE's pressure stall (the kernel's PSI for the whole box), which an idle slice cannot feel: some task waited for a CPU, and every non-idle task stalled on memory. A kernel without PSI has no file: 0, as every unreadable reading is.
  let procDir : System.FilePath := p.procPressure
  let sysCpuPressure := pressureLine "some" ((← readIf (procDir / "cpu")).getD "")
  let sysMemPressure := pressureLine "full" ((← readIf (procDir / "memory")).getD "")
  pure { now := p.now,
         off := ← existsIn ((System.FilePath.mk p.offSwitch).parent.getD ".").toString ((System.FilePath.mk p.offSwitch).fileName.getD ""),
         cpuPressure, memUsedPermille,
         diskFreeGb := dfGb ((← dfOut p.diskDir).getD ""),
         memFreeGb := memAvailableGb ((← readIf p.meminfo).getD ""),
         sysCpuPressure, sysMemPressure }

end Lung.DispatchHost
