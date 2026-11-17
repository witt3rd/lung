import VbmDispatcher.Pool
/-! # DispatchHostRead: what the dispatcher reads about this host, and what the guard compares it with (decision 0042; roadmap section 3, decision 0047)

`VbmDispatcher.Pool.ready` is the guard: the ceilings, the floors and the off switch are the host profile's numbers (`Pool.Params`), applied there. The host profile itself (every key required, none defaulted, a missing one refused
naming it) is read by `LungSpec.DispatchTickPlan.readProfile`. What `Lung.DispatchHost` still decided in hand-written Lean was the READING: which line of which file is which figure, how a figure is truncated, what an
unreadable file reads as, and how the readings become the guard's `Pool.Local`. That is stated here, as pure functions of the text of the files, and `Lung.DispatchHost` only reads the files and hands their text over.

* **Every reader is total and invents nothing**: a missing, empty or malformed input reads 0, never a guess, and no cap, floor or default is added here (`docs/limits.md`): `pressureLine_empty`, `permille_none`, `permille_zero`,
  `memAvailableGb_empty`, `dfGb_empty`, `natOf_none`.
* `pressureOf` reads the `some` line's `avg10` (ten times, truncated), `pressureLine` either line of any kernel pressure file; `permille` is `current * 1000 / limit` (`permille_value`); `memAvailableGb` and `dfGb` truncate to whole GiB.
* **`localOf` is the one place the readings become the guard's input** (`Pool.Local`): a run outside the pool's slice (`none`) has both slice figures 0 (`localOf_noSlice`), the machine's CPU figure is the `some` line and its memory figure the
  `full` line of the machine's own pressure files (`localOf_sysCpu`, `localOf_sysMem`), and the tick and the off switch are the caller's (`localOf_now`, `localOf_off`).
* **A ceiling is compared with its reading by the spec's own `Pool.ready`, never re-derived**: `verdict` IS `Pool.ready` applied to `localOf`, and a reading at or above its ceiling, a disk or memory floor not met, or the off switch, make it refuse
  (`verdict_off`, `verdict_cpu_ceiling`, `verdict_sysMem_ceiling`, `verdict_disk_floor`); a host with every reading under its ceiling is accepted (witness `verdict_witness`).

Not proved: that the kernel's and `df`'s files have the formats read here (the suite `Lung.DispatchHostCheck` reads fixture files in those formats and this host's real ones). -/
namespace LungSpec.DispatchHostRead
open VbmDispatcher Pool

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

/-- The whole number a cgroup file holds (`memory.current`, `memory.max`), `none` when it is missing, unreadable or not a whole number: the word `max` among them, which is the shell's `max` sentinel and
not a figure. -/
def natOf (text : Option String) : Option Nat := text.bind fun t => t.trimAscii.toString.toNat?

/-! ## From the files' text to the guard's input -/

/-- The text of the files of the pool's slice (`none`: the file is missing or unreadable). -/
structure SliceText where
  cpuPressure   : Option String
  memoryCurrent : Option String
  memoryMax     : Option String

/-- Everything the host's reading hands over: the slice's files (`none` outside the slice), the machine's two pressure files, the meminfo, `df`'s answer (`none`: it could not run), whether the off switch exists, and the tick. -/
structure Raw where
  slice      : Option SliceText
  sysCpu     : Option String
  sysMem     : Option String
  meminfo    : Option String
  dfOut      : Option String
  off        : Bool
  now        : Nat

/-- **The guard's input** from the files' text: the slice's two figures (0 and 0 outside it), the machine's CPU stall (the `some` line) and memory stall (the `full` line), the free memory, the free disk, the off switch and the tick. -/
def localOf (r : Raw) : Local :=
  let (cpuPressure, memUsedPermille) :=
    match r.slice with
    | none => (0, 0)
    | some s => (pressureOf (s.cpuPressure.getD ""), permille ((natOf s.memoryCurrent).getD 0) (natOf s.memoryMax))
  { now := r.now, off := r.off, cpuPressure, memUsedPermille,
    diskFreeGb := dfGb (r.dfOut.getD ""),
    memFreeGb := memAvailableGb (r.meminfo.getD ""),
    sysCpuPressure := pressureLine "some" (r.sysCpu.getD ""),
    sysMemPressure := pressureLine "full" (r.sysMem.getD "") }

/-- **The verdict**: the dispatcher's own guard on the host's readings. The ceilings are the host profile's `Params`; nothing is compared here. -/
def verdict (pr : Params) (me : Quals) (r : Raw) : Bool := Pool.ready pr me (localOf r)

/-! ## What is proved -/

/-- The text of a missing file split into lines is the one empty line. -/
theorem splitOn_empty : "".splitOn "\n" = [""] := by
  unfold String.splitOn; rw [String.splitOnAux]; rfl

/-- The same for the blank (the word splitting of an empty line). -/
theorem splitOn_empty_blank : "".splitOn " " = [""] := by
  unfold String.splitOn; rw [String.splitOnAux]; rfl

/-- A pressure file without the wanted line, or an empty one, reads 0 (an unreadable reading is 0, never a guess). -/
theorem pressureLine_empty (kind : String) : pressureLine kind "" = 0 := by
  simp [pressureLine, fields, splitOn_empty, splitOn_empty_blank]

/-- A limit that is the word `max` (or a missing file) is no limit: 0. -/
theorem permille_none (c : Nat) : permille c none = 0 := rfl

/-- A limit of 0 gives the division no meaning: 0. -/
theorem permille_zero (c : Nat) : permille c (some 0) = 0 := rfl

/-- A real limit: the exact integer division, truncated. -/
theorem permille_value (c m : Nat) (h : 0 < m) : permille c (some m) = c * 1000 / m := by
  cases m with
  | zero => omega
  | succ n => rfl

/-- A missing meminfo reads 0. -/
theorem memAvailableGb_empty : memAvailableGb "" = 0 := by
  simp [memAvailableGb, fields, splitOn_empty, splitOn_empty_blank]

/-- A `df` that printed nothing reads 0. -/
theorem dfGb_empty : dfGb "" = 0 := by
  have : "".endsWith "G" = false := by decide +kernel
  simp [dfGb, fields, splitOn_empty, splitOn_empty_blank, this]

/-- A cgroup file that is missing is no number (never 0). -/
theorem natOf_none : natOf none = none := rfl

/-- Outside the pool's slice both slice figures are 0. -/
theorem localOf_noSlice (r : Raw) (h : r.slice = none) : (localOf r).cpuPressure = 0 ∧ (localOf r).memUsedPermille = 0 := by
  simp [localOf, h]

/-- The machine's CPU figure is the `some` line of its CPU pressure file. -/
theorem localOf_sysCpu (r : Raw) : (localOf r).sysCpuPressure = pressureLine "some" (r.sysCpu.getD "") := rfl

/-- The machine's memory figure is the `full` line of its memory pressure file (not the `some` line). -/
theorem localOf_sysMem (r : Raw) : (localOf r).sysMemPressure = pressureLine "full" (r.sysMem.getD "") := rfl

/-- The tick is the caller's. -/
theorem localOf_now (r : Raw) : (localOf r).now = r.now := rfl

/-- The off switch is the caller's reading of the directory. -/
theorem localOf_off (r : Raw) : (localOf r).off = r.off := rfl

/-- An off switch present refuses, whatever the readings and ceilings. -/
theorem verdict_off (pr : Params) (me : Quals) (r : Raw) (h : r.off = true) : verdict pr me r = false := by
  simp [verdict, Pool.ready, localOf, h]

/-- A slice CPU pressure at or above the profile's ceiling refuses. -/
theorem verdict_cpu_ceiling (pr : Params) (me : Quals) (r : Raw) (s : SliceText) (h : r.slice = some s)
    (hc : pr.pressureCeil ≤ pressureOf (s.cpuPressure.getD "")) : verdict pr me r = false := by
  have : ¬ (localOf r).cpuPressure < pr.pressureCeil := by simp [localOf, h]; omega
  simp [verdict, Pool.ready, this]

/-- A machine memory stall at or above the profile's ceiling refuses. -/
theorem verdict_sysMem_ceiling (pr : Params) (me : Quals) (r : Raw) (hc : pr.sysMemCeil ≤ pressureLine "full" (r.sysMem.getD "")) :
    verdict pr me r = false := by
  have : ¬ (localOf r).sysMemPressure < pr.sysMemCeil := by simp [localOf]; omega
  simp [verdict, Pool.ready, this]

/-- A disk reading under the profile's floor refuses. -/
theorem verdict_disk_floor (pr : Params) (me : Quals) (r : Raw) (hc : dfGb (r.dfOut.getD "") < pr.diskFloor) : verdict pr me r = false := by
  have : ¬ pr.diskFloor ≤ (localOf r).diskFreeGb := by simp [localOf]; omega
  simp [verdict, Pool.ready, this]

/-! ### Non-vacuity: concrete readings -/

/-- A host whose files are all unreadable: every figure reads 0, outside any slice. -/
def rawNone : Raw := { slice := none, sysCpu := none, sysMem := none, meminfo := none, dfOut := none, off := false, now := 7 }

/-- Unreadable files read as zeros (and the tick is the caller's): no figure is invented. -/
theorem localOf_rawNone : localOf rawNone = { now := 7, off := false, cpuPressure := 0, memUsedPermille := 0, diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } := by
  simp [localOf, rawNone, pressureLine_empty, memAvailableGb_empty, dfGb_empty]

/-- Witness: a host whose readings are all under strictly positive ceilings, with no floor, is accepted, so `verdict` is not always false (and the theorems above have hypotheses that can hold, in the other direction). -/
theorem verdict_witness : verdict { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 0, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }
    { id := default, labels := [], draining := false } rawNone = true := by
  simp [verdict, Pool.ready, localOf_rawNone]

/-- Witness for the floor theorem: the same host under a floor of 1 GiB of disk is refused. -/
example : verdict { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 1, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }
    { id := default, labels := [], draining := false } rawNone = false :=
  verdict_disk_floor _ _ _ (by simp [rawNone, dfGb_empty])

/-- Witness for the off switch: refused whatever the ceilings. -/
example : verdict { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 0, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }
    { id := default, labels := [], draining := false } { rawNone with off := true } = false :=
  verdict_off _ _ _ rfl

end LungSpec.DispatchHostRead
