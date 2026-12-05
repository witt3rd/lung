import VbmDispatcher.Pool
import LungSpec.Reattach
import Std.Data.String.ToNat
/-! # DispatchHostRead: what the dispatcher reads about this host, and what the guard compares it with (decision 0042; roadmap section 3, decision 0047)

`VbmDispatcher.Pool.ready` is the guard: the ceilings, the floors and the off switch are the host profile's numbers (`Pool.Params`), applied there. The host profile itself (every key required, none defaulted, a missing one refused
naming it) is read by `LungSpec.DispatchTickPlan.readProfile`. What `Lung.DispatchHost` still decided in hand-written Lean was the READING: which line of which file is which figure, how a figure is truncated, what an
unreadable file reads as, and how the readings become the guard's `Pool.Local`. That is stated here, as pure functions of the text of the files, and `Lung.DispatchHost` only reads the files and hands their text over.

* **Every reader is total and invents nothing**: a missing, empty or malformed input reads 0, never a guess, and no cap, floor or default is added here (`docs/limits.md`): `pressureLine_empty`, `permille_none`, `permille_zero`,
  `memAvailableGb_empty`, `dfGb_empty`, `natOf_none`.
* `pressureOf` reads the `some` line's `avg10` (ten times, truncated), `pressureLine` either line of any kernel pressure file; `permille` is `current * 1000 / limit` (`permille_value`); `memAvailableGb` and `dfGb` truncate to whole GiB.
* **`localOf` is the one place the readings become the guard's input** (`Pool.Local`): a run outside the pool's slice (`none`) has both slice figures 0 (`localOf_noSlice`), the machine's CPU figure is the `some` line and its memory figure the
  `full` line of the machine's own pressure files (`localOf_sysCpu`, `localOf_sysMem`), and the tick and the off switch are the caller's (`localOf_now`, `localOf_off`).
* **A ceiling is compared with its reading by the spec's own `Pool.ready`, never re-derived**: `verdict` IS `Pool.ready` applied to `localOf` (and, with the reserve below, to `guardOf`), and a reading at or above its ceiling, a disk or memory floor not met, or the off switch, make it refuse
  (`verdict_off`, `verdict_cpu_ceiling`, `verdict_sysMem_ceiling`, `verdict_disk_floor`); a host with every reading under its ceiling is accepted (witness `verdict_witness`).

* **A claim is admitted only if one more peak fits** (the optional host-profile key `claim_reserve_gb`, `Raw.reserveGb`; absent = today's guard exactly): a validation peaks minutes AFTER it starts, so the slice's current use of three claims admitted in
  the same minute is still empty and they all peak together (systemd-oomd killed a whole loop twice). With a reserve `R` and a limit `L`, `reserveOk` requires `max cur (running * R) + R ≤ L`, `running` being the host's own run records that are not dead
  (`liveCount` of `Reattach.verdict`s). `Pool.ready` is vendored and takes no count, so the refusal reaches it through the guard's own `off` input (`guardOf`); `verdict_eq` says it is `Pool.ready` AND `reserveOk`
  (`verdict_eq`, `guardOf_absent`, `verdict_reserve_absent_unchanged`, `verdict_reserve_monotone`, `verdict_reserve_refuses_overcommit`, `verdict_reserve_admits_when_room`, witnesses `verdict_reserve_witness`, `liveCount_witness`).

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
  /-- The host profile's `claim_reserve_gb`: the memory (GiB) one claim is expected to need at its peak. `none`: the key is absent and the guard is what it was. -/
  reserveGb  : Option Nat := none
  /-- The items this host's own run records show live (`liveCount`). -/
  running    : Nat := 0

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

/-- The bytes in a GiB (the reserve is the profile's number of GiB; the slice's limit and use are bytes). -/
def gib : Nat := 1073741824

/-- One more peak fits: the larger of what the slice uses now and what the running items are promised (`running * reserve`), plus one reserve, is within the limit. -/
def fits (limit cur running reserve : Nat) : Bool := decide (max cur (running * reserve) + reserve ≤ limit)

/-- **The reserve's own condition.** No `claim_reserve_gb`: nothing is required. A slice with no limit (outside the slice, or `max`) has nothing to be measured against, as `permille` reads it: nothing is required either. -/
def reserveOk (r : Raw) : Bool :=
  match r.reserveGb with
  | none => true
  | some g =>
    match r.slice.bind (fun s => natOf s.memoryMax) with
    | none => true
    | some m => fits m ((r.slice.bind (fun s => natOf s.memoryCurrent)).getD 0) r.running (g * gib)

/-- The items live on this host: the run records that are not dead (a worker being made right now is promised memory as much as a running one). -/
def liveCount (vs : List Reattach.Verdict) : Nat := (vs.filter (· != Reattach.Verdict.reap)).length

/-- **The guard's input**: `localOf`, whose `off` is also raised when the reserve is not met (`Pool.ready` is the vendored guard and has no input for a count; its `off` is the one refusal that reads nothing else). -/
def guardOf (r : Raw) : Local := { localOf r with off := (localOf r).off || !reserveOk r }

/-- Where the readings come from. `cgroupSlice` is the pool slice's directory, already decided by the caller (`none` outside it); `offSwitch` is the host profile's off file; `now` is the tick as the caller reads it. -/
structure Paths where
  cgroupSlice : Option String
  meminfo     : String := "/proc/meminfo"
  procPressure : String := "/proc/pressure"   -- the kernel's pressure files for the WHOLE machine: `cpu` and `memory` under it
  offSwitch   : String
  diskDir     : String
  now         : Nat
  /-- The host profile's `claim_reserve_gb` (`none`: absent, the guard is what it was) and the number of this host's run records that are live (`liveCount`, counted by the caller from the run records it already reads to re-attach). -/
  reserveGb   : Option Nat := none
  running     : Nat := 0

/-- The three cgroup files read inside a pool slice directory. -/
structure SlicePaths where
  cpuPressure   : System.FilePath
  memoryCurrent : System.FilePath
  memoryMax     : System.FilePath

/-- Construct the three cgroup file paths under a slice directory `sl`. -/
def slicePaths (sl : String) : SlicePaths :=
  let dir : System.FilePath := sl
  { cpuPressure := dir / "cpu.pressure", memoryCurrent := dir / "memory.current", memoryMax := dir / "memory.max" }

/-- The two kernel PSI files read for the whole machine. -/
structure ProcPaths where
  cpu    : System.FilePath
  memory : System.FilePath

/-- Construct the machine CPU and memory PSI file paths under `procPressure`. -/
def procPaths (procPressure : String) : ProcPaths :=
  let dir : System.FilePath := procPressure
  { cpu := dir / "cpu", memory := dir / "memory" }

/-- Split an off-switch file path into `(parentDir, fileName)` for directory-listing existence checks (`"."` when no parent, `""` when no filename). -/
def offSwitchParts (offSwitch : String) : String × String :=
  let fp := System.FilePath.mk offSwitch
  ((fp.parent.getD ".").toString, fp.fileName.getD "")

/-- `df --output=avail -BG DIR` spawn arguments. -/
def dfSpawnArgs (dir : String) : IO.Process.SpawnArgs :=
  { cmd := "df", args := #["--output=avail", "-BG", dir] }

/-- Interpret `df`'s exit code and stdout: `some stdout` on exit 0, `none` otherwise. -/
def dfOutputOf (exitCode : UInt32) (stdout : String) : Option String :=
  if exitCode == 0 then some stdout else none

/-- Extract the entry file names from a directory listing. -/
def dirFileNames (entries : Array IO.FS.DirEntry) : List String :=
  (entries.map (·.fileName)).toList

/-- Whether `file` is among the directory's entry names. -/
def hasEntry (entries : List String) (file : String) : Bool :=
  entries.contains file

/-- Assemble `Raw` from `Paths` and the I/O readings. -/
def rawOf (p : Paths) (slice : Option SliceText) (sysCpu sysMem meminfo dfOut : Option String) (off : Bool) : Raw :=
  { slice, sysCpu, sysMem, meminfo, dfOut, off, now := p.now, reserveGb := p.reserveGb, running := p.running }

/-- Assemble `Local` (with reserve check) directly from `Paths` and the I/O readings. -/
def guardFromReadings (p : Paths) (slice : Option SliceText) (sysCpu sysMem meminfo dfOut : Option String) (off : Bool) : Local :=
  guardOf (rawOf p slice sysCpu sysMem meminfo dfOut off)

/-- Read the three cgroup files under a pool slice directory `sl` through the file-reading port. -/
def readSliceM {m : Type → Type} [Monad m]
    (readFile : System.FilePath → m (Option String))
    (sl : String) : m SliceText := do
  let sp := slicePaths sl
  let cpuPressure ← readFile sp.cpuPressure
  let memoryCurrent ← readFile sp.memoryCurrent
  let memoryMax ← readFile sp.memoryMax
  pure { cpuPressure, memoryCurrent, memoryMax }

/-- Read a directory's entry names, returning `[]` on error (a directory that cannot be listed has no file in it as far as this reading goes). -/
def listingM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (dir : System.FilePath) : m (List String) :=
  try pure (dirFileNames (← readDir dir)) catch _ => pure []

/-- Read a file's whole text, returning `none` when it is missing or cannot be read. -/
def readIfM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (f : System.FilePath) : m (Option String) :=
  try pure (some (← readFile f)) catch _ => pure none

/-- Run `df --output=avail -BG DIR` and interpret its exit code and stdout, returning `none` on error or non-zero exit. -/
def dfOutM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (dir : String) : m (Option String) :=
  try
    let out ← runProcess (dfSpawnArgs dir)
    pure (dfOutputOf out.exitCode out.stdout)
  catch _ => pure none

/-- Orchestrate all host readings for `Pool.ready` through pure effect ports: optional cgroup slice files,
machine PSI files, `/proc/meminfo`, `df` output, and off-switch directory listing. -/
def readLocalM {m : Type → Type} [Monad m]
    (readFile : System.FilePath → m (Option String))
    (readDirNames : String → m (List String))
    (runDf : String → m (Option String))
    (p : Paths) : m Local := do
  let slice ← p.cgroupSlice.mapM (readSliceM readFile)
  let pp := procPaths p.procPressure
  let (offDir, offFile) := offSwitchParts p.offSwitch
  let sysCpu ← readFile pp.cpu
  let sysMem ← readFile pp.memory
  let meminfo ← readFile p.meminfo
  let dfOut ← runDf p.diskDir
  let entries ← readDirNames offDir
  pure (guardFromReadings p slice sysCpu sysMem meminfo dfOut (hasEntry entries offFile))

/-- Bind raw filesystem/process primitives (`readFile`, `readDir`, `runProcess`) directly to `readLocalM`
without intermediate wrapper lambdas in `impl/`. -/
def readLocalFromRawM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (p : Paths) : m Local :=
  readLocalM (readIfM readFile) (fun d => listingM readDir d) (dfOutM runProcess) p


/-- With no `claim_reserve_gb` the guard's input is `localOf`, field for field. -/
theorem guardOf_absent (r : Raw) (h : r.reserveGb = none) : guardOf r = localOf r := by
  simp [guardOf, reserveOk, h]

/-- **The verdict**: the dispatcher's own guard on the host's readings. The ceilings are the host profile's `Params`; nothing is compared here. -/
def verdict (pr : Params) (me : Quals) (r : Raw) : Bool := Pool.ready pr me (guardOf r)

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

/-- **The verdict is the vendored guard on the readings, and the reserve.** -/
theorem verdict_eq (pr : Params) (me : Quals) (r : Raw) : verdict pr me r = (Pool.ready pr me (localOf r) && reserveOk r) := by
  cases hk : reserveOk r <;> simp [verdict, guardOf, Pool.ready, hk] <;> simp [Bool.and_assoc]

/-- An off switch present refuses, whatever the readings and ceilings. -/
theorem verdict_off (pr : Params) (me : Quals) (r : Raw) (h : r.off = true) : verdict pr me r = false := by
  simp [verdict_eq, Pool.ready, localOf, h]

/-- A slice CPU pressure at or above the profile's ceiling refuses. -/
theorem verdict_cpu_ceiling (pr : Params) (me : Quals) (r : Raw) (s : SliceText) (h : r.slice = some s)
    (hc : pr.pressureCeil ≤ pressureOf (s.cpuPressure.getD "")) : verdict pr me r = false := by
  have : ¬ (localOf r).cpuPressure < pr.pressureCeil := by simp [localOf, h]; omega
  simp [verdict_eq, Pool.ready, this]

/-- A machine memory stall at or above the profile's ceiling refuses. -/
theorem verdict_sysMem_ceiling (pr : Params) (me : Quals) (r : Raw) (hc : pr.sysMemCeil ≤ pressureLine "full" (r.sysMem.getD "")) :
    verdict pr me r = false := by
  have : ¬ (localOf r).sysMemPressure < pr.sysMemCeil := by simp [localOf]; omega
  simp [verdict_eq, Pool.ready, this]

/-- A disk reading under the profile's floor refuses. -/
theorem verdict_disk_floor (pr : Params) (me : Quals) (r : Raw) (hc : dfGb (r.dfOut.getD "") < pr.diskFloor) : verdict pr me r = false := by
  have : ¬ pr.diskFloor ≤ (localOf r).diskFreeGb := by simp [localOf]; omega
  simp [verdict_eq, Pool.ready, this]

/-! ### The reserve (`claim_reserve_gb`) -/

/-- The slice's limit as the files give it (`none`: outside the slice, or the word `max`). -/
def limitOf (r : Raw) : Option Nat := r.slice.bind (fun s => natOf s.memoryMax)

/-- **No `claim_reserve_gb`: the verdict is the old one**, `Pool.ready` on `localOf`, for every input. -/
theorem verdict_reserve_absent_unchanged (pr : Params) (me : Quals) (r : Raw) (h : r.reserveGb = none) :
    verdict pr me r = Pool.ready pr me (localOf r) := by
  simp [verdict_eq, reserveOk, h]

theorem fits_mono (l c n a b : Nat) (hab : a ≤ b) (h : fits l c n b = true) : fits l c n a = true := by
  have : n * a ≤ n * b := Nat.mul_le_mul_left n hab
  simp only [fits, decide_eq_true_eq] at h ⊢
  omega

/-- **A larger reserve never admits what a smaller one refuses.** -/
theorem verdict_reserve_monotone (pr : Params) (me : Quals) (r : Raw) (a b : Nat) (hab : a ≤ b)
    (hb : verdict pr me { r with reserveGb := some b } = true) : verdict pr me { r with reserveGb := some a } = true := by
  have hg : a * gib ≤ b * gib := Nat.mul_le_mul_right gib hab
  rw [verdict_eq, Bool.and_eq_true] at hb ⊢
  refine ⟨hb.1, ?_⟩
  have h2 := hb.2
  simp only [reserveOk] at h2 ⊢
  cases hl : r.slice.bind (fun s => natOf s.memoryMax) with
  | none => simp
  | some m => simp [hl] at h2 ⊢; exact fits_mono _ _ _ _ _ hg h2

/-- **With `running * reserve + reserve` above the limit the verdict never admits**: the promised peaks of the live items and one more do not fit. -/
theorem verdict_reserve_refuses_overcommit (pr : Params) (me : Quals) (r : Raw) (g m : Nat) (hg : r.reserveGb = some g) (hm : limitOf r = some m)
    (hover : m < r.running * (g * gib) + g * gib) : verdict pr me r = false := by
  have hr : reserveOk r = false := by
    simp only [reserveOk, hg, limitOf] at *
    rw [hm]; simp only [fits, decide_eq_false_iff_not]; omega
  simp [verdict_eq, hr]

/-- **An idle slice with room for one reserve admits** (when the guard's other readings do). -/
theorem verdict_reserve_admits_when_room (pr : Params) (me : Quals) (r : Raw) (g m : Nat) (hg : r.reserveGb = some g) (hm : limitOf r = some m)
    (hidle : r.running = 0) (hcur : (r.slice.bind (fun s => natOf s.memoryCurrent)).getD 0 + g * gib ≤ m)
    (hready : Pool.ready pr me (localOf r) = true) : verdict pr me r = true := by
  have hr : reserveOk r = true := by
    simp only [reserveOk, hg, limitOf] at *
    rw [hm]; simp only [fits, decide_eq_true_eq, hidle]; omega
  simp [verdict_eq, hr, hready]

/-! ### Non-vacuity: concrete readings -/

/-- A host whose files are all unreadable: every figure reads 0, outside any slice. -/
def rawNone : Raw := { slice := none, sysCpu := none, sysMem := none, meminfo := none, dfOut := none, off := false, now := 7 }

/-- Unreadable files read as zeros (and the tick is the caller's): no figure is invented. -/
theorem localOf_rawNone : localOf rawNone = { now := 7, off := false, cpuPressure := 0, memUsedPermille := 0, diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } := by
  simp [localOf, rawNone, pressureLine_empty, memAvailableGb_empty, dfGb_empty]

/-- Witness: a host whose readings are all under strictly positive ceilings, with no floor, is accepted, so `verdict` is not always false (and the theorems above have hypotheses that can hold, in the other direction). -/
theorem verdict_witness : verdict { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 0, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }
    { id := default, labels := [], draining := false } rawNone = true := by
  have hr : reserveOk rawNone = true := rfl
  simp [verdict_eq, Pool.ready, localOf_rawNone, hr]

/-- A figure with no blank at either end reads as the number it spells (for the fixture's figures: the reader's `trimAscii` leaves it alone). -/
theorem natOf_lit (str : String) (n : Nat) (hs : toString n = str) (h1 : str.startsWith Char.isWhitespace = false) (h2 : str.endsWith Char.isWhitespace = false) :
    natOf (some str) = some n := by
  have a : str.toSlice.trimAsciiStart = str.toSlice := by
    unfold String.Slice.trimAsciiStart; exact String.Slice.dropWhile_eq_self (by simpa using h1)
  have b : str.toSlice.trimAsciiEnd = str.toSlice := by
    unfold String.Slice.trimAsciiEnd; exact String.Slice.dropEndWhile_eq_self (by simpa using h2)
  have c : str.trimAscii.toString = str := by simp [String.trimAscii, String.Slice.trimAscii, a, b]
  simp only [natOf, Option.bind_some, c]
  rw [← hs]; exact Nat.toNat?_repr n

/-- The fixture's limit, 6 GiB. -/
theorem natOf_six : natOf (some "6442450944") = some 6442450944 :=
  natOf_lit _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The fixture's use, nothing. -/
theorem natOf_zero : natOf (some "0") = some 0 :=
  natOf_lit _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A slice of 6 GiB with nothing in use, under the ceilings of `verdict_witness`. -/
def rawSlice (running : Nat) (reserve : Option Nat) : Raw :=
  { rawNone with slice := some { cpuPressure := none, memoryCurrent := some "0", memoryMax := some "6442450944" }, reserveGb := reserve, running }

/-- The ceilings of `verdict_witness`. -/
def prWit : Params := { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 0, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }

theorem limitOf_slice (running : Nat) (reserve : Option Nat) : limitOf (rawSlice running reserve) = some 6442450944 := by
  simp [limitOf, rawSlice, natOf_six]

theorem current_slice (running : Nat) (reserve : Option Nat) : ((rawSlice running reserve).slice.bind (fun s => natOf s.memoryCurrent)).getD 0 = 0 := by
  simp [rawSlice, natOf_zero]

/-- The reserve's condition on the fixture slice, by the number running and the reserve in GiB. -/
theorem reserveOk_slice (running g : Nat) : reserveOk (rawSlice running (some g)) = decide (running * (g * gib) + g * gib ≤ 6442450944) := by
  have h : max 0 (running * (g * gib)) = running * (g * gib) := by omega
  simp [reserveOk, rawSlice, natOf_six, natOf_zero, fits, h]

/-- The guard's other readings accept the fixture slice (so that the verdict is the reserve's alone). -/
theorem ready_slice (running : Nat) (reserve : Option Nat) : Pool.ready prWit { id := default, labels := [], draining := false } (localOf (rawSlice running reserve)) = true := by
  have : localOf (rawSlice running reserve) = { now := 7, off := false, cpuPressure := 0, memUsedPermille := 0, diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } := by
    simp [localOf, rawSlice, rawNone, pressureLine_empty, memAvailableGb_empty, dfGb_empty, pressureOf, natOf_six, natOf_zero, permille]
  simp [this, Pool.ready, prWit]

/-- The witnesses of the four theorems: a reserve of 5 GiB on a 6 GiB slice is refused with one item running, admitted when idle, and with no key admitted with one running; a reserve of 7 GiB is refused even idle; 3 GiB admits with one running (2 * 3 ≤ 6). -/
theorem verdict_reserve_witness :
    verdict prWit { id := default, labels := [], draining := false } (rawSlice 1 (some 5)) = false ∧
    verdict prWit { id := default, labels := [], draining := false } (rawSlice 0 (some 5)) = true ∧
    verdict prWit { id := default, labels := [], draining := false } (rawSlice 1 none) = true ∧
    verdict prWit { id := default, labels := [], draining := false } (rawSlice 0 (some 7)) = false ∧
    verdict prWit { id := default, labels := [], draining := false } (rawSlice 1 (some 3)) = true := by
  simp only [verdict_eq, ready_slice, Bool.true_and, reserveOk_slice, gib]
  decide +kernel

/-- Witnesses for the hypotheses of the theorems that have them. -/
example : limitOf (rawSlice 1 (some 5)) = some 6442450944 ∧ 6442450944 < (rawSlice 1 (some 5)).running * (5 * gib) + 5 * gib := ⟨limitOf_slice _ _, by decide +kernel⟩
example : limitOf (rawSlice 0 (some 5)) = some 6442450944 ∧ ((rawSlice 0 (some 5)).slice.bind (fun s => natOf s.memoryCurrent)).getD 0 + 5 * gib ≤ 6442450944 := ⟨limitOf_slice _ _, by rw [current_slice]; decide +kernel⟩
example : verdict prWit { id := default, labels := [], draining := false } (rawSlice 1 none) = Pool.ready prWit { id := default, labels := [], draining := false } (localOf (rawSlice 1 none)) :=
  verdict_reserve_absent_unchanged _ _ _ rfl
example : (rawSlice 1 (some 5)).reserveGb = some 5 ∧ (rawSlice 1 none).reserveGb = none := ⟨rfl, rfl⟩
example : verdict prWit { id := default, labels := [], draining := false } (rawSlice 1 (some 3)) = true → verdict prWit { id := default, labels := [], draining := false } (rawSlice 1 (some 2)) = true :=
  fun h => verdict_reserve_monotone _ _ (rawSlice 1 none) 2 3 (by decide) h

/-- A record that is not dead is live; a reaped one is not (`running` counts the first). -/
theorem liveCount_witness : liveCount [Reattach.Verdict.skip, Reattach.Verdict.leave, Reattach.Verdict.reap] = 2 ∧ liveCount [] = 0 := by decide

/-- Witness for the floor theorem: the same host under a floor of 1 GiB of disk is refused. -/
example : verdict { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 1, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }
    { id := default, labels := [], draining := false } rawNone = false :=
  verdict_disk_floor _ _ _ (by simp [rawNone, dfGb_empty])

/-- Witness for the off switch: refused whatever the ceilings. -/
example : verdict { quantum := 1, patience := 1, pressureCeil := 1, memCeil := 1, diskFloor := 0, memFloor := 0, sysCpuCeil := 1, sysMemCeil := 1 }
    { id := default, labels := [], draining := false } { rawNone with off := true } = false :=
  verdict_off _ _ _ rfl


/-- An empty string has an empty numeric prefix. -/
theorem numericPrefix_empty : numericPrefix "" = [] := by
  have a : "".toSlice.trimAsciiStart = "".toSlice := by
    unfold String.Slice.trimAsciiStart; exact String.Slice.dropWhile_eq_self (by decide)
  have b : "".toSlice.trimAsciiEnd = "".toSlice := by
    unfold String.Slice.trimAsciiEnd; exact String.Slice.dropEndWhile_eq_self (by decide)
  have h : "".trimAscii.copy = "" := by
    simp [String.trimAscii, String.Slice.trimAscii, a, b]
  simp [numericPrefix, h]

/-- The three cgroup paths under `sl` end with `cpu.pressure`, `memory.current`, and `memory.max`. -/
theorem slicePaths_names (sl : String) :
    (slicePaths sl).cpuPressure = System.FilePath.mk sl / "cpu.pressure" ∧
    (slicePaths sl).memoryCurrent = System.FilePath.mk sl / "memory.current" ∧
    (slicePaths sl).memoryMax = System.FilePath.mk sl / "memory.max" :=
  ⟨rfl, rfl, rfl⟩

/-- The two machine PSI paths under `d` end with `cpu` and `memory`. -/
theorem procPaths_names (d : String) :
    (procPaths d).cpu = System.FilePath.mk d / "cpu" ∧
    (procPaths d).memory = System.FilePath.mk d / "memory" :=
  ⟨rfl, rfl⟩

/-- `dfSpawnArgs` runs `df` with `--output=avail -BG DIR`. -/
theorem dfSpawnArgs_cmd (dir : String) :
    (dfSpawnArgs dir).cmd = "df" ∧ (dfSpawnArgs dir).args = #["--output=avail", "-BG", dir] :=
  ⟨rfl, rfl⟩

/-- `dfOutputOf` returns `some out` on exit 0. -/
theorem dfOutputOf_zero (out : String) : dfOutputOf 0 out = some out := rfl

/-- `dfOutputOf` returns `none` on any non-zero exit code. -/
theorem dfOutputOf_nonzero (c : UInt32) (out : String) (h : c ≠ 0) : dfOutputOf c out = none := by
  simp [dfOutputOf, h]

/-- An empty directory listing contains no file. -/
theorem hasEntry_nil (file : String) : hasEntry [] file = false := rfl

/-- `rawOf` preserves `Paths`'s `now`, `reserveGb`, `running`, and `off`. -/
theorem rawOf_fields (p : Paths) (slice : Option SliceText) (sysCpu sysMem meminfo dfOut : Option String) (off : Bool) :
    (rawOf p slice sysCpu sysMem meminfo dfOut off).now = p.now ∧
    (rawOf p slice sysCpu sysMem meminfo dfOut off).reserveGb = p.reserveGb ∧
    (rawOf p slice sysCpu sysMem meminfo dfOut off).running = p.running ∧
    (rawOf p slice sysCpu sysMem meminfo dfOut off).off = off :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `guardFromReadings` is `guardOf` on `rawOf`. -/
theorem guardFromReadings_eq (p : Paths) (slice : Option SliceText) (sysCpu sysMem meminfo dfOut : Option String) (off : Bool) :
    guardFromReadings p slice sysCpu sysMem meminfo dfOut off = guardOf (rawOf p slice sysCpu sysMem meminfo dfOut off) :=
  rfl

/-- Concrete witnesses for path splitting, `dfOutputOf`, `hasEntry`, and `guardFromReadings`. -/
theorem offSwitchParts_eq (s : String) :
    offSwitchParts s = (((System.FilePath.mk s).parent.getD ".").toString, (System.FilePath.mk s).fileName.getD "") :=
  rfl

example : (offSwitchParts "/var/run/pool.off").2 = ((System.FilePath.mk "/var/run/pool.off").fileName.getD "") := rfl
example : dfOutputOf 1 "err" = none := dfOutputOf_nonzero 1 "err" (by decide)
example : hasEntry ["a", "pool.off"] "pool.off" = true ∧ hasEntry ["a"] "pool.off" = false := by decide
example : guardFromReadings { cgroupSlice := none, offSwitch := "off", diskDir := ".", now := 7 } none none none none none false =
    localOf rawNone := rfl

/-- With a constant file reader, `readSliceM` returns that value for all three cgroup files. -/
theorem readSliceM_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (v : Option String) (sl : String) :
    readSliceM (m := m) (fun _ => pure v) sl = pure { cpuPressure := v, memoryCurrent := v, memoryMax := v } := by
  simp [readSliceM]

/-- Outside the pool's slice (`cgroupSlice = none`), `readLocalM` skips slice reading and passes `none` to `guardFromReadings`. -/
theorem readLocalM_noSlice {m : Type → Type} [Monad m] [LawfulMonad m]
    (readFile : System.FilePath → m (Option String))
    (readDirNames : String → m (List String))
    (runDf : String → m (Option String))
    (p : Paths) (h : p.cgroupSlice = none) :
    readLocalM readFile readDirNames runDf p = (do
      let pp := procPaths p.procPressure
      let (offDir, offFile) := offSwitchParts p.offSwitch
      let sysCpu ← readFile pp.cpu
      let sysMem ← readFile pp.memory
      let meminfo ← readFile p.meminfo
      let dfOut ← runDf p.diskDir
      let entries ← readDirNames offDir
      pure (guardFromReadings p none sysCpu sysMem meminfo dfOut (hasEntry entries offFile))) := by
  simp [readLocalM, h]

/-- When every file, `df`, and directory listing is unreadable (and no `claim_reserve_gb`), `readLocalM` produces all-zero readings with `off = false` and `now = p.now`, whether inside or outside a slice. -/
theorem readLocalM_unreadable {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : Paths) (hres : p.reserveGb = none) :
    readLocalM (m := m) (fun _ => pure none) (fun _ => pure []) (fun _ => pure none) p =
      pure { now := p.now, off := false, cpuPressure := 0, memUsedPermille := 0,
             diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } := by
  cases hs : p.cgroupSlice with
  | none =>
    simp [readLocalM, hs, hasEntry_nil, guardFromReadings, guardOf_absent, rawOf, hres,
      localOf, pressureLine_empty, memAvailableGb_empty, dfGb_empty]
  | some sl =>
    simp [readLocalM, hs, readSliceM_const, hasEntry_nil, guardFromReadings, guardOf_absent, rawOf, hres,
      localOf, pressureOf, pressureLine_empty, memAvailableGb_empty, dfGb_empty, natOf_none, permille_none]

/-- When the off-switch filename is present in the directory listing (and all other inputs are unreadable), `readLocalM` returns `off = true`. -/
theorem readLocalM_off_present {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : Paths) (h : p.cgroupSlice = none) :
    readLocalM (m := m) (fun _ => pure none) (fun _ => pure [(offSwitchParts p.offSwitch).2]) (fun _ => pure none) p =
      pure (guardFromReadings p none none none none none true) := by
  have hhas : hasEntry [(offSwitchParts p.offSwitch).2] (offSwitchParts p.offSwitch).2 = true := by
    simp [hasEntry]
  simp [readLocalM, h, hhas]

/-- Concrete witness for `readLocalM` under `Id` with all-unreadable inputs. -/
example : readLocalM (m := Id) (fun _ => none) (fun _ => []) (fun _ => none)
    { cgroupSlice := none, offSwitch := "/var/run/pool.off", diskDir := ".", now := 7 } =
    { now := 7, off := false, cpuPressure := 0, memUsedPermille := 0,
      diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } := by
  exact readLocalM_unreadable (m := Id) { cgroupSlice := none, offSwitch := "/var/run/pool.off", diskDir := ".", now := 7 } rfl

/-- `listingM` returns `dirFileNames entries` when `readDir` succeeds under `Except`. -/
theorem listingM_ok {ε : Type} (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (dir : System.FilePath) (entries : Array IO.FS.DirEntry) (h : readDir dir = .ok entries) :
    listingM readDir dir = .ok (dirFileNames entries) := by
  simp [listingM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `listingM` returns `[]` when `readDir` throws under `Except`. -/
theorem listingM_err {ε : Type} (readDir : System.FilePath → Except ε (Array IO.FS.DirEntry))
    (dir : System.FilePath) (e : ε) (h : readDir dir = .error e) :
    listingM readDir dir = .ok [] := by
  simp [listingM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `readIfM` returns `some s` when `readFile` succeeds under `Except`. -/
theorem readIfM_ok {ε : Type} (readFile : System.FilePath → Except ε String)
    (f : System.FilePath) (s : String) (h : readFile f = .ok s) :
    readIfM readFile f = .ok (some s) := by
  simp [readIfM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `readIfM` returns `none` when `readFile` throws under `Except`. -/
theorem readIfM_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (f : System.FilePath) (e : ε) (h : readFile f = .error e) :
    readIfM readFile f = .ok none := by
  simp [readIfM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `dfOutM` returns `dfOutputOf out.exitCode out.stdout` when `runProcess` succeeds under `Except`. -/
theorem dfOutM_ok {ε : Type} (runProcess : IO.Process.SpawnArgs → Except ε IO.Process.Output)
    (dir : String) (out : IO.Process.Output) (h : runProcess (dfSpawnArgs dir) = .ok out) :
    dfOutM runProcess dir = .ok (dfOutputOf out.exitCode out.stdout) := by
  simp [dfOutM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `dfOutM` returns `none` when `runProcess` throws under `Except`. -/
theorem dfOutM_err {ε : Type} (runProcess : IO.Process.SpawnArgs → Except ε IO.Process.Output)
    (dir : String) (e : ε) (h : runProcess (dfSpawnArgs dir) = .error e) :
    dfOutM runProcess dir = .ok none := by
  simp [dfOutM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- Concrete witnesses for `listingM`, `readIfM`, and `dfOutM` under `Except String`. -/
example : listingM (fun _ => (Except.error "no dir" : Except String (Array IO.FS.DirEntry))) "." = .ok [] :=
  listingM_err _ "." "no dir" rfl

example : readIfM (fun _ => (Except.ok "1234" : Except String String)) "f" = .ok (some "1234") :=
  readIfM_ok _ "f" "1234" rfl

example : readIfM (fun _ => (Except.error "enoent" : Except String String)) "f" = .ok none :=
  readIfM_err _ "f" "enoent" rfl

example : dfOutM (fun _ => (Except.ok { exitCode := 0, stdout := "Avail\n10G\n", stderr := "" } : Except String IO.Process.Output)) "." = .ok (some "Avail\n10G\n") := by
  rw [dfOutM_ok _ "." _ rfl]; rfl

example : dfOutM (fun _ => (Except.ok { exitCode := 1, stdout := "", stderr := "err" } : Except String IO.Process.Output)) "." = .ok none := by
  rw [dfOutM_ok _ "." _ rfl]; rfl

example : dfOutM (fun _ => (Except.error "exec failed" : Except String IO.Process.Output)) "." = .ok none :=
  dfOutM_err _ "." "exec failed" rfl

/-- `readLocalFromRawM` is `readLocalM` wired with `readIfM`, `listingM`, and `dfOutM`. -/
theorem readLocalFromRawM_eq {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (readDir : System.FilePath → m (Array IO.FS.DirEntry))
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (p : Paths) :
    readLocalFromRawM readFile readDir runProcess p =
      readLocalM (readIfM readFile) (fun d => listingM readDir d) (dfOutM runProcess) p :=
  rfl

/-- When raw `readFile`, `readDir`, and `runProcess` all throw under `Except` (and no `claim_reserve_gb`),
`readLocalFromRawM` returns all-zero readings with `off = false` and `now = p.now`. -/
theorem readLocalFromRawM_all_err {ε : Type} (e : ε) (p : Paths) (hres : p.reserveGb = none) :
    readLocalFromRawM
      (fun _ => (Except.error e : Except ε String))
      (fun _ => (Except.error e : Except ε (Array IO.FS.DirEntry)))
      (fun _ => (Except.error e : Except ε IO.Process.Output)) p =
      .ok { now := p.now, off := false, cpuPressure := 0, memUsedPermille := 0,
            diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } := by
  have h1 : readIfM (fun _ => (Except.error e : Except ε String)) = fun _ => pure none := by
    funext f; exact readIfM_err _ f e rfl
  have h2 : (fun d : String => listingM (fun _ => (Except.error e : Except ε (Array IO.FS.DirEntry))) d) = fun _ => pure [] := by
    funext d; exact listingM_err _ d e rfl
  have h3 : dfOutM (fun _ => (Except.error e : Except ε IO.Process.Output)) = fun _ => pure none := by
    funext d; exact dfOutM_err _ d e rfl
  rw [readLocalFromRawM_eq, h1, h2, h3]
  exact readLocalM_unreadable (m := Except ε) p hres

/-- Non-vacuity witness for `readLocalFromRawM` when all raw primitives fail under `Except String`. -/
example :
    readLocalFromRawM
      (fun _ => (Except.error "enoent" : Except String String))
      (fun _ => (Except.error "no dir" : Except String (Array IO.FS.DirEntry)))
      (fun _ => (Except.error "no df" : Except String IO.Process.Output))
      { cgroupSlice := none, offSwitch := "/var/run/pool.off", diskDir := ".", now := 7 } =
      .ok { now := 7, off := false, cpuPressure := 0, memUsedPermille := 0,
            diskFreeGb := 0, memFreeGb := 0, sysCpuPressure := 0, sysMemPressure := 0 } :=
  readLocalFromRawM_all_err "enoent" { cgroupSlice := none, offSwitch := "/var/run/pool.off", diskDir := ".", now := 7 } rfl

end LungSpec.DispatchHostRead
