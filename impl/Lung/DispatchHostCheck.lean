import Lung.DispatchHost
/-! # The dispatcher's host readings, against fixture files and against this host

`Lung.DispatchHost.readLocal` is the guard's READING (`VbmDispatcher.Pool.ready` decides with it). This suite builds the files the reading is made of in a scratch directory, in the formats the kernel and the
shell's own tools write them (a `cpu.pressure` with its `some` and `full` lines, `memory.current`/`memory.max` with a number and with the word `max`, a meminfo, an off switch present and absent) and
compares every number with what `pool/claim`'s guard prints for the same files; then it reads the REAL host and requires the two machine-wide figures to be positive. It shows it can fail: the pressure read
with rounding instead of truncation, and reading the `full` line instead of the `some` line, are run as mutants and must each be caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.DispatchHostCheck
open Lung Lung.DispatchHost VbmDispatcher Pool

/-- The kernel's own format, a `some` line then a `full` line. -/
def pressure (someAvg10 fullAvg10 : String) : String :=
  s!"some avg10={someAvg10} avg60=1.00 avg300=0.10 total=123\nfull avg10={fullAvg10} avg60=0.50 avg300=0.05 total=61\n"

/-- `avg10`'s figure on the line whose first field is `which` (`some` or `full`), read the way `DispatchHost.pressureOf` reads it, and as an independent oracle would: truncated (the number's digits up to the
first decimal place, which is what the shell's `printf "%d"` prints) unless `round`, which selects the rounding mutant. -/
def figure (text : String) (which : String) (round : Bool) : Nat :=
  match (text.splitOn "\n").find? fun l => ((l.splitOn " ").filter (· != ""))[0]? == some which with
  | none => 0
  | some l =>
    let v := ((((l.splitOn " ").filter (· != ""))[1]?).getD "").dropWhile (fun c => c != '=') |>.drop 1 |>.toString
    let ds := v.toList.takeWhile fun c => '0' ≤ c ∧ c ≤ '9' ∨ c == '.'
    let ip := ds.takeWhile (· != '.')
    let fp := (ds.dropWhile (· != '.')).drop 1
    match ip, fp with
    | [], _ => 0
    | _, [] => 0
    | _, d :: more =>
      let trunc := ip.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0 * 10 + (d.toNat - '0'.toNat)
      if round then
        match more with
        | e :: _ => if e.toNat - '0'.toNat ≥ 5 then trunc + 1 else trunc
        | [] => trunc
      else trunc

/-- The shell's guard on one pressure file (`awk '$1=="some"{sub("avg10=","",$2); printf "%d", $2*10}'`), the reading this module must reproduce: it truncates the decimal and it reads the `some` line. -/
def shellPressure (text : String) : Nat := figure text "some" false

/-- The mutant that ROUNDS the product instead of truncating it: `25.55` reads 256 where the shell reads 255. -/
def pressureRounded (text : String) : Nat := figure text "some" true

/-- The mutant that reads the `full` line instead of the `some` line: the other figure of the same file. -/
def pressureFull (text : String) : Nat := figure text "full" false

/-- The shell's memory reading (`mcur * 1000 / mmax`, 0 for `max`). -/
def shellMem (cur max : String) : Nat :=
  if max == "max" then 0
  else match cur.trimAscii.toString.toNat?, max.trimAscii.toString.toNat? with
    | some c, some m => if m == 0 then 0 else c * 1000 / m
    | _, _ => 0

/-- Write `text` as `dir/name`, making `dir`. -/
def put (dir : System.FilePath) (name text : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / name) text

/-- The scratch directory's name: this process's id under the system's temp directory, so that two suites running at once never share it (a fixed path would be shared state). -/
def scratchName : IO String := do
  let tmp ← IO.getEnv "TMPDIR"
  let pid ← IO.Process.getPID
  let root := String.ofList (List.reverse ((List.reverse (tmp.getD "/tmp").toList).dropWhile fun c => c == '/'))
  pure (String.intercalate "" [root, "/lung-dispatch-host-", toString pid])

/-- The guard's readings, case by case, over fixture files and over this host: 0 when every case matches `pool/claim`'s guard and both mutants are caught. -/
def selfTest : IO UInt32 := do
  let base : System.FilePath := System.FilePath.mk (← scratchName)
  if ← base.pathExists then IO.FS.removeDirAll base
  IO.FS.createDirAll base
  let slice := base / "slice"
  let bad ← IO.mkRef ([] : List String)
  let add (m : String) : IO Unit := bad.modify (· ++ [m])
  let check (name : String) (got want : Nat) : IO Unit := do
    if got != want then add s!"{name}: read {got}, the shell reads {want}"
  let checkB (name : String) (got want : Bool) : IO Unit := do
    if got != want then add s!"{name}: read {got}, wanted {want}"
  -- a slice as the kernel writes it: 25.50 permille-equivalent, memory 1234 of 5000
  put slice "cpu.pressure" (pressure "25.50" "0.00")
  put slice "memory.current" "1234\n"
  put slice "memory.max" "5000\n"
  put base "meminfo" "MemTotal:       65789916 kB\nMemFree:         1234567 kB\nMemAvailable:   33554432 kB\nBuffers:               0 kB\n"
  put base "off" ""
  -- the machine's own pressure files as the kernel writes them (a drowning box: some task waited 45.18% of the last 10 s, every task was stalled on memory 10.52%)
  put (base / "pressure") "cpu" "some avg10=45.18 avg60=25.21 avg300=11.75 total=89857661941\nfull avg10=0.00 avg60=0.00 avg300=0.00 total=0\n"
  put (base / "pressure") "memory" "some avg10=14.44 avg60=28.40 avg300=39.85 total=3397566354\nfull avg10=10.52 avg60=23.34 avg300=33.35 total=2629643755\n"
  let p : Paths := { cgroupSlice := some slice.toString, procPressure := (base / "pressure").toString, meminfo := (base / "meminfo").toString, offSwitch := (base / "off").toString, diskDir := base.toString, now := 7 }
  let lc ← readLocal p
  IO.println s!"dispatch host: {repr lc}"
  -- each reading against the shell's own text, and against the number the shell prints for it
  check "cpu.pressure 25.50 permille" lc.cpuPressure (shellPressure (pressure "25.50" "0.00"))
  check "cpu.pressure 25.50" lc.cpuPressure 255
  check "cpu.pressure 0.00" (pressureOf (pressure "0.00" "0.00")) 0
  check "cpu.pressure 100.00" (pressureOf (pressure "100.00" "50.00")) 1000
  check "cpu.pressure 1.99 is truncated" (pressureOf (pressure "1.99" "0.00")) 19
  check "cpu.pressure truncated, not rounded" (pressureOf (pressure "25.55" "0.00")) 255
  check "cpu.pressure malformed is 0" (pressureOf (pressure "junk" "0.00")) 0
  check "cpu.pressure without a some line is 0" (pressureOf "full avg10=90.00 avg60=0.00 avg300=0.00 total=1\n") 0
  check "cpu.pressure of a missing file is 0" (pressureOf "") 0
  -- the machine's two figures: CPU reads the `some` line, memory reads the `full` line (another figure of the same file), each truncated like the shell
  check "machine cpu pressure 45.18 is the some line" lc.sysCpuPressure 451
  check "machine memory stall 10.52 is the FULL line, not the some line (14.44)" lc.sysMemPressure 105
  check "machine memory stall agrees with the shell's full reading" lc.sysMemPressure (pressureFull "some avg10=14.44 avg60=28.40 avg300=39.85 total=3397566354\nfull avg10=10.52 avg60=23.34 avg300=33.35 total=2629643755\n")
  check "a pressure file without the wanted line is 0" (pressureLine "full" "some avg10=14.44 avg60=0 avg300=0 total=1\n") 0
  check "a malformed machine figure is 0" (pressureLine "full" "full avg10=junk avg60=0 avg300=0 total=1\n") 0
  let noPsi ← readLocal { p with procPressure := (base / "no-such-dir").toString }
  check "a kernel with no pressure files reads 0 and 0 (unreadable is 0, never a guess)" (noPsi.sysCpuPressure + noPsi.sysMemPressure) 0
  check "memory 1234 of 5000 permille" lc.memUsedPermille (shellMem "1234" "5000")
  check "memory 1234 of 5000" lc.memUsedPermille 246
  check "memory of a max limit" (permille 1234 none) 0
  check "MemAvailable 33554432 kB" lc.memFreeGb 32
  check "MemAvailable 33554432 kB alone" (memAvailableGb "MemAvailable:   33554432 kB\n") 32
  check "MemAvailable truncated, not rounded" (memAvailableGb "MemAvailable: 2047 kB\n") 0
  check "a meminfo without MemAvailable is 0" (memAvailableGb "MemTotal: 1048576 kB\n") 0
  checkB "the off switch present" lc.off true
  check "now is the caller's" lc.now (7 : Nat)
  -- the word `max` for the limit: the slice has no ceiling to be measured against
  put slice "memory.max" "max\n"
  check "a max limit reads 0" (← readLocal p).memUsedPermille 0
  put slice "memory.max" "5000\n"
  -- the switch absent
  IO.FS.removeFile (base / "off")
  checkB "the off switch absent" (← readLocal p).off false
  -- a slice that is missing entirely (the caller named one that is not there)
  let gone : Paths := { p with cgroupSlice := some (base / "noslice").toString }
  let lcg ← readLocal gone
  check "a missing slice: pressure" lcg.cpuPressure 0
  check "a missing slice: memory" lcg.memUsedPermille 0
  -- outside the slice (a manual run): no slice is read at all, the machine-wide figures still are
  let lcn ← readLocal { p with cgroupSlice := none }
  check "no slice: pressure" lcn.cpuPressure 0
  check "no slice: memory" lcn.memUsedPermille 0
  check "no slice: memory is free" lcn.memFreeGb 32
  check "cpu.pressure with no figure" (pressureOf "some avg10=") 0
  check "cpu.pressure with no dot" (pressureOf "some avg10=25 avg60=0.00 avg300=0.00 total=1\n") 0
  -- the mutants must be caught: each differs from the reading on a case the suite asserts
  let rounded := pressureRounded (pressure "25.55" "0.00")
  let full := pressureFull (pressure "25.50" "90.00")
  checkB "the rounding mutant is caught" (rounded != pressureOf (pressure "25.55" "0.00")) true
  checkB "the full-line mutant is caught" (full != pressureOf (pressure "25.50" "90.00")) true
  check "df's answer 387G" (dfGb "Avail\n 387G\n") 387
  check "df's answer without the size suffix" (dfGb "Avail\n387\n") 0
  check "df's header alone is no figure" (dfGb "Avail\n") 0
  -- THE REAL HOST: the repository directory, the real meminfo, no slice (this process is not in the pool's)
  put base "off-absent" ""
  IO.FS.removeFile (base / "off-absent")
  let real ← readLocal { cgroupSlice := none, meminfo := "/proc/meminfo", offSwitch := (base / "off-absent").toString, diskDir := ".", now := 0 }
  IO.println s!"dispatch host (this host): {repr real}"
  if real.memFreeGb == 0 then add "the real host reads no free memory (MemAvailable of /proc/meminfo)"
  if real.diskFreeGb == 0 then add "the real host reads no free disk (df of the repository)"
  if real.off then add "the off switch of a scratch directory reads present"
  IO.FS.removeDirAll base
  let bad ← bad.get
  for b in bad do IO.eprintln s!"[dispatch-host] {b}"
  if bad.isEmpty then IO.println "dispatch-host: the guard's readings match the shell on every case; the rounding and full-line mutants are caught: ok"
  pure (if bad.isEmpty then 0 else 1)

end Lung.DispatchHostCheck
