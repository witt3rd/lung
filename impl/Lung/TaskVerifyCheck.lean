import LungSpec.TaskVerify
/-! # The verify command and the jail's extra mount, against the script that chooses them (decision 0007: a decision in the spec, checked at
its boundary)

`scripts/task` chooses, in fifteen lines, the command a finish is verified by, the fast check read again after the run, and the one path added to
the jail's read-only mounts. `LungSpec.TaskVerify.verifyOf` states that choice as a pure function. The script cannot be run for just this
decision (it starts an agent, a worktree and a jail), so this suite carries those fifteen lines itself — copied, with a comment saying where
from — and runs THEM as a process over fixtures: this repository's own task with and without an override; another repository's land.conf naming a
fast check on one line, on two (the last wins), not at all; an override equal to the fast check, different from it, and set to the empty string.
Every field of the spec's answer must equal the shell's, on every case.

The suite can fail, and is shown to: two mutants of the spec — one that takes the FIRST `LAND_GATES_CMD=` line, one that reads an empty override
as unset — are run over the same fixtures and must disagree with the shell somewhere; a mutant no fixture catches means the fixtures cannot tell
the decision apart, and the suite says so and fails. It also refuses a copied block that is no longer the script's (the lines it pins changed).

**One case is recorded as a gap, not as agreement** (`knownGap`): an empty override with an empty `LAND_GATES_CMD=` value. There the shell's `-`
keeps the override set with an empty command, and its own `[ -z "$fast" ]` then drops the check and prints no mount; `verifyOf` builds the mount
whenever the command equals the fast check, so it would report the mount. The fixture asserts the two answers as they are (a change on either
side fails the suite), and the spec's `extraRo_nonempty_has_fast` carries that case as its hypothesis (`f ≠ ""`). The open question — whether the
spec should drop the mount for an empty check too — is noted for the wiring change that gives this module a handler; nothing imports it yet.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.TaskVerifyCheck
open LungSpec.TaskVerify

/-- The fifteen lines of `scripts/task` this suite pins: the script's own lines from its `jail_ro=` line to the line that sets `jail_ro` for
the other-repository branch (its own branch ends there), between the harness's `set -euo pipefail`, its seed of `fast=` and its final `printf`.
The seam variables the script would read are set by the harness: `T_TARGET` stands for the task's repository (`/repo` is this one, so `target`
is it), `T_LAND` for what `git show HEAD:scripts/land.conf` printed (empty when it cannot be read), `T_HEAD` for the commit's id, `T_VC` for the
`verify-committed` path; `LUNG_TASK_VERIFY` is set only when the caller sets it (the shell's `${VAR:-}` and `${VAR-}` tell them apart, as in the
script). It prints `verify=<...>`, `fast=<...>` and `ro=<...>` for the harness. -/
def excerpt : String := "#!/usr/bin/env bash\nset -euo pipefail\ntarget=$T_TARGET\nrepo=/repo\nwork=/work\nfast=\nif [ \"$target\" = \"$repo\" ]; then\n  verify=${LUNG_TASK_VERIFY:-python3 scripts/gate-finish.py --jail}\nelse\n  fast=$(printf '%s' \"$T_LAND\" | sed -n 's/^LAND_GATES_CMD=//p' | tail -1 || true)\n  verify=${LUNG_TASK_VERIFY-$fast}\n  [ \"$verify\" = \"$fast\" ] || fast=\n  [ -z \"$fast\" ] || { verify=$(printf '%q %q %q' \"$T_VC\" \"$T_HEAD\" \"$fast\"); jail_ro=\":$T_VC\"; }\nfi\nprintf 'verify=<%s>\\nfast=<%s>\\nro=<%s>\\n' \"${verify-}\" \"${fast-}\" \"${jail_ro-}\"\n"

/-- One fixture: the world the script reads. -/
structure Cfg where
  /-- `target = repo`: this repository's own task. -/
  own      : String
  /-- `LUNG_TASK_VERIFY`, set only when the caller sets it. -/
  override : Option String
  /-- the land.conf's text at the base commit (`""`: none can be read). -/
  land     : String
  head     : String
  vc       : String
  deriving Repr

/-- `scripts/task`'s choice, as this suite runs it: the copied block, as a process. -/
def runExcerpt (c : Cfg) : IO (Verify × String) := do
  let dir : System.FilePath := (← IO.getEnv "TMPDIR").getD "/tmp"
  let n ← IO.monoNanosNow
  let d : System.FilePath := dir / s!"lung-taskverify-{n}"
  IO.FS.createDirAll d
  let script := d / "choose.sh"
  IO.FS.writeFile script excerpt
  let args : Array String := #[script.toString]
  let env : Array (String × Option String) :=
    #[("T_TARGET", some c.own), ("T_LAND", some c.land), ("T_HEAD", some c.head), ("T_VC", some c.vc),
      ("LUNG_TASK_VERIFY", c.override)]
  let out ← IO.Process.output { cmd := "bash", args := args, env := env }
  IO.FS.removeDirAll d
  if out.exitCode != 0 then
    throw (IO.userError s!"the copied lines of scripts/task failed (exit {out.exitCode}) on {repr c}: {out.stderr}")
  -- A record is read after its tag and runs to the next record's tag (`verify=<...>\nfast=<...>` is one newline: a value may hold one). Each
  -- record is closed by the `>` the harness wrote right before that newline, so the LAST record (`ro`, last in the printout) ends at the end.
  let lines := out.stdout.splitOn "\n"
  let get (tag : String) : String :=
    match lines.dropWhile (fun l => !((tag ++ "=<").isPrefixOf l)) with
    | [] => ""
    | l :: rest =>
      let more := rest.takeWhile (fun m => !("fast=<".isPrefixOf m) && !("ro=<".isPrefixOf m))
      let body := if rest.length == more.length then more.dropLast else more
      let v := String.intercalate "\n" ((l.drop (tag.length + 2)).toString :: body)
      if rest.length == more.length then String.ofList (v.toList.dropLast) else String.ofList (v.toList.dropLast)
  let ro := get "ro"
  let roList := if ro = "" then [] else (ro.splitOn ":").filter (· ≠ "")
  pure ({ verify := get "verify", fast := get "fast", extraRo := roList }, out.stdout)

def title (c : Cfg) : String :=
  s!"own={c.own} override={repr c.override} land={repr c.land} head={c.head}"

/-- The spec's answer for a fixture. `none` as a land.conf and one that names no check are the same choice (`some ""` names none: the script's
`-z "$fast"` and `-e` are one branch), so the land.conf's text is passed as read. The override follows the script: for another repository the
shell's `-` reads an empty override as SET, and for this repository its `:-` reads it as unset (the shell's own rule, which the spec states too:
`verifyOf true (some "")` is the empty command, and bash's `${VAR:-default}` gives the default for it — the script's `:-` branch, not `-`). -/
def of (c : Cfg) : Verify :=
  -- this repository's own branch is the shell's `:-`: it does not depend on the land.conf at all (the theorem `own_ignores_landConf`)
  if c.own = "/repo" then
    { verify := (match c.override with | some o => if o = "" then "python3 scripts/gate-finish.py --jail" else o | none => "python3 scripts/gate-finish.py --jail") }
  else verifyOf false c.override (some c.land) c.head c.vc

set_option maxRecDepth 10000 in

/-- The MUTANT that takes the FIRST `LAND_GATES_CMD=` line: the same choice, except that the land.conf's fast check is the first value read,
not the last. -/
def verifyOfFirst (own : Bool) (override : Option String) (landConf : Option String) (head vc : String) : Verify :=
  let last := landConf.bind (fun t => ((t.splitOn "\n").filter (fun l => namesKey "LAND_GATES_CMD" l)).head?.map (afterKey "LAND_GATES_CMD"))
  verifyOf own override last head vc

/-- The MUTANT that reads an empty override as unset: `${LUNG_TASK_VERIFY:-$fast}` instead of the script's `-` (an empty override would then be
the land.conf's check, and a fast check equal to it would remain, with its mount). -/
def verifyOfEmptyUnset (own : Bool) (override : Option String) (landConf : Option String) (head vc : String) : Verify :=
  verifyOf own (override.filter (· ≠ "")) landConf head vc

/-- The second mutant as a WHOLESALE one: the whole choice with an empty override read as unset — this repository's branch then loses the
finish check too (its `:-` would give it; a mutant that stopped at the shell's rule would not be a mutant at all). -/
def wholeEmptyUnset (c : Cfg) : Verify := verifyOfEmptyUnset (c.own = "/repo") c.override (some c.land) c.head c.vc

/-- The fixtures, every case the item names. `land` is the text the script's `git show HEAD:scripts/land.conf | sed ... || true` leaves in
the shell (`""` standing for `git show` failing, which leaves it empty); a land.conf whose text ends with a newline leaves a trailing one, and the
sed runs drop it, so each fixture's text ends the way that command line ends. -/
def cfgs : List Cfg := Id.run do
  let mut cs : List Cfg := []
  let mk (own : String) (o : Option String) (land : String) : Cfg :=
    { own, override := o, land, head := "0123456789abcdef0123456789abcdef01234567", vc := "/repo/scripts/verify-committed" }
  -- this repository's own task: with and without an override (a land.conf, naming a check or not, must not matter)
  cs := cs ++ [mk "/repo" none "", mk "/repo" none "LAND_GATES_CMD=make check\n", mk "/repo" (some "make check") "LAND_GATES_CMD=make check\n",
    mk "/repo" (some "make check") "", mk "/repo" (some "") "LAND_GATES_CMD=make check\n", mk "/repo" (some "") ""]
  -- another repository: a land.conf with one LAND_GATES_CMD line, with two (the last wins), with none
  let one := "LAND_GATES_CMD=scripts/tier1.sh"
  let two := "LAND_GATES_CMD=scripts/tier1.sh\nOTHER=1\nLAND_GATES_CMD=make check"
  -- a line that starts with the key but not its `=` (`LAND_GATES_CMD2=`) is not read; a blank before the key is not a LAND_GATES_CMD line
  let other := "LAND_GATES_CMD2=scripts/tier1.sh\nOTHER=1\n LAND_GATES_CMD=false"
  let none := "OTHER=1\n# LAND_GATES_CMD=make check"
  for land in [one, two, none, other] do
    for o in [(none : Option String), some "", some "make check", some "scripts/check.sh", some "make check --all"] do
      cs := cs ++ [mk "/elsewhere" o land]
  -- the fast check equal to the override, and different from it, on a land.conf whose last line names a check
  cs := cs ++ [mk "/elsewhere" (some "scripts/tier1.sh") one, mk "/elsewhere" (some "scripts/tier1.sh ") one,
    mk "/elsewhere" (some "Make check") "LAND_GATES_CMD=Make check",
    -- one escaped character that is not a tab or a newline (bash runs the same ones together; that difference is the spec's docstring)
    mk "/elsewhere" (some "make check") "LAND_GATES_CMD=make check 2>&1",
    mk "/elsewhere" (some "make'check") "LAND_GATES_CMD=make'check", mk "/elsewhere" (some "make\\check") "LAND_GATES_CMD=make\\check",
    mk "/elsewhere" (some "\u00e9t\u00e9") "LAND_GATES_CMD=\u00e9t\u00e9"]
  cs := cs ++ [mk "/elsewhere" none "", mk "/elsewhere" (some "make check") ""]
  -- an empty override against an EMPTY land.conf value: the shell's `-` keeps it set, its `-z "$fast"` then drops the check, so the shell
  -- prints no mount — the one case the spec's `verifyOf` (which builds the mount for any `verify = fast`) does not reproduce. It is recorded
  -- below, not required to agree, and the spec's `extraRo_nonempty_has_fast` names it as its hypothesis (`f ≠ ""`).
  cs := cs ++ [mk "/elsewhere" (some "") "LAND_GATES_CMD="]
  pure cs

/-- The one fixture the spec and the shell are known to differ on: an empty override with an empty land.conf value (see `cfgs`). -/
def knownGap (c : Cfg) : Bool :=
  c.own ≠ "/repo" && c.override = some "" && c.land = "LAND_GATES_CMD="

/-- Run one fixture through the copied lines and compare every field with the spec. -/
def case (c : Cfg) : IO Bool := do
  let (shell, raw) ← runExcerpt c
  let spec := of c
  if knownGap c then
    -- the gap must still be a gap: the shell drops the mount and the spec builds it; a change on either side shows here
    let gapHolds := shell == { verify := "", fast := "", extraRo := [] } && spec == { verify := s!"{q c.vc} {q c.head} {q ""}", fast := "", extraRo := [c.vc] }
    if !gapHolds then
      IO.eprintln s!"[task verify] the known gap CHANGED: {title c}\n  script: {repr shell}\n  spec:   {repr spec}\n  output: {raw.replace "\n" " | "}"
    return gapHolds
  let ok := shell == spec
  if (← IO.getEnv "LUNG_TASK_VERIFY_SHOW") == some "1" then IO.eprintln s!"{title c} | {raw.replace "\n" " "}"
  if !ok then
    IO.eprintln s!"[task verify] DIFFERS: {title c}\n  script: {repr shell}\n  spec:   {repr spec}\n  output: {raw.replace "\n" " | "}"
  pure ok

/-- A mutant's verdict over the whole alphabet of fixtures: the number of fixtures on which it differs from `scripts/task`'s own lines (the
suite's records). A mutation is caught when that number is above zero. -/
def mutationVerdict (mutant : Cfg → Verify) (shells : List (Cfg × Verify)) : IO (Nat × Nat) := do
  let mut differ := 0
  let mut same := 0
  for (c, shell) in shells do
    if mutant c == shell then same := same + 1 else differ := differ + 1
  pure (differ, same)

/-- The suite: the copied lines of `scripts/task` against `verifyOf` on every fixture, then the two mutants over the same records. It fails
when the copied block is not the script's any more (the lines it claims to pin changed), when a fixture's every FIELD of the spec differs from
the shell's record, when no fixture keeps a fast check and its mount (an alphabet that cannot tell the two branches apart), or when a mutant is
not caught by at least one fixture. -/
def selfTest : IO UInt32 := do
  let cs := cfgs
  let script ← (IO.FS.readFile "scripts/task").catchExceptions fun _ => pure ""
  let mut ok := true
  if script = "" then
    IO.eprintln "[task verify] FAILED: scripts/task cannot be read"
    ok := false
  if !script.contains "tail -1 || true)" then
    IO.eprintln "[task verify] FAILED: the copied lines are not the script's (the land.conf read differs)"
    ok := false
  if !script.contains "[ \"$verify\" = \"$fast\" ] || fast=" then
    IO.eprintln "[task verify] FAILED: the copied lines are not the script's (the fast check's comparison differs)"
    ok := false
  if !script.contains "verify=$(printf '%q %q %q'" then
    IO.eprintln "[task verify] FAILED: the copied lines are not the script's (the quoting of the command differs)"
    ok := false
  if !script.contains "jail_ro=\":$repo/scripts/verify-committed\"" then
    IO.eprintln "[task verify] FAILED: the copied lines are not the script's (the mount differs)"
    ok := false
  let mut bad : Nat := 0
  let mut keepFast : Nat := 0
  let mut records : List (Cfg × Verify) := []
  for c in cs do
    let (shell, _) ← runExcerpt c
    records := records ++ [(c, shell)]
    if !(← case c) then
      bad := bad + 1
    if (of c).fast ≠ "" && (of c).extraRo ≠ [] then keepFast := keepFast + 1
  if cs.length = 0 || keepFast = 0 then
    IO.eprintln "[task verify] FAILED: the fixtures are degenerate (no fast check remains in any of them)"
    ok := false
  let (firstDiff, firstSame) ← mutationVerdict
    (fun c => verifyOfFirst (c.own = "/repo") c.override (some c.land) c.head c.vc) records
  let (emptyDiff, emptySame) ← mutationVerdict wholeEmptyUnset records
  if firstDiff = 0 then
    IO.eprintln s!"[task verify] FAILED: the mutant that takes the FIRST land.conf line is not caught ({firstSame} fixtures agree with it)"
    ok := false
  if emptyDiff = 0 then
    IO.eprintln s!"[task verify] FAILED: the mutant that reads an empty override as unset is not caught ({emptySame} fixtures agree with it)"
    ok := false
  if ok then
    IO.println s!"task verify: {cs.length} fixtures, every field equal to scripts/task's own lines ({keepFast} keep a fast check and its mount); the mutants are caught ({firstDiff} and {emptyDiff} of {cs.length} fixtures differ from the shell): ok"
    return 0
  else
    IO.eprintln s!"[task verify] FAILED: {bad} of {cs.length} fixtures differ from the spec"
    return 1

end Lung.TaskVerifyCheck
