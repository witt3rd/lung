import LungSpec
/-! # Reading a member's output, byte for byte (decision 0007: the reading moved into the spec)

`LungSpec.Reading` decides what a member's exit code and output mean (committed, worktree, verdict, pull request, merged, died) and proves
what a pass is. It does not prove that this is the reading the binary has always done. This suite pins it: the `Legacy` namespace below is the
handlers' own code as it stood before the move (`Fleet.settle`, `Chief.settle`, `Members.verdict`, `lastLines`, `between`), kept verbatim as the
reference, and every case of a corpus of outputs (the shapes a coder, a validator, a landing, a delivery and a steward really print, and the ways
they go wrong) is read through both and compared field for field, with the exit codes that matter. The old `verdictChecks` pins are kept as
literals. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ReadingCheck
open LungSpec LungSpec.Steward

namespace Legacy
def lastLines (s : String) (n : Nat) : String :=
  let ls := (s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  "\n".intercalate (ls.drop (ls.length - n))
def between (s pre : String) : String :=
  match (s.splitOn pre).drop 1 |>.head? with
  | some rest => (rest.splitOn "\n").head!.trimAscii.toString
  | none => ""
def verdict (out : String) : Bool × String :=
  let line := ((out.splitOn "\n").reverse.find? (·.contains "VERDICT:")).getD ""
  (line.contains "VERDICT: PASS" || line.contains "VERDICT:PASS", line.trimAscii.toString)
end Legacy

def outs : List String := [
  "", "\n", "committed on agent", "committed on main/x", "task: worktree /w/x\ncommitted on agent/t1\nmore\n", "committed on agent/x", "task: worktree \ncommitted on agent/t1",
  "task: worktree /w/y\nno commit here", "a\nb\n\n  \nc\nd\ne\nf\ng\nh\ni\n", "l1\nl2\nl3\nl4\nl5\nl6\nl7\nl8\nl9\nl10\nl11\nl12\nl13\nl14\n",
  "ok\nVERDICT: PASS\n", "VERDICT:PASS", "VERDICT: FAIL\nnotes", "VERDICT: PASS\nVERDICT: FAIL", "VERDICT: FAIL\nVERDICT: PASS\ntrailing",
  "no verdict at all", "verdict: pass", "  VERDICT: PASS  ", "x\r\nVERDICT: PASS\r\n", "VERDICT: PASSED", "the VERDICT: is pending", "VERDICT:",
  "PR: https://github.com/x/y/pull/3\n", "PR:  https://x  \nPR: second", "PR: ", "PR:", "no pr\nPR: u1\nPR: u2\nend", "Merged to main\n",
  "Merged to main", "q\"uote é 日本 \u0001\nVERDICT: PASS ü" ]

def errs : List String := ["", "Merged to main", "boom\nfail", "a\n\nb\nc\nd\ne\n", "wt: progress\nMerged to main\nbye"]

def rcs : List UInt32 := [0, 1, 255, 4294967295]

/-- The old settle's reading of one member, as the same record the spec returns. -/
def legacyRead (id : Nat) (kind : Member) (rc : UInt32) (out err : String) : Reading.Reading :=
  match kind with
  | .crew =>
    if out.contains "committed on agent/" then
      { ev := .crewDone id true, worktree := Legacy.between out "task: worktree ", report := Legacy.lastLines out 6 }
    else { ev := .crewDone id false, report := Legacy.lastLines out 8 }
  | .validator =>
    let (pass, line) := Legacy.verdict out
    { ev := .validatorDone id pass,
      verdict := if pass then line else (if line.isEmpty then s!"no VERDICT line: {Legacy.lastLines out 3}" else line) }
  | .deliver => { ev := .deliverDone id (Legacy.between out "PR: ") }
  | .land => { ev := .landDone id (rc == 0 && (out ++ "\n" ++ err).contains "Merged to main") }

def fmt (r : Reading.Reading) : String :=
  let e := match r.ev with
    | .crewDone i c => s!"crew {i} {c}" | .validatorDone i p => s!"validator {i} {p}" | .landDone i m => s!"land {i} {m}" | .deliverDone i u => s!"deliver {i} {u}"
  s!"{e} | {r.worktree} | {r.report} | {r.verdict}"

def showChief (r : Reading.ChiefReading) : String :=
  let e := match r.ev with | .stewardDone i d => s!"steward {i} {d}" | .validatorDone i p => s!"validator {i} {p}"
  s!"{e} | {r.report} | {r.line} | {r.said}"

/-- The old chief settle's reading. -/
def legacyChief (issue : Nat) (steward : Bool) (rc : UInt32) (out : String) : Reading.ChiefReading :=
  let rep := Legacy.lastLines out 12
  if steward then { ev := .stewardDone issue (rc != 0 && rep.isEmpty), report := rep, line := "", said := "" }
  else
    let (pass, line) := Legacy.verdict out
    { ev := .validatorDone issue pass, report := "", line := line, said := if line.isEmpty then s!"no VERDICT line: {Legacy.lastLines out 3}" else line }

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for out in outs do
    unless Reading.lastLines out 4 == Legacy.lastLines out 4 && Reading.lastLines out 12 == Legacy.lastLines out 12
        && Reading.between out "PR: " == Legacy.between out "PR: " && Reading.verdict out == Legacy.verdict out do
      IO.eprintln s!"[reading] a helper differs on {repr out}"; bad := bad + 1
    for err in errs do
      for rc in rcs do
        for k in [Member.crew, .validator, .land, .deliver] do
          n := n + 1
          if fmt (Reading.read 7 k rc out err) != fmt (legacyRead 7 k rc out err) then
            IO.eprintln s!"[reading] {fmt (Reading.read 7 k rc out err)} <> {fmt (legacyRead 7 k rc out err)} on {repr out} / {repr err} / {rc}"; bad := bad + 1
        for st in [true, false] do
          if showChief (Reading.readChief 3 st rc out) != showChief (legacyChief 3 st rc out) then
            IO.eprintln s!"[reading] chief reading differs on {repr out} / {rc}"; bad := bad + 1
  -- the old pins, as literals (the verdict reading: a pass needs PASS on the last verdict line; FAIL or no line never passes)
  let v := Reading.verdict
  unless (v "ok\nVERDICT: PASS\n").1 && !(v "VERDICT: FAIL\nnotes").1 && !(v "no verdict at all").1 && !(v "").1
      && !(v "VERDICT: PASS\nVERDICT: FAIL").1 && (v "VERDICT: FAIL\nVERDICT: PASS").1 && (v "x\nVERDICT: FAIL").2 == "VERDICT: FAIL"
      && (v "none").2 == "" do
    IO.eprintln "[reading] the verdict pins differ"; bad := bad + 1
  -- literal cases (what the old handlers printed): an empty or verdictless output says why, a delivery's url, a landing that did not exit 0
  unless (Reading.read 7 .validator 0 "" "").verdict == "no VERDICT line: " do IO.eprintln "[reading] empty validator output"; bad := bad + 1
  unless (Reading.read 7 .validator 0 "boom\nx" "").verdict == "no VERDICT line: boom\nx" do IO.eprintln "[reading] verdictless validator output"; bad := bad + 1
  unless fmt (Reading.read 7 .deliver 1 "PR: https://github.com/x/y/pull/3\n" "") == "deliver 7 https://github.com/x/y/pull/3 |  |  | " do
    IO.eprintln "[reading] delivery url"; bad := bad + 1
  unless fmt (Reading.read 7 .land 1 "Merged to main" "") == "land 7 false |  |  | " do IO.eprintln "[reading] a failed landing read as merged"; bad := bad + 1
  if bad == 0 then IO.println s!"reading: {n} member outputs and {outs.length * 2 * rcs.length} chief outputs read as the handlers read them (verdict, commit, worktree, pull request, merge, died): ok"
  return if bad == 0 then 0 else 1

end Lung.ReadingCheck
