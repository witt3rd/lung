import Lung.Verifier
import Lung.Breaker
/-! # The finish check and the call breaker, byte for byte (decision 0007: the deciding moved into the spec)

`LungSpec.FinishCheck` and `LungSpec.Breaker` decide; the theorems there say a finish passes only when every configured check passed and the
breaker never admits past its cap. They do not say the words and the order of the I/O are the ones the model and the log have always seen, and
a prompt-cache-coherent harness (decision 0002) must not change them by accident. This suite runs the handlers over every case and compares
with `scripts/golden/finish-check.txt` and `scripts/golden/breaker.txt`, generated once from the handlers (the 7-line script that printed them is in git history) **before** the
decisions moved (not retyped). For the verifier each line is the case, the trace of the questions asked (an I/O action not asked is not run:
a check after the first refusal costs nothing), and the exact feedback. For the breaker each line is a log text on disk, a cap setting, and the
exact outcome. Change one byte and it fails. Test code: not part of what `lung-agent` executes. -/
namespace Lung.FinishCheck
open Lung.Verifier

def memberKinds : List (String × Option (List String × List String)) :=
  [("none", none), ("finished", some (["task 1: done", "task 2: stalled"], ["task 3 is 'active'"])), ("open", some ([], ["task 2 is 'active'", "task 4 is 'held'"])),
   ("settled", some ([], []))]
def patternKinds : List (String × Option String × String) :=
  [("nopat", none, "any answer"), ("absent", some "VERDICT:", "done"), ("present", some "VERDICT:", "all good\nVERDICT: PASS")]
def changeKinds : List (String × Bool × Bool) := [("free", false, false), ("req-unchanged", true, false), ("req-changed", true, true)]
def verifyKinds : List (String × Option (String × Bool × String)) :=
  [("noverify", none), ("silent", some ("make test", true, "[exit 0]")), ("ok", some ("make test", true, "all tests passed")), ("fail", some ("make test", true, "[exit 1]\nboom")),
   ("empty", some ("make test", true, "")), ("norun", some ("make test", false, "")), ("norun-out", some ("sh -c 'x'", false, "no jail")), ("exit0-more", some ("make test", true, "[exit 0]\nextra"))]

/-- Every cell of the matrix, run through the handler with an excerpt that is visibly not the identity. -/
def verifierLines : IO (List String) := do
  let mut out : List String := []
  for (mk, ms) in memberKinds do
    for (pk, pat, text) in patternKinds do
      for (ck, req, chg) in changeKinds do
        for (vk, v) in verifyKinds do
          let trace ← IO.mkRef ([] : List String)
          let note (s : String) : IO Unit := trace.modify (· ++ [s])
          let members : Option Members := ms.map fun (fin, opn) =>
            { awaitAll := do note "await"; pure fin, unsettled := do note "unsettled"; pure opn }
          let g : Cfg := { members, pattern := pat, verify := v.map (·.1), requireChange := req }
          let strike (cmd : String) : IO (Bool × String) := do
            note s!"strike {cmd}"; pure (match v with | some (_, ok, o) => (ok, o) | none => (true, ""))
          let r ← check g text strike (do note "changed"; pure chg) (fun s => do note "excerpt"; pure s!"<{s}>")
          out := out ++ [s!"{mk} {pk} {ck} {vk} | {" ".intercalate (← trace.get)} | {repr r}"]
  pure out

def capKinds : List (String × Option String) :=
  [("env-unset", none), ("env-300", some "300"), ("env-0", some "0"), ("env-1", some "1"), ("env-2", some "2"), ("env-junk", some "abc"), ("env-empty", some ""),
   ("env-spaced", some " 5 "), ("env-neg", some "-1")]
/-- Timestamps that are in the window whatever the time is, and out of it. -/
def logKinds : List (String × String) :=
  [("empty", ""), ("old", "0\n1\n2\n"), ("future1", "99999999999999\n"), ("future2", "99999999999999\n99999999999998\n"), ("future3", "99999999999999\n99999999999998\n99999999999997\n"),
   ("mixed", "0\n99999999999999\nnot a number\n\n99999999999998\n-5\n"), ("nonl", "99999999999999"), ("crlf", "99999999999999\r\n99999999999998\r\n"),
   ("spaces", "  99999999999999  \n\t99999999999998\n"), ("junk", "hello\nworld\n"), ("plus", "+99999999999999\n99999999999999.5\n")]

/-- Every log text against every cap setting, run through the handler on a scratch file: the outcome, and what the file holds afterwards
(the old text unchanged, plus a single timestamp line exactly when the call was admitted). -/
def breakerLines : IO (List String) := do
  let dir : System.FilePath := (← IO.getEnv "TMPDIR").getD "/tmp"
  let mut out : List String := []
  for (lk, log) in logKinds do
    for (ck, cap) in capKinds do
      let d := dir / s!"lung-finish-check-{← IO.monoNanosNow}"
      IO.FS.createDirAll d
      let p := d / "calls.log"
      IO.FS.writeFile p log
      let r ← Lung.Breaker.checkAt cap p
      let after ← IO.FS.readFile p
      let added := (after.drop log.length).toString
      let shape := if !after.startsWith log then "REWRITTEN" else if added.isEmpty then "unchanged"
        else if (added.dropEnd 1).toString.all Char.isDigit && added.endsWith "\n" && !(added.dropEnd 1).toString.isEmpty then "appended-one-timestamp" else s!"appended-other {repr added}"
      IO.FS.removeDirAll d
      out := out ++ [s!"{lk} {ck} | {match r with | .ok () => "ok" | .error m => s!"refused {repr m}"} | {shape}"]
  pure out

def check (what : String) (golden : System.FilePath) (got : List String) : IO Bool := do
  let want := (← IO.FS.readFile golden).splitOn "\n" |>.dropLast
  if want == got then return true
  let n := (List.zip want got).findIdx? fun (a, b) => a != b
  IO.eprintln s!"[finish-check] FAILED: {what} differs from {golden} ({want.length} golden lines, {got.length} now); first difference at line {(n.getD (min want.length got.length)) + 1}:"
  IO.eprintln s!"  golden: {want[n.getD want.length]?.getD "(none)"}"
  IO.eprintln s!"  now:    {got[n.getD want.length]?.getD "(none)"}"
  return false

def selfTest : IO UInt32 := do
  let a ← check "the verifier's feedback and the order of its questions" "scripts/golden/finish-check.txt" (← verifierLines)
  let b ← check "the breaker's outcome and its log" "scripts/golden/breaker.txt" (← breakerLines)
  if a && b then IO.println "finish check and call breaker: every case byte for byte as before the decisions moved to the spec: ok"; return 0
  else return 1

end Lung.FinishCheck
