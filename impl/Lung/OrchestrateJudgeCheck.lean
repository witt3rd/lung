import Lung.OrchestrateJudge
/-! # The judge port against the mock decision server

The server is `scripts/mock-decisions.py` (a mock of a PROVIDER: it decides nothing), started per case with a script, on a port of its own. Checked: a confident high answer is `progressing`, a confident low one is `stuck`,
an answer in the band between them is `unavailable`, and so are an HTTP 500, a body that is not JSON and no key at all (no call is made). The suite shows it can fail: a port that fails OPEN (an unreachable judge
becomes `progressing`) and one that swaps the two confident answers are each caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateJudgeCheck
open VbmOrchestrator Lung.OrchestrateJudge

def same (a b : Event) : Bool := toString (repr a) == toString (repr b)

/-- Run `act` against a mock decision server playing `script`; the server is stopped whatever happens. -/
def withMock {α : Type} (script : String) (act : String → IO α) : IO α := do
  let child ← IO.Process.spawn { cmd := "python3", args := #["scripts/mock-decisions.py", "0", script], stdout := .piped, stdin := .null }
  try
    let line ← child.stdout.getLine
    act s!"http://127.0.0.1:{((line.trimAscii.toString.splitOn " ").getD 1 "")}/decisions"
  finally
    child.kill
    let _ ← child.wait

def failures (ask : Lung.OrchestrateJudge.Config → String → Nat → Feedback → Nat → IO Event) : IO (List String) := do
  let mut bad : List String := []
  let fb := Feedback.checks "tests failed: X\nsecond line"
  let cfg (url : String) (key : String := "k") : Lung.OrchestrateJudge.Config := { model := "m", url, key, bound := 5000 }
  let run (script : String) (key : String := "k") : IO Event := withMock script fun url => ask (cfg url key) "the task" 2 fb 4495500000
  let expect (what : String) (e : Event) (want : JudgeAnswer) : IO (List String) :=
    pure (if same e (.judged want) then [] else [s!"{what}: {repr e}, not {repr (Event.judged want)}"])
  bad := bad ++ (← expect "a confident high answer" (← run "{\"answers\":[{\"progress\":0.95,\"success\":0.95}],\"replies\":[{}]}") .progressing)
  bad := bad ++ (← expect "a confident low answer" (← run "{\"answers\":[{\"progress\":0.05,\"success\":0.05}],\"replies\":[{}]}") .stuck)
  bad := bad ++ (← expect "an answer in the band between" (← run "{\"answers\":[{\"progress\":0.5,\"success\":0.5}],\"replies\":[{}]}") .unavailable)
  bad := bad ++ (← expect "an HTTP 500" (← run "{\"replies\":[{\"status\":500,\"body\":\"{}\"}]}") .unavailable)
  bad := bad ++ (← expect "a body that is not JSON" (← run "{\"replies\":[{\"status\":200,\"body\":\"not json\"}]}") .unavailable)
  bad := bad ++ (← expect "no key" (← run "{\"answers\":[{\"progress\":0.95,\"success\":0.95}],\"replies\":[{}]}" "") .unavailable)
  pure bad

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← failures ask
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-judge] {l}"
    bad := bad + 1
  let failOpen (c : Lung.OrchestrateJudge.Config) (t : String) (r : Nat) (fb : Feedback) (s : Nat) : IO Event := do
    match ← ask c t r fb s with
    | .judged .unavailable => pure (.judged .progressing)
    | e => pure e
  if (← failures failOpen).isEmpty then IO.eprintln "[orchestrate-judge] a port that fails open passes (the suite cannot fail)"; bad := bad + 1
  let swapped (c : Lung.OrchestrateJudge.Config) (t : String) (r : Nat) (fb : Feedback) (s : Nat) : IO Event := do
    match ← ask c t r fb s with
    | .judged .progressing => pure (.judged .stuck)
    | .judged .stuck => pure (.judged .progressing)
    | e => pure e
  if (← failures swapped).isEmpty then IO.eprintln "[orchestrate-judge] a port that swaps the two answers passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateJudgeCheck
