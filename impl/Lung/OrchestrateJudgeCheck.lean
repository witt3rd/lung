import Lung.OrchestrateJudge
import LungSpec.JudgeShadow
/-! # The judge port against the mock decision server

The server is `scripts/mock-decisions.py` (a mock of a PROVIDER: it decides nothing), started per case with a script, on a port of its own. Checked: a confident high answer is `progressing`, a confident low one is `stuck`,
and an answer in the band between them, an HTTP 500, a body that is not JSON and no key at all (no call is made) all fail toward waiting (`progressing`, `LungSpec.OrchWait`).

**The shadow** (`LungSpec.JudgeShadow`) is checked against `scripts/mock_llm.py`'s decisions endpoint, over HTTP: with the profile's model set, the shadow record is written with the decoded values (millionths) beside the Judge's answer; a malformed answer is a record with `refused` set; a hung connection is recorded as refused within the bound; and in each the event is the Judge's alone, also when the shadow says the opposite. With the model absent no shadow call is made at all and no shadow line is written. Two mutants must fail every such case: a combine that lets the shadow decide, and a port that calls the shadow although it is off. The suite shows it can fail: a port that fails CLOSED (an unreachable judge
becomes `stuck`) and one that swaps the two confident answers are each caught. Test code: not part of what `lung-agent` executes. -/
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
  bad := bad ++ (← expect "an answer in the band between" (← run "{\"answers\":[{\"progress\":0.5,\"success\":0.5}],\"replies\":[{}]}") .progressing)
  bad := bad ++ (← expect "an HTTP 500" (← run "{\"replies\":[{\"status\":500,\"body\":\"{}\"}]}") .progressing)
  bad := bad ++ (← expect "a body that is not JSON" (← run "{\"replies\":[{\"status\":200,\"body\":\"not json\"}]}") .progressing)
  bad := bad ++ (← expect "no key" (← run "{\"answers\":[{\"progress\":0.95,\"success\":0.95}],\"replies\":[{}]}" "") .progressing)
  pure bad

/-- Run `act` against `scripts/mock_llm.py` playing `script` (its decisions endpoint), with a log of the calls it received; the server is stopped whatever happens. `act` gets the endpoint's URL and the log's path. -/
def withLlmMock {α : Type} (script : String) (act : String → String → IO α) : IO α := do
  let dir ← IO.FS.createTempDir
  let log := s!"{dir}/mock.log"
  IO.FS.writeFile log ""
  let child ← IO.Process.spawn { cmd := "python3", args := #["scripts/mock_llm.py", "0", script], env := #[("MOCK_LOG", some log)], stdout := .piped, stdin := .null }
  try
    let line ← child.stdout.getLine
    act s!"http://127.0.0.1:{((line.trimAscii.toString.splitOn " ").getD 1 "")}/api/alpha/decisions" log
  finally
    child.kill
    let _ ← child.wait
    IO.FS.removeDirAll dir

def has (hay needle : String) : Bool := (hay.splitOn needle).length > 1

/-- The shadow's cases: `ask` is the port under test. Each case asserts the event is the Judge's own, and what the trail and the mock's log show of the shadow. -/
def shadowFailures (ask : Lung.OrchestrateJudge.Config → String → Nat → Feedback → Nat → IO Event) : IO (List String) := do
  let badRef ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badRef.modify (· ++ [m])
  let fb := Feedback.checks "tests failed: X\nsecond line"
  let tmp ← IO.FS.createTempDir
  try
    let trailN := ← IO.mkRef 0
    -- one case: the mock's script, the config's shadow setting, the event wanted; returns the trail's text, the mock's log and the milliseconds the ask took
    let run (script : String) (model : Option String) (want : JudgeAnswer) (what : String) : IO (String × String × Nat) := do
      let n ← trailN.modifyGet fun n => (n, n + 1)
      let trail := s!"{tmp}/trail-{n}.jsonl"
      withLlmMock script fun url log => do
        let cfg : Lung.OrchestrateJudge.Config := { model := "m", url, key := "k", bound := 5000, trail := some trail, shadowModel := model, shadowBound := 400 }
        let t0 ← IO.monoMsNow
        let e ← ask cfg "the task" 2 fb 4495500000
        let ms := (← IO.monoMsNow) - t0
        let tr ← (IO.FS.readFile trail) <|> pure ""
        let lg ← IO.FS.readFile log
        unless same e (.judged want) do note (s!"{what}: the event is {repr e}, not the Judge's {repr (Event.judged want)}")
        pure (tr, lg, ms)
    -- A: an answer in the band, the Judge confident high: the record carries the decoded millionths, the event is the Judge's
    let (tr, lg, _) ← run "{\"decisions\":{\"progress\":0.95}}" (some "shadow-m") .progressing "A (the shadow in the band)"
    unless has tr "\"shadow\":{" && has tr "\"converging_millionths\":330000" && has tr "\"cause\":\"environment_or_load\"" && has tr "\"the_change\":80000" && has tr "\"cost_pico\":16300000" && has tr "\"refused\":null" && has tr "\"would_decide\":\"abstain\"" && has tr "\"judge\":\"progressing\"" do
      note (s!"A: the shadow record is not written with the decoded values: {tr}")
    unless has lg "decisions asked=progress\n" && has lg "decisions asked=cause,converging\n" do note (s!"A: the mock did not see one Judge call and one shadow call: {lg}")
    unless has tr "\"round\":{" && has tr "\"feedback_kind\":\"checksFailed\"" && has tr "\"spent_pico\":4495500000" && has tr "\"reading\":\"progressing\"" && has tr "\"event\":\"progressing\"" && has tr "\"decision_model\":{" && has tr "\"reading\":\"unsettled\"" do
      note (s!"A: the round record lacks the feedback kind, the spend, the readings or the event: {tr}")
    -- B: the Judge confident low and the shadow confident high: the event is still the Judge's `stuck`
    let (tr, _, _) ← run "{\"decisions\":{\"progress\":0.05,\"shadow\":{\"answers\":{\"converging\":{\"type\":\"noul\",\"noul\":0.9},\"cause\":{\"type\":\"choice\",\"choice\":\"unclear\",\"probabilities\":{\"the_change\":0.1,\"environment_or_load\":0.1,\"unclear\":0.8},\"confidence\":0.5}}}}}" (some "shadow-m") .stuck "B (the shadow says progressing, the Judge stuck)"
    unless has tr "\"would_decide\":\"progressing\"" && has tr "\"judge\":\"stuck\"" do note (s!"B: the record does not show the two opposite answers: {tr}")
    -- C: a malformed shadow answer: a record with `refused` naming the field, the event the Judge's
    let (tr, _, _) ← run "{\"decisions\":{\"progress\":0.95,\"shadow\":{\"mode\":\"malformed\"}}}" (some "shadow-m") .progressing "C (a malformed shadow answer)"
    unless has tr "\"refused\":\"answers.converging.noul: missing\"" || has tr "\"refused\":\"answers.converging" do note (s!"C: a malformed answer is not recorded as refused, naming the field: {tr}")
    unless has tr "\"would_decide\":\"stuck\"" && has tr "\"converging_millionths\":null" do note (s!"C: a refused record carries numbers or does not fail closed: {tr}")
    -- D: an HTTP error
    let (tr, _, _) ← run "{\"decisions\":{\"progress\":0.95,\"shadow\":{\"mode\":\"status\",\"status\":500}}}" (some "shadow-m") .progressing "D (the shadow endpoint fails)"
    unless has tr "\"refused\":\"reply: no reply\"" do note (s!"D: an HTTP error is not recorded as refused: {tr}")
    -- E: a hung shadow call: recorded as refused, and the ask ends within the bound (400 ms of silence), not after the mock's 3 s
    let (tr, _, ms) ← run "{\"decisions\":{\"progress\":0.95,\"shadow\":{\"mode\":\"timeout\",\"delay_ms\":3000}}}" (some "shadow-m") .progressing "E (the shadow call hangs)"
    unless has tr "\"refused\":\"reply: no reply\"" do note (s!"E: a timeout is not recorded as refused: {tr}")
    if ms > 2500 then note (s!"E: the ask took {ms} ms: the shadow call is not bounded")
    -- F: the key absent: no shadow call at all, no shadow line, the event unchanged
    let (tr, lg, _) ← run "{\"decisions\":{\"progress\":0.95}}" none .progressing "F (the shadow is off)"
    if has lg "converging" || has lg "asked=cause" then note (s!"F: the shadow is off and the mock saw a shadow call: {lg}")
    if has tr "shadow" then note (s!"F: the shadow is off and the trail holds a shadow line: {tr}")
    unless has tr "\"set\":\"orchestrator\"" do note (s!"F: the Judge's own record is missing: {tr}")
    unless has tr "\"round\":{" && has tr "\"decision_model\":null" do note (s!"F: the shadow is off and the round record is missing or names a decision model: {tr}")
    -- G: the Judge's answer is IN THE BAND: the event is `progressing` (`OrchWait`) and the record says `unsettled` with its probability, not `unreached`
    let (tr, _, _) ← run "{\"decisions\":{\"progress\":0.5}}" none .progressing "G (an answer in the band)"
    unless has tr "\"reading\":\"unsettled\"" && has tr "\"permille\":500" && has tr "\"would_decide\":\"stuck\"" do note (s!"G: an answer in the band is not recorded as unsettled with its probability: {tr}")
  finally
    IO.FS.removeDirAll tmp
  badRef.get

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← failures ask
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-judge] {l}"
    bad := bad + 1
  let failClosed (c : Lung.OrchestrateJudge.Config) (t : String) (r : Nat) (fb : Feedback) (s : Nat) : IO Event := do
    match ← ask c t r fb s with
    | .judged .progressing => pure (.judged .stuck)
    | e => pure e
  if (← failures failClosed).isEmpty then IO.eprintln "[orchestrate-judge] a port that fails closed passes (the suite cannot fail)"; bad := bad + 1
  let swapped (c : Lung.OrchestrateJudge.Config) (t : String) (r : Nat) (fb : Feedback) (s : Nat) : IO Event := do
    match ← ask c t r fb s with
    | .judged .progressing => pure (.judged .stuck)
    | .judged .stuck => pure (.judged .progressing)
    | e => pure e
  if (← failures swapped).isEmpty then IO.eprintln "[orchestrate-judge] a port that swaps the two answers passes (the suite cannot fail)"; bad := bad + 1
  let honestShadow ← shadowFailures ask
  unless honestShadow.isEmpty do
    for l in honestShadow do IO.eprintln s!"[orchestrate-judge] {l}"
    bad := bad + 1
  -- the mutants: a port that lets the shadow's answer decide, and one that calls the shadow although it is off
  let shadowDecides (c : Lung.OrchestrateJudge.Config) (t : String) (r : Nat) (fb : Feedback) (s : Nat) : IO Event :=
    askWith (fun _ d => match d with
      | .ok a => (match LungSpec.JudgeShadow.verdictOf LungSpec.JudgeShadow.Thresholds.default a with
        | .progressing => .progressing | .stuck => .stuck | .abstain => .unavailable)
      | .refused _ => .stuck) c t r fb s
  if (← shadowFailures shadowDecides).isEmpty then IO.eprintln "[orchestrate-judge] a port that lets the shadow decide passes (the shadow cases cannot fail)"; bad := bad + 1
  let alwaysOn (c : Lung.OrchestrateJudge.Config) (t : String) (r : Nat) (fb : Feedback) (s : Nat) : IO Event :=
    ask { c with shadowModel := some (c.shadowModel.getD "forced") } t r fb s
  if (← shadowFailures alwaysOn).isEmpty then IO.eprintln "[orchestrate-judge] a port that calls the shadow although it is off passes (the shadow cases cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateJudgeCheck
