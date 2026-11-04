import LungSpec
import Lean.Data.Json
/-! # `scripts/land`'s decisions, replayed through the spec (agentic-delta-proofs section 8: model vs implementation)

`LungSpec.Lander.step` is the proved decision logic; `scripts/land` is the shell that performs it. This suite is the conformance between the two:
`scripts/land` appends one JSON line per decision (`{"event":..,"action":..}`, `land.decisions.jsonl`), and `replay` feeds the events to `step`
in order and fails at the first line whose logged action is not the one the spec returns (events that are the world's, `observe`, `main_ci`,
`revert_done`, carry no action and are only applied). The suite carries a log the spec accepts (every action and refusal) and mutated copies
that it must reject, so it can fail; `lung-check --replay-land FILE` replays a real log (`scripts/test_land.sh` does, on the log the real script
wrote, and on a mutated copy). What is proved is the logic; what is trusted is that the script does what it logs. Test code: not part of `lung-agent`. -/
namespace Lung.LanderCheck
open Lean LungSpec.Lander

def actName : Action → String
  | .acquire _ => "acquire" | .land _ => "land" | .freeze => "freeze" | .revert => "revert" | .release => "release" | .noop => "noop"
  | .refuse .busy => "refuse:busy" | .refuse .frozen => "refuse:frozen" | .refuse .tier1Failed => "refuse:tier1Failed" | .refuse .unexpected => "refuse:unexpected"

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def bool (j : Json) (k : String) : Except String Bool := j.getObjValAs? Bool k

def parseSub (j : Json) : Except String Submission := do
  let cert ← match j.getObjVal? "cert" with
    | .ok .null | .error _ => pure none
    | .ok c => pure (some (⟨← str c "base", ← str c "diff", ← bool c "pass", []⟩ : Certificate))
  pure ⟨← str j "id", ← str j "base", ← str j "head", ← str j "diff", cert, ← bool j "fix"⟩

def parseEvent (j : Json) : Except String Event := do
  match ← str j "event" with
  | "submit" => return .submit (← parseSub j)
  | "tier1" => return .tier1 (← str j "id") (← bool j "pass")
  | "main_ci" => return .mainCI (← bool j "pass")
  | "landed" => return .landed (← str j "sha")
  | "revert_done" => return .revertDone (← str j "sha")
  | "observe" => return .observe (← str j "sha")
  | "abort" => return .abort
  | e => throw s!"unknown event {e}"

/-- Replay the lines; `ok n` when all n conform, else the first line that does not, and why. -/
def replay (lines : List String) : Except String Nat := do
  let mut s := init ""
  let mut n := 0
  for l in lines do
    if l.trimAscii.isEmpty then continue
    n := n + 1
    let j ← (Json.parse l).mapError fun e => s!"line {n}: not JSON ({e})"
    let e ← (parseEvent j).mapError fun e => s!"line {n}: {e}"
    let (s', a) := step s e
    if let .ok logged := str j "action" then
      if logged != actName a then throw s!"line {n}: the script did `{logged}`, the spec says `{actName a}` ({l})"
    s := s'
  return n

def sub (id : String) (cert : String := "null") (fix : String := "false") : String :=
  s!"\"id\":\"{id}\",\"base\":\"m0\",\"head\":\"{id}h\",\"diff\":\"{id}d\",\"cert\":{cert},\"fix\":{fix}"

/-- A log the spec accepts: every path (certified fast-forward, delta check, busy, failed check, freeze, frozen refusal, fix landing, revert, abort). -/
def good : List String := [
  s!"\{\"event\":\"observe\",\"sha\":\"m0\"}", s!"\{\"event\":\"submit\",{sub "a" "{\"base\":\"m0\",\"diff\":\"ad\",\"pass\":true}"},\"action\":\"land\"}",
  s!"\{\"event\":\"landed\",\"sha\":\"m1\",\"action\":\"release\"}",
  s!"\{\"event\":\"observe\",\"sha\":\"m1\"}", s!"\{\"event\":\"submit\",{sub "b"},\"action\":\"acquire\"}",
  s!"\{\"event\":\"submit\",{sub "c"},\"action\":\"refuse:busy\"}",
  s!"\{\"event\":\"tier1\",\"id\":\"b\",\"pass\":true,\"action\":\"land\"}", s!"\{\"event\":\"landed\",\"sha\":\"m2\",\"action\":\"release\"}",
  s!"\{\"event\":\"observe\",\"sha\":\"m2\"}", s!"\{\"event\":\"submit\",{sub "d"},\"action\":\"acquire\"}",
  s!"\{\"event\":\"tier1\",\"id\":\"d\",\"pass\":false,\"action\":\"refuse:tier1Failed\"}",
  s!"\{\"event\":\"main_ci\",\"pass\":false}", s!"\{\"event\":\"submit\",{sub "e"},\"action\":\"refuse:frozen\"}",
  s!"\{\"event\":\"submit\",{sub "f" "null" "true"},\"action\":\"acquire\"}", s!"\{\"event\":\"abort\",\"action\":\"release\"}",
  s!"\{\"event\":\"submit\",{sub "f" "null" "true"},\"action\":\"acquire\"}",
  s!"\{\"event\":\"tier1\",\"id\":\"f\",\"pass\":true,\"action\":\"land\"}", s!"\{\"event\":\"landed\",\"sha\":\"m3\",\"action\":\"release\"}",
  s!"\{\"event\":\"main_ci\",\"pass\":false}", s!"\{\"event\":\"revert_done\",\"sha\":\"m4\"}",
  s!"\{\"event\":\"submit\",{sub "g"},\"action\":\"acquire\"}", s!"\{\"event\":\"observe\",\"sha\":\"m5\"}",
  s!"\{\"event\":\"submit\",{sub "g"},\"action\":\"acquire\"}"]

/-- Mutants of `good`: each must be rejected (line index, replacement; `none` deletes the line). -/
def mutants : List (String × Nat × Option String) := [
  ("a failed check lands", 10, some (good[10]!.replace "refuse:tier1Failed" "land")),
  ("a passed check is not a landing", 6, some (good[6]!.replace "land" "release")),
  ("a frozen main is not refused", 12, some (good[12]!.replace "refuse:frozen" "acquire")),
  ("the red verdict is missing", 11, none),
  ("landing without a verdict", 6, none),
  ("a stale certificate is landed without a check", 1, some (good[1]!.replace "\"m0\"" "\"mX\"")),
  ("a second writer is granted", 5, some (good[5]!.replace "refuse:busy" "acquire")),
  ("main moved under the holder and nothing revoked it", 21, none),
  ("the same landing twice", 7, some (good[7]! ++ "\n" ++ good[7]!)),
  ("an unknown event", 0, some (good[0]!.replace "observe" "teleport"))]

def apply (m : Nat × Option String) : List String :=
  (good.zipIdx.flatMap fun (l, i) => if i == m.1 then (m.2.map (·.splitOn "\n")).getD [] else [l])

def selfTest : IO UInt32 := do
  let mut bad := 0
  match replay good with
  | .ok n => IO.println s!"land replay: a {n}-line log of every path conforms to the spec; {mutants.length} mutants must be rejected"
  | .error e => IO.eprintln s!"[land] the good log is rejected: {e}"; bad := bad + 1
  for (name, i, r) in mutants do
    if (replay (apply (i, r))).toBool then IO.eprintln s!"[land] mutant accepted: {name}"; bad := bad + 1
  if bad == 0 then IO.println s!"land replay: all {mutants.length} mutants rejected: ok"
  return if bad == 0 then 0 else 1

/-- `lung-check --replay-land FILE`: replay a real log. -/
def replayFile (path : String) : IO UInt32 := do
  match replay ((← IO.FS.readFile path).splitOn "\n") with
  | .ok n => IO.println s!"land replay: {n} decisions of {path} conform to LungSpec.Lander.step"; return 0
  | .error e => IO.eprintln s!"land replay: {e}"; return 1

end Lung.LanderCheck
