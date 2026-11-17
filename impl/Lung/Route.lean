
import Lean.Data.Json
import LungSpec
import LungSpec.RouteRead
import Lung.Http
import Lung.Judge
/-! `lung-agent route ITEM-JSON-FILE`: the router at claim time (decisions 0030 section 4 and 0034), the truth table of
`LungSpec.RouteRun` over the two questions of `LungSpec.RouteQuestions`.

What is the spec's, and not this file's: the item's own words and the state the questions are asked about
(`RouteRun.stateOfItem`, which cuts the harness's own clause), the item's explicit fields (`RouteRun.explicitOf`), the two
questions on the wire (`RouteRun.questions`), the judge's reply read back as `Route.Answers` (`RouteRun.answersOf`), the
host's registry from its profile (`RouteRun.hostOf`, `RouteRun.registryOf`), the decision and the route
(`RouteRun.route`, through `Route.decide` and `Route.plan`) and the ONE line (`RouteRun.line`). This file only moves
bytes: it reads the item and the host profile, sends the request through the one HTTP path this repository has
(`Lung.httpPost`, `substrate/http.c`: no new C), and prints the line. What it reads from a text and what it answers to each
result (`LungSpec.RouteRead`: the item stage, the host stage, the profile's path, the request, the reply read back, the
command's output and every refusal's words) is the spec's too.

**It never throws, and a failed judgement is the default.** No key, no network, a non-200 answer, a timeout, a reply the
wire refuses: the answers are the fail-closed `RouteRun.answersOf` of a reply with no answers, so both fields take the
host's configured default and the line says `default` for them (`LungSpec.Route.decide_class_failed`). The command exits 0
whenever the router could answer at all, whatever the judgement said.

Its refusals are configuration and item errors, exit 2 with one line on stderr and nothing routed: a host profile that
spells no `classes` object or no readable `route_default_class`/`route_default_level` (a host that cannot say what a failed
judgement falls back on has no router), an item that is not JSON, has no `intent`, or names a `route_class`/
`route_reasoning` its ladder does not hold, and a registry that serves no class at or above the decided one for that level.
`pool/claim` reads that exit code as typed data and keeps the route the profile configures, recorded as `default`.

The environment this file reads, and nothing else: `LUNG_HOST_PROFILE` (the profile: `classes`,
`route_default_class`, `route_default_level`), `LUNG_JUDGE_URL`, `LUNG_JUDGE_MODEL`, `OPENROUTER_API_KEY` and
`LUNG_JUDGE_TIMEOUT_MS` (the last is `impl/Lung/Judge.lean`'s, reused here: the silence deadline of one call, named in
`docs/limits.md`). No audit record is appended to `judgments.jsonl`: the pool records the whole decision in the item's
outcome event, where a calibration reads it beside the run it routed. -/
open Lean LungSpec

namespace Lung.Route

/-- **The one call**: the request body posted through the one HTTP path; the reply read back by the spec (`RouteRead.parseReply`).
`none` on a transport failure, a TLS refusal or a non-2xx status (`Lung.httpPost`'s contract). -/
def ask (url key body : String) (timeoutMs : UInt32) : IO (Option Json) := do
  try
    let reply ← Lung.httpPost url key body timeoutMs
    return RouteRead.parseReply reply
  catch _ => return none

/-- **`lung-agent route ITEM-JSON-FILE`**: the item and the host profile in; ONE JSON line out, or the refusal (exit 2,
one line on stderr, nothing routed). -/
def run (itemFile : String) : IO UInt32 := do
  let say (o : LungSpec.CliPlan.Output) : IO UInt32 := Lung.Judge.emit o
  -- the item: its own words, and the two fields it may name itself
  let itemText ← Lung.Judge.readText? itemFile
  match RouteRead.itemStage itemFile itemText with
  | .error o => say o
  | .ok (state, explicit) =>
    -- the host's profile: the registry (data) and the two fallbacks a failed judgement takes
    let profPath := RouteRead.profilePath (← IO.getEnv "LUNG_HOST_PROFILE") (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
    let profText ← Lung.Judge.readText? profPath
    match RouteRead.hostStage profPath profText with
    | .error o => say o
    | .ok host =>
      -- the judgement: a call that cannot be made is the fail-closed one (both fields `none`: the configured defaults)
      let some bound := Lung.Judge.deadline (← Lung.Judge.timeoutMs)
        | return ← say RouteRead.usage
      let model := (← IO.getEnv "LUNG_JUDGE_MODEL").getD Lung.Judge.defaultModel
      let url := (← IO.getEnv "LUNG_JUDGE_URL").getD Lung.Judge.defaultUrl
      let key := (← IO.getEnv "OPENROUTER_API_KEY").getD ""
      let reply ← match RouteRead.askBody key model state with
        | some body => ask url key body bound
        | none => pure none
      say (RouteRead.finish host explicit (RouteRead.answersOfReply reply))

end Lung.Route
