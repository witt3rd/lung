
import LungSpec.CliPlan
import LungSpec.RouteRead
import Lung.Judge
/-! `lung-agent route ITEM-JSON-FILE`: the router at claim time (decisions 0030 section 4 and 0034), the truth table of
`LungSpec.RouteRun` over the two questions of `LungSpec.RouteQuestions`.

What is the spec's, and not this file's: the item's own words and the state the questions are asked about
(`RouteRun.stateOfItem`, which cuts the harness's own clause), the item's explicit fields (`RouteRun.explicitOf`), the two
questions on the wire (`RouteRun.questions`), the judge's reply read back as `Route.Answers` (`RouteRun.answersOf`), the
host's registry from its profile (`RouteRun.hostOf`, `RouteRun.registryOf`), the decision and the route
(`RouteRun.route`, through `Route.decide` and `Route.plan`) and the ONE line (`RouteRun.line`). This file only moves
bytes: it reads the item and the host profile, sends the request through the one judge call this repository has
(`Lung.Judge.send`, over `Lung.httpPost`, `substrate/http.c`: no new C), and prints the line. What it reads from a text and what it answers to each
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
open LungSpec

namespace Lung.Route

/-- **`lung-agent route ITEM-JSON-FILE`**: the item and the host profile in; ONE JSON line out, or the refusal (exit 2,
one line on stderr, nothing routed). -/
def run (itemFile : String) : IO UInt32 :=
  RouteRead.runM (fun n => (IO.getEnv n : IO (Option String))) Lung.Judge.readText?
    Lung.Judge.config Lung.Judge.send Lung.Judge.emit itemFile

end Lung.Route
