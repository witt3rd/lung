import LeanJson.Compat
import Lung.DispatchRunCli
import Lung.DispatchRunCheck
/-! # `lung-dispatch run` against a fake queue and fake workers

The spec is real JSON, the queue a fake psql that logs its calls (the finish's body is a `-v` variable), the workers shell scripts. Checked: a worker that prints the typed report and its own numbers is finished ONCE with the event the spec composes (`landed`/`verified`, the
commit and the landed commit as seven characters, the exact spend, the static facts of `base` carried) and the same event is kept as the summary; a typed stop keeps its kind and a number the worker did not print is `null`, not zero; a `base` that claims `landed` cannot make a blocked
worker landed (the event's own keys overwrite it); a spec missing a field is refused with exit 2. Test code: not part of what `lung-agent` executes. -/
namespace Lung.DispatchRunCliCheck
open LeanJson.Compat Lung.DispatchRunCheck

def landedLine : String := "{\"outcome\":{\"outcome\":\"done\",\"citations\":[]},\"landed\":\"abcdef0123456789\",\"commit\":\"1234567890abcdef\",\"spent\":4495500000,\"rounds\":1,\"calls\":3,\"promptTokens\":39285,\"cachedTokens\":0}"
def stopLine : String := "{\"outcome\":{\"outcome\":\"blocked\",\"kind\":\"unpriced\",\"reason\":\"a cost cannot be known\",\"citations\":[]},\"landed\":null}"

def baseJson : Json := Json.mkObj [("id", "lung-x"), ("host", "h1"), ("project", "lung"), ("what", "a thing"), ("branch", "agent/lung-x")]

def specJson (dir worker : String) (base : Json := baseJson) : Json :=
  Json.mkObj [("queue", "pool"), ("msg", 7), ("gen", 2), ("lease", 120), ("beatMs", 150), ("pollMs", 20), ("killAfterMs", 2000), ("deadlineMs", Json.null),
    ("worker", Json.mkObj [("command", Json.arr #["sh", "-c", worker]), ("cwd", dir), ("env", Json.mkObj []), ("pidFile", s!"{dir}/pid"), ("reportFile", s!"{dir}/report.json")]), ("base", base), ("summaryFile", s!"{dir}/summary.json")]

def connOf (dir : String) : Lung.PoolQueue.Conn :=
  { psql := #[s!"{dir}/psql"], env := #[("LOGF", some s!"{dir}/log"), ("RENEW", some "t"), ("FINISH", some "t")] }

def run (dir : String) (spec : Json) : IO (UInt32 × String × String) := do
  IO.FS.writeFile s!"{dir}/spec.json" spec.compress
  let rc ← Lung.DispatchRunCli.main (connOf dir) [s!"{dir}/spec.json"]
  pure (rc, (← (IO.FS.readFile s!"{dir}/summary.json") <|> pure ""), (← (IO.FS.readFile s!"{dir}/log") <|> pure ""))

def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  -- (a) landed: the event, carried facts, one finish, the summary
  withScratch fun dir => do
    let (rc, summary, log) ← run dir (specJson dir s!"sleep 0.4; echo '{landedLine}' > \"$LUNG_REPORT_FILE.tmp\" && mv \"$LUNG_REPORT_FILE.tmp\" \"$LUNG_REPORT_FILE\"")
    if rc != 0 then note s!"(a) exit {rc}"
    match Json.parse summary with
    | .error e => note s!"(a) the summary is not JSON: {e}"
    | .ok ev =>
      let s (k : String) : Option String := (field ev k).bind fun v => v.getStr?.toOption
      let n (k : String) : Option Nat := (field ev k).bind fun v => v.getNat?.toOption
      if s "outcome" != some "landed" || s "kind" != some "verified" then note s!"(a) the event says {s "outcome"}/{s "kind"}"
      if s "landedSha" != some "abcdef0" || s "sha" != some "1234567" then note s!"(a) the commits are {s "landedSha"} and {s "sha"}"
      if n "spentPico" != some 4495500000 || n "calls" != some 3 || n "rounds" != some 1 || n "promptTokens" != some 39285 then note "(a) the worker's numbers were not carried"
      if s "id" != some "lung-x" || s "host" != some "h1" || s "project" != some "lung" || s "branch" != some "agent/lung-x" then note "(a) the static facts of base were not carried"
      if (field ev "orchestrated").bind (·.getBool?.toOption) != some true then note "(a) the event does not say it was orchestrated"
      if (n "wallS").isNone then note "(a) the event has no wall time"
    if count log "lung.finish" != 1 then note s!"(a) finished {count log "lung.finish"} times"
    unless has log "\"outcome\":\"landed\"" && has log "lung-x" do note "(a) the finish did not carry the event"
    if count log "lung.renew" < 2 then note "(a) the lease was not renewed while the worker ran"
  -- (b) a typed stop keeps its kind; a number the worker did not print is null, not zero
  withScratch fun dir => do
    let (_, summary, _) ← run dir (specJson dir s!"echo '{stopLine}' > \"$LUNG_REPORT_FILE\"")
    match Json.parse summary with
    | .error e => note s!"(b) the summary is not JSON: {e}"
    | .ok ev =>
      if (field ev "outcome").bind (·.getStr?.toOption) != some "blocked" || (field ev "kind").bind (·.getStr?.toOption) != some "unpriced" then note s!"(b) the stop reads as {ev.compress}"
      if (field ev "spentPico") != some Json.null then note "(b) a number the worker did not print is not null"
      if (field ev "landedSha") != some Json.null then note "(b) a blocked item has a landed commit"
  -- (c) a base that claims landed cannot make a blocked worker landed
  withScratch fun dir => do
    let forged := Json.mkObj [("id", "lung-x"), ("outcome", "landed"), ("kind", "verified"), ("landedSha", "forged0")]
    let (_, summary, _) ← run dir (specJson dir s!"echo '{stopLine}' > \"$LUNG_REPORT_FILE\"" forged)
    match Json.parse summary with
    | .error e => note s!"(c) the summary is not JSON: {e}"
    | .ok ev =>
      if (field ev "outcome").bind (·.getStr?.toOption) != some "blocked" || (field ev "landedSha") != some Json.null then note s!"(c) a forged base changed the outcome: {ev.compress}"
  -- (d) a spec missing a field is refused
  withScratch fun dir => do
    let bad := match specJson dir "true" with | .obj o => Json.mkObj (o.toList.filter (·.1 ≠ "queue")) | j => j
    let (rc, _, _) ← run dir bad
    if rc != 2 then note s!"(d) a spec with no queue exited {rc}, not 2"
  let bad ← badR.get
  unless bad.isEmpty do for l in bad do IO.eprintln s!"[dispatch-run-cli] {l}"
  pure (if bad.isEmpty then 0 else 1)

end Lung.DispatchRunCliCheck
