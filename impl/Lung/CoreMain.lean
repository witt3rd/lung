import Lung.Vars
import LungSpec.MeshPlan
import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Roles
import Lung.CopilotNet
import Lung.Instances
import Lung.Wake
import Lung.Judge
import Lung.Route
import LungSpec.SessionRound
/-! `lung-agent`: the interpreter over the proved machine, as an executable (decision 0007). One agent core; a role is a profile: a
list of tool ports, a system text and a gate, chosen by `LUNG_ROLE` (`chief`, `steward`, or a solo coder). The machine is the same
for all of them. Journal, recovery, steering, the finish gate: all in the machine. This file is the command line: the subcommands and the run. -/
open LungSpec LungSpec.System Lean

/-- What a command printed and the exit code it ends with (the spec's words: `LungSpec.CliPlan`). -/
def emit (o : LungSpec.CliPlan.Output) : IO UInt32 := do
  o.err.forM IO.eprintln
  o.out.forM IO.println
  pure o.exit.toUInt32

/-- `lung-agent --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. What is settled, and every line said, is the spec's
(`LungSpec.RecoverPlan.plan`); this reads the journal and performs the plan. -/
def recover (path : String) : IO UInt32 := do
  -- a run that already ended holds its outcome (`LungSpec.Outcome.record`): it is not resumed, whatever else is in flight, and no model is called. Read before the journal is opened for writing.
  let (_, ended) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  if let some o := LungSpec.Outcome.outcomeOf ended.toList then
    IO.println (LungSpec.Outcome.recoverEnded path o)
    return (LungSpec.Outcome.exitOf o).toUInt32
  let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path)
  let finish ← Lung.Instances.startBeat jr path
  let (lim, texts, evs, srcs) ← match Lung.Interp.rebuild entries with
    | .ok r => pure r
    | .error err => return ← emit (LungSpec.RecoverPlan.failedSay err)
  let vars ← Lung.Vars.load
  let route ← Lung.Models.resolve (← Lung.Models.thisKind) vars.get
  let setup ← setupFor lim vars
  let base := (← IO.getEnv "LUNG_BASE_URL").getD LungSpec.CliPlan.defaultBase
  let (env, p) ← buildEnv lim route base "" setup texts jr path srcs none (Lung.Spend.intentOf texts evs) vars.get
  -- the reminder state the journal holds (`LungSpec.Outcome.remindersOf`): a run that already recorded its one reminder gives no second one
  env.reminders.set (LungSpec.Outcome.remindersOf entries.toList)
  let t : Turn := replayHost p evs
  IO.eprintln (LungSpec.RecoverPlan.replayedSay evs.length path)
  let note ← Lung.Interp.put env "[interrupted: the process died while this call was in flight; it was not run again]"
  let (h, n) := LungSpec.RecoverPlan.handleOf note
  let plan := LungSpec.RecoverPlan.plan t h n
  plan.said.err.forM IO.eprintln
  let some settle := plan.drive | finish; pure 0
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t, queue := settle } report
  finish
  printMetrics env
  emit (LungSpec.RecoverPlan.endSay (← report.get))

/-- The principal's directory of chief state (`LUNG_CHIEF_DIR`, else under `HOME`, per project). -/
def chiefDir : IO System.FilePath := do
  let project ← natEnv "LUNG_PROJECT" 1
  pure ((← IO.getEnv "LUNG_CHIEF_DIR").getD ((← IO.getEnv "HOME").getD "." ++ s!"/.lung/chief/{project}"))

/-- The run (the default command): one prompt, to the machine, to its report. -/
def runPrompt (prompt : String) : IO UInt32 := do
  let base := (← IO.getEnv "LUNG_BASE_URL").getD LungSpec.CliPlan.defaultBase
  let vars ← Lung.Vars.load
  let route ← Lung.Models.resolve (← Lung.Models.thisKind) vars.get
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  IO.eprintln s!"[model] {route.describe}"
  let lim ← Lung.resolveLimits base key route.model route.copilot vars.get
  let jpath := (← vars.get "LUNG_JOURNAL").getD LungSpec.RoleSetup.defaultJournal
  let (jr, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced jpath) (some jpath) (fresh := true)
  let finish ← Lung.Instances.startBeat jr jpath
  let _ ← Lung.Instances.register (← Lung.Instances.home) (LungSpec.Mesh.indexName (← IO.getEnv "LUNG_INSTANCE") (← Lung.Models.thisKind).name) jpath (LungSpec.Instances.inboxOf (← vars.get "LUNG_INBOX") jpath)
  jr.append (.header lim.toJson.compress)          -- the limits first: a replay runs under the profile the run had
  let setup ← setupFor lim vars
  -- a fresh run starts with a clean namespace unless `LUNG_PY_RESUME` asks for the last one (`LungSpec.RoleSetup.staleNamespace`); `--recover` never clears it
  if let some sb := setup.sandbox then
    if let some stale := LungSpec.RoleSetup.staleNamespace (← IO.getEnv "LUNG_PY_RESUME") sb.cfg.store.toString then
      try IO.FS.removeFile stale catch _ => pure ()
  let crashN ← crashAfter
  let (env, p) ← buildEnv lim route base key setup #[] jr jpath [] crashN prompt vars.get
  let _ ← Lung.Interp.put env setup.sysText           -- handle 0, the stable prefix
  let t0 : Turn := { agent := agentInit p }
  let first ← Lung.Interp.put env prompt
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t0, queue := [(.deliver .owner ⟨1, first⟩, none)] } report
  finish
  printMetrics env
  match ← report.get with
  | some r =>
    IO.println s!"report from agent: {r}"
    -- under the session switch this process ended its ROUND, not the run: say so, and that the run's end is the harness's (`lung-agent close`)
    if env.session then IO.eprintln (LungSpec.SessionRound.roundEndSay jpath r)
    return 0
  | none => IO.eprintln "no report"; return 1

/-- `verify-journal`: check a journal's hash chain and its signature (fails closed); never run on a live run's journal. -/
def verifyJournal (path : String) : IO UInt32 := do
  let (entries, verdict) ← Lung.Jnl.inspect path
  emit (LungSpec.CliPlan.verifySay path entries.size verdict)

/-- `usage JOURNAL`: what each model call took (tokens, cache, model latency) and what the harness spent around it, read from the journal's per-call records
(`LungSpec.CallNumbers`: the reading, the totals and the table are the spec's). Read-only; never run on a live run's journal. -/
def usageJournal (path : String) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  for l in LungSpec.CallNumbers.render (LungSpec.CallNumbers.rows (LungSpec.CallNumbers.recsOf entries.toList)) do IO.println l
  return 0

/-- `outcome JOURNAL`: the typed outcome the run ended with, as ONE JSON line, read from the journal's own record by the spec's reader (`LungSpec.Outcome.outcomeOf`, the function `--recover` decides from);
a journal with no outcome record prints `{"outcome":"none"}` (a crash or a wall kill: a defined state, not a guess). Read-only; never run on a live run's journal. -/
def outcomeJournal (path : String) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  emit (LungSpec.CliPlan.outcomeSay (LungSpec.Outcome.outcomeOf entries.toList))

/-- `round-end JOURNAL`: the typed payload of the journal's LAST round end, as ONE JSON line — the outcome the round ended with
under the session switch (`LungSpec.SessionRound.endReportR` writes it), read here by the spec's reader for it
(`LungSpec.SessionRound.roundOutcomeOf`, one fold, `Outcome.decode`) and worded by `LungSpec.CliPlan.roundSay`; a journal with no
round end prints `{"outcome":"none"}`. Read-only, never on a live run's journal: a harness reads an item's LAST ROUND from it
(`pool/claim`'s `sessions` key, decision 0030). The fold is `LungSpec.SessionRound.roundOutcomeOf`'s, written out here because the
journal is read as I/O; that the two agree is `scripts/test_session.sh`'s and `scripts/test_pool_claim.sh`'s business, not a proof. -/
def roundEndJournal (path : String) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  -- the fold keeps the last round end that decodes; a journal with none is the defined state `none`, never a guess
  let last := entries.toList.foldl (fun acc e =>
    match e with
    | .record k j => if k = LungSpec.Session.roundKind then ((Lean.Json.parse j).toOption.bind LungSpec.Outcome.decode <|> acc) else acc
    | _ => acc) none
  emit (LungSpec.CliPlan.roundSay last)

/-- `close JOURNAL OUTCOME-JSON`: the HARNESS appends the run's end (`LungSpec.Outcome.record`) to a journal at a round end
(`LungSpec.SessionRound.closeVerdict` decides; this opens the journal as its writer and appends the record it names). A run that already
ended, a journal not at a round end and an outcome JSON that does not decode are refused, and nothing is written. -/
def closeJournal (path json : String) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  let log := entries.toList
  -- the record to append is the spec's decision (`closeRecord`: `some` exactly when it decided `closed`), and so are the words and the exit code
  if let some en := LungSpec.SessionRound.closeRecord log (some json) then
    let (jr, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path)
    jr.append en
    jr.release
  emit (LungSpec.SessionRound.closeOut path log (some json))

/-- The whole text of a file a command takes as its argument (`--message-file`, `--outcome-file`): `none` when it cannot be read, and
the caller refuses. Nothing is cut: the text is the file's every byte, which is what a failure's complete output is. -/
def readWhole (file : String) : IO (Option String) := do
  try
    let t ← IO.FS.readFile file
    return some t
  catch _ => return none

/-- `close JOURNAL --outcome-file PATH`: `closeJournal` with the JSON read WHOLE from a file (`LungSpec.Cli.closeOf`), so a failure's
text that a command line cannot hold is given exactly. An unreadable file is refused with one line and exit 2, and nothing is written. -/
def closeFile (path file : String) : IO UInt32 := do
  match ← readWhole file with
  | some json => closeJournal path json
  | none =>
    IO.eprintln s!"[close] the outcome file {file} cannot be read (nothing was written)"
    return 2


/-- `--continue JOURNAL --message TEXT`: wake the session by replaying its journal (`LungSpec.Session.wake`, the recovery's own `Interp.rebuild`
and `replayHost`), put the replayed turn back to `idle` (`LungSpec.SessionRound.resume`: a round end leaves the agent `done`), append the message as
ONE follow-up event from the commissioner with its intake id in the same journal record (`LungSpec.SessionRound.continueQueue`, so `intake` accepts it
exactly once), and run the machine on to the next round end or run end. A journal at a run end, a call in flight, and the switch being off are
refused before any model is called (`contVerdict`). -/
def continueSession (path message : String) : IO UInt32 := do
  let session := LungSpec.SessionRound.on (← IO.getEnv "LUNG_SESSION") ((← IO.getEnv "LUNG_REVIEWER") == some "1") true
  let (_, ended) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  -- refused before anything is opened for writing and before any model call, with the spec's words and exit code (`contRefusal`: `some` when refused)
  if let some refusal := LungSpec.SessionRound.contRefusal path session ended.toList then return ← emit refusal
  let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path)
  let finish ← Lung.Instances.startBeat jr path
  let (lim, texts, evs, srcs) ← match Lung.Interp.rebuild entries with
    | .ok r => pure r
    | .error err => return ← emit (LungSpec.RecoverPlan.failedSay err)
  let vars ← Lung.Vars.load
  let route ← Lung.Models.resolve (← Lung.Models.thisKind) vars.get
  let setup ← setupFor lim vars
  let base := (← IO.getEnv "LUNG_BASE_URL").getD LungSpec.CliPlan.defaultBase
  let (env, p) ← buildEnv lim route base "" setup texts jr path srcs none (Lung.Spend.intentOf texts evs) vars.get
  -- the reminder state the journal holds (`LungSpec.Outcome.remindersOf`): a run that already recorded its one reminder gives no second one
  env.reminders.set (LungSpec.Outcome.remindersOf entries.toList)
  let t : Turn := LungSpec.SessionRound.resume (replayHost p evs)
  IO.eprintln (LungSpec.RecoverPlan.replayedSay evs.length path)
  -- the message is one stored text, and one inbox item whose id is recorded with the event it admits (`continueId`: the journal's count and the text's hash)
  let payload ← Lung.Interp.put env message
  let (h, n) := LungSpec.RecoverPlan.handleOf payload
  let q := LungSpec.SessionRound.continueQueue srcs lim.admitCap (LungSpec.SessionRound.continueId (← jr.count) (hash message)) h n
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env { turn := t, queue := q } report
  finish
  printMetrics env
  match ← report.get with
  | some r =>
    IO.println s!"report from agent: {r}"
    if env.session then IO.eprintln (LungSpec.SessionRound.roundEndSay path r)
    pure 0
  | none => IO.eprintln "no report"; pure 1

/-- `--continue JOURNAL --message-file PATH`: `continueSession` with the message read WHOLE from a file (`LungSpec.Cli.contFile`). The
message a repair round is given is the lander's complete output, which a command line cannot hold (and whose newlines a shell
would eat); it is passed whole, and the store admits a long text as a pointer, never as a hole (`docs/limits.md`). An unreadable
file is refused with one line and exit 2, and no model is called. -/
def continueFile (path file : String) : IO UInt32 := do
  match ← readWhole file with
  | some msg => continueSession path msg
  | none =>
    IO.eprintln s!"[continue] the message file {file} cannot be read; no model call was made."
    return 2

/-- `review JOURNAL`: the reviewer run's typed result as ONE JSON line, read from the journal's own records by the spec's reader (`LungSpec.ReviewTool.verdictOfJournal`
and the review it decoded, `LungSpec.ReviewTool.verdictLine`): `{"verdict":"clean|notes|blocked|unreviewed","findings":[...]}`. A run that never made a valid report is
`unreviewed` — never an approval. Read-only; never run on a live run's journal. -/
def reviewJournal (path : String) : IO UInt32 := do
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  emit (LungSpec.CliPlan.reviewSay entries.toList)

/-- `watch`: a read-only view of a journal (no lock, never written), by instance id or path. -/
def watch (arg : String) (from_ : Nat) : IO UInt32 := do
  let path := LungSpec.Instances.journalOf (← Lung.Instances.list (← Lung.Instances.home)).toList arg
  let (_, entries) ← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) none (writer := false)
  emit (LungSpec.CliPlan.watchSay from_ entries.toList)

/-- `lung-agent ARGS`: the grammar is the spec's (`LungSpec.Cli.parse`) and so is the plan of the command (`LungSpec.CliPlan.plan`: the one effect it asks for, and the words and
exit code of it); this is the interpreter over the plan: it performs the effect that is set and prints what the spec worded. The principal's `grant` is reached only
with the acts the spec parsed. -/
def run (args : List String) : IO UInt32 := do
  -- `LUNG_CACHE` is a closed set (`LungSpec.CacheMark`): unset or empty for a route that needs no marker, `breakpoint` for one that does, and any other value is a usage error naming the
  -- set, refused here before any effect (never silently read as off). It is read where the other run settings are read, and the limits record which setting the run had.
  if let some line := LungSpec.CacheMark.verdict (← IO.getEnv LungSpec.CacheMark.var) then
    return ← emit { err := [line], exit := 2 }
  -- a money setting that cannot be read (decision 0032, `LUNG_SPEND=1`) is a usage error too: an allowance of zero, an
  -- allowance above the fuse, an amount that is not a decimal. Refused here, before any effect, so no run starts under a
  -- number nobody chose (`LungSpec.SpendRun.settingsOf`).
  if let some line := ← Lung.moneyRefusal (fun k => (IO.getEnv k : IO (Option String))) then
    return ← emit { err := [line], exit := 2 }
  let p := LungSpec.CliPlan.plan { profile := ← IO.getEnv LungSpec.Policy.profileVar, home := ← IO.getEnv "HOME" } (LungSpec.Cli.parse args)
  if let some path := p.recover then return ← recover path
  if let some prompt := p.prompt then return ← runPrompt prompt
  let mut out := p.said
  if let some kinds := p.models then
    for k in kinds do IO.println (LungSpec.CliPlan.modelLine k (← Lung.Models.resolve k).describe)
  if let some () := p.limits then
    let route ← Lung.Models.resolve (← Lung.Models.thisKind)
    let base := (← IO.getEnv "LUNG_BASE_URL").getD LungSpec.CliPlan.defaultBase
    let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
    out := LungSpec.CliPlan.limitsSay route.model route.copilot.isSome base (← Lung.resolveLimits base key route.model route.copilot).describe
  if let some path := p.verify then return ← verifyJournal path
  if let some path := p.numbers then return ← usageJournal path
  if let some path := p.outcome then return ← outcomeJournal path
  if let some path := p.roundEnd then return ← roundEndJournal path
  if let some path := p.review then return ← reviewJournal path
  if let some (path, json) := p.close then return ← closeJournal path json
  if let some (path, file) := p.closeOf then return ← closeFile path file
  if let some (path, msg) := p.cont then return ← continueSession path msg
  if let some (path, file) := p.contFile then return ← continueFile path file
  if let some (setName, stateFile) := p.judge then return ← Lung.Judge.run setName stateFile
  if let some itemFile := p.route then return ← Lung.Route.run itemFile
  if let some () := p.ls then return ← Lung.Instances.lsRows (← Lung.Instances.home)
  if let some () := p.wake then return ← Lung.Wake.run
  if let some id := p.retire then out := LungSpec.CliPlan.retireSay id (← Lung.Instances.retire (← Lung.Instances.home) id)
  if let some (id, why) := p.stop then
    out := LungSpec.CliPlan.stopSay id (match ← Lung.Instances.stop (← Lung.Instances.home) id why with | .ok _ => none | .error m => some m)
  if let some d := p.stopAll then
    let below ← match d with | some x => pure x | none => pure (← chiefDir).toString
    out := LungSpec.CliPlan.stopAllSay (← Lung.Instances.stopAll (← Lung.Instances.home) below)
  if let some (arg, from_) := p.watch then return ← watch arg from_
  -- the principal's channel (never run by an agent): log in, answer a held decision, be away, grant authority
  if let some prof := p.login then Lung.CopilotNet.login prof
  if let some (prof, path) := p.importPi then Lung.Copilot.importFromPi prof path
  if let some prof := p.authStatus then out := LungSpec.CliPlan.authStatusSay prof ((← Lung.Copilot.load prof).map toString)
  if let some (k, answer) := p.resolve then Lung.Chief.resolve (← chiefDir) k answer
  if let some on := p.away then Lung.Chief.setAway (← chiefDir) on
  if let some (project, request, acts) := p.grant then Lung.Fleet.grant project request acts
  emit out

/-- Whatever road `run` leaves by, the heartbeat sidecar is told to end (a clean end has already written its final `ended` beat; a failure has not, and is dead). -/
def main (args : List String) : IO UInt32 := do
  try run args finally Lung.Instances.leaving.set true
