import Lung.Vars
import LungSpec.MeshPlan
import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
import Lung.Roles
import Lung.CopilotNet
import Lung.Instances
import Lung.Judge
import Lung.Route
import Lung.Memory
import LungSpec.System
import LungSpec.Actor
import LungSpec.Turn
import LungSpec.Host
import LungSpec.Codec
import LungSpec.Policy
import LungSpec.Outcome
import LungSpec.CacheMark
import LungSpec.Cli
import LungSpec.CliPlan
import LungSpec.RoleSetup
import LungSpec.Instances
import LungSpec.HostDrive
import LungSpec.MemoryPlan
import LungSpec.MemoryTools
import LungSpec.MemoryWiring
import LungSpec.MemoryRetain
import LungSpec.RoundArchive
import LungSpec.ArchiveHandoff
import LungSpec.SovereignReflection
import LungSpec.Procedure
import Lung.Delegation
import LungSpec.MemoryRecallJudge
import LungSpec.MemoryPromote
import LungSpec.RecoverPlan
import LungSpec.SessionRound
import LungSpec.CoreMainRead
import LungSpec.Media
import VbmJournal.Sha256
import LungSpec.CallTotals
import LungSpec.ChatTrace
import LungSpec.AgentEnd
import LungSpec.SpendRead
import LungSpec.AcpV1
import LungSpec.TurnMeter
import LungSpec.PrefixInvariance
import Lung.AcpPort
/-! `lung-agent`: the interpreter over the proved machine, as an executable (decision 0007). One agent core; a role is a profile: a
list of tool ports, a system text and a gate, chosen by `LUNG_ROLE` (`chief`, `steward`, or a solo coder). The machine is the same
for all of them. Journal, recovery, steering, the finish gate: all in the machine. This file is the command line: the subcommands and the run. -/
open LungSpec LungSpec.System Lean
/-- What a command printed and the exit code it ends with (the spec's words: `LungSpec.CliPlan`). -/
abbrev emit : LungSpec.CliPlan.Output → IO UInt32 :=
  LungSpec.CoreMainRead.ioEmit

/-- The whole text of a file a command takes as its argument (`--message-file`, `--outcome-file`): `none` when it cannot be read. -/
abbrev readWhole : String → IO (Option String) :=
  LungSpec.CoreMainRead.ioReadWhole

/-- The provider key of this process: `LUNG_API_KEY`, else `OPENROUTER_API_KEY`, else `LUNG_CREDENTIAL_FILE`. -/
abbrev apiKey : IO String :=
  LungSpec.CoreMainRead.ioApiKey

/-- The memory switch and profile of this process (`LungSpec.MemoryWiring.ofEnv`). -/
abbrev memoryWiring : IO (Except String (Option LungSpec.MemoryWiring.Wiring)) :=
  LungSpec.CoreMainRead.ioMemoryWiring LungSpec.MemoryWiring.var LungSpec.MemoryWiring.profileVar LungSpec.MemoryWiring.ofEnv

/-- Build a `LungSpec.TurnMeter.MeterInput` from live `Env`, `Stats`, `Spend.Ctx`, turn number, and elapsed ms. -/
def meterInputOf (env : Lung.Interp.Env) (sx : Lung.Interp.Stats) (money : Lung.Spend.Ctx)
    (turn ctxTokens elapsedMs : Nat) : LungSpec.TurnMeter.MeterInput :=
  { turn := turn
    ctxTokens := ctxTokens
    ctxWindow := env.lim.window
    promptTokens := (sx.lastUsage.bind (·.promptTokens)).getD 0
    cachedTokens := (sx.lastUsage.bind (·.cachedTokens)).getD 0
    spentPico := env.lim.spend.map fun _ => money.account.spent
    fusePico := env.lim.spend.map (·.fuse)
    elapsedMs := elapsedMs }

/-- Format the single-line `[meter]` self-awareness tail (`LungSpec.TurnMeter.formatMeter`). -/
abbrev formatTurnMeter : LungSpec.TurnMeter.MeterInput → String :=
  LungSpec.TurnMeter.formatMeter

/-- Attach the ephemeral `[meter]` tail to `prefixMsgs` without mutating the cached prefix (`LungSpec.PrefixInvariance.turnMessages`). -/
abbrev attachTurnMeterTail : Array LungSpec.Stored.Msg → LungSpec.TurnMeter.MeterInput → Array LungSpec.Stored.Msg :=
  LungSpec.PrefixInvariance.turnMessages

/-- Compute the SHA-256 hex digest of the wire-encoded prefix alone (`LungSpec.PrefixInvariance.prefixHash`). -/
abbrev turnPrefixHash : LungSpec.PrefixInvariance.WirePrefixCfg → Array LungSpec.Stored.Msg → String :=
  LungSpec.PrefixInvariance.prefixHash

/-- Append a record of the agent's own to the journal, when there is one. -/
abbrev journalNote (j : Option Lung.Jnl.Journal) (e : Lung.Jnl.Entry) : IO Unit :=
  LungSpec.CoreMainRead.journalNoteM Lung.Jnl.Journal.append j e

/-- **Filter revoked recall candidates** (`LungSpec.MemoryPromote.filterRevoked`). -/
abbrev recallFilterRevoked : List LungSpec.MemoryPromote.RevokedEntry → List LungSpec.MemoryWire.Record → List LungSpec.MemoryWire.Record :=
  Lung.Memory.filterRevoked

/-- **Judged recall filter** (`LungSpec.MemoryWiring.judgedRecallFilter`): removes revoked `(bank, id)` entries then applies `MemoryRecallJudge.injectedSet`. -/
abbrev recallJudgedFilter : LungSpec.MemoryWiring.JudgedRecallConfig → List LungSpec.MemoryWire.Record → List LungSpec.MemoryRecallJudge.CandidateAnswer → List LungSpec.MemoryWire.Record :=
  Lung.Memory.judgedFilter

/-- **Judged recall outcome** (`LungSpec.MemoryWiring.judgedRecallOutcome`): `none` when no candidate survives revocation + judging. -/
abbrev recallJudgedOutcome : LungSpec.MemoryWiring.JudgedRecallConfig → Nat → List LungSpec.MemoryWire.Record → List LungSpec.MemoryRecallJudge.CandidateAnswer → Option String :=
  Lung.Memory.judgedOutcome

/-- **The recall of a commission or a round** (`LungSpec.MemoryWiring.recallBlock`, slice 7; `LUNG_MEMORY=1`), with `memory.call` accounting. -/
def recallFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring) (m : LungSpec.MemoryPlan.Moment) (msg : String) (key : Nat) : IO (Option (SEvent × Option String)) := do
  let base ← LungSpec.MemoryWiring.recallBlock (Lung.Memory.connectFor Lung.Memory.http w (journalNote env.journal)) (Lung.Interp.put env) IO.eprintln (journalNote env.journal) env.lim.admitCap w m msg key
  match base with
  | none => pure none
  | some blk =>
    match ← Lung.Memory.ambientProbe Lung.Memory.http w m msg (journalNote env.journal) with
    | none => pure (some blk)
    | some ghostTxt =>
      let merged := match blk.2 with
        | some existing => existing ++ "\n" ++ ghostTxt
        | none => ghostTxt
      pure (LungSpec.MemoryWiring.front key (← Lung.Interp.put env merged))

/-- Whether zero-disk doc hydration is active (`LUNG_MEMORY=1`, attached banks, and non-empty `static_docs` or `dynamic_docs`). -/
def docHydrationActiveFront (w : Option LungSpec.MemoryWiring.Wiring) (get : String → IO (Option String)) : IO Bool := do
  match w with
  | none => pure false
  | some _ =>
    let docs ← Lung.Memory.docHydrationOfEnv get
    pure ((LungSpec.MemoryWiring.staticDocsDue w docs .commission).isSome ||
          (LungSpec.MemoryWiring.dynamicDocsDue w docs .commission).isSome)

/-- Hydrate `static_docs` once at `.commission` into the KV prefix-cached head. -/
def hydrateStaticFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring)
    (get : String → IO (Option String)) (key : Nat) : IO (Option (SEvent × Option String)) := do
  match w with
  | none => pure none
  | some _ =>
    let docs ← Lung.Memory.docHydrationOfEnv get
    Lung.Memory.hydrateStaticDocs Lung.Memory.http w docs (Lung.Interp.put env) (journalNote env.journal) env.lim.admitCap key

/-- Hydrate `dynamic_docs` at `.commission` or `.round` into the per-turn tail. -/
def hydrateDynamicFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring)
    (get : String → IO (Option String)) (isCommission : Bool) (key : Nat) : IO (Option (SEvent × Option String)) := do
  match w with
  | none => pure none
  | some _ =>
    let docs ← Lung.Memory.docHydrationOfEnv get
    let mo : LungSpec.MemoryPlan.Moment := if isCommission then .commission else .round
    Lung.Memory.hydrateDynamicDocs Lung.Memory.http w docs mo (Lung.Interp.put env) (journalNote env.journal) env.lim.admitCap key

/-- Run a memory effect that must never fail the run: any exception is one line on standard error. -/
abbrev unfailing : IO Unit → IO Unit :=
  LungSpec.CoreMainRead.ioUnfailing

/-- **The retain of a finished run, given the journal as it is** (`LungSpec.MemoryRetain.retainEnd`, slice 8; `LUNG_MEMORY=1`). -/
abbrev retainWith (w : Option LungSpec.MemoryWiring.Wiring) (ctx : Option (String × String)) (es : List Lung.Jnl.Entry)
    (store : String → IO Payload) (append : Lung.Jnl.Entry → IO Unit) (hook : IO Unit) : IO Unit :=
  LungSpec.CoreMainRead.ioRetainWith
    LungSpec.MemoryRetain.runIdVar LungSpec.MemoryRetain.runIdOf LungSpec.MemoryRetain.freshId
    (fun w' id ctx' es' => LungSpec.MemoryRetain.retainEnd (Lung.Memory.connectFor Lung.Memory.http w' append) store append hook IO.eprintln w' id ctx' es')
    w ctx es

/-- **The retain at the end of a run**: guarded by `owesRetain`, under `unfailing`. -/
def retainFront (env : Lung.Interp.Env) (w : Option LungSpec.MemoryWiring.Wiring) (jpath : String) (ctx : Option (String × String)) (requireSig : Bool := true) : IO Unit :=
  LungSpec.CoreMainRead.ioRetainFront Lung.Interp.onlyIf (LungSpec.MemoryRetain.owesRetain w)
    (fun p req => do pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog p) (some p) (writer := false) (requireSig := req)).2)
    (fun es hook => retainWith w ctx es (Lung.Interp.put env) (journalNote env.journal) hook)
    env.persisted env.crashAfter Lung.Interp.die jpath requireSig

/-- **The resend of a recovery of a finished run**: guarded by `resendOwed`, under `unfailing`. -/
def resendEnded (path : String) (w : Option LungSpec.MemoryWiring.Wiring) (es : List Lung.Jnl.Entry) (requireSig : Bool := true) : IO Unit := do
  if ChatTrace.retiredAccess es.toArray then throw (IO.userError ChatTrace.retiredRefusal)
  let .ok _ ← Lung.Delegation.authorize requireSig (some es) | throw (IO.userError DelegatedReplay.refusal)
  LungSpec.CoreMainRead.ioResendEnded Lung.Interp.onlyIf (LungSpec.MemoryRetain.resendOwed w es)
    (fun p req => do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced p) (some p) (requireSig := req)).1)
    (fun jr => retainWith w none es (fun _ => throw (IO.userError "no store: a recovery makes no fresh note")) jr.append (pure ()))
    Lung.Jnl.Journal.release path requireSig

private abbrev openReadOnly (path : String) (req : Bool) : IO (Array Entry) := do
  pure (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog path) (some path) (writer := false) (requireSig := req)).2

/-- `verify-journal`: check a journal's hash chain and its signature (fails closed); never run on a live run's journal. -/
abbrev verifyJournal (path : String) : IO UInt32 :=
  LungSpec.CoreMainRead.ioVerifyJournal (fun p => do let (es, v) ← Lung.Jnl.inspect p; pure (es.size, v)) path

/-- A read-only command over a journal: open it without a writer's place, give its records to `f`, and emit. -/
abbrev readJournal (path : String) (f : List Entry → LungSpec.CliPlan.Output) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.ioReadJournal openReadOnly path f requireSig

/-- `usage JOURNAL`: per-call numbers table. -/
abbrev usageJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.usageJournalM @readJournal path requireSig

/-- `outcome JOURNAL`: typed outcome JSON line. -/
abbrev outcomeJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.outcomeJournalM @readJournal path requireSig

/-- `round-end JOURNAL`: last round end JSON line. -/
abbrev roundEndJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.roundEndJournalM @readJournal path requireSig

/-- `close JOURNAL OUTCOME-JSON`: append `Outcome.record` at a round end and emit `closeOut`. -/
abbrev closeJournal (path json : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.ioCloseJournal openReadOnly
    (fun p req => do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced p) (some p) (requireSig := req)).1)
    Lung.Jnl.Journal.append Lung.Jnl.Journal.release path json requireSig

/-- `close JOURNAL --outcome-file PATH`: `closeJournal` with the JSON read WHOLE from a file (`LungSpec.Cli.closeOf`). -/
abbrev closeFile (path file : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.ioCloseFile @closeJournal path file requireSig

/-- `review JOURNAL`: the reviewer run's typed result as ONE JSON line. -/
abbrev reviewJournal (path : String) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.reviewJournalM @readJournal path requireSig

/-- `chat-events JOURNAL [--after N]`: the typed events of a session as JSON lines. -/
abbrev chatEventsJournal (path : String) (after : Nat) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.ioChatEvents openReadOnly path after requireSig

/-- `watch`: a read-only view of a journal (no lock, never written), by instance id or path. -/
abbrev watch (arg : String) (from_ : Nat) (requireSig : Bool := true) : IO UInt32 :=
  LungSpec.CoreMainRead.ioWatch (do Lung.Instances.list (← Lung.Instances.home)) openReadOnly arg from_ requireSig


private def acpToolAllowed (perms : LungSpec.AcpV1.ToolPermissions) (outcomes : Bool) (name : String) : Bool :=
  if outcomes && name == "finish" then true
  else match name.splitOn "__" with
  | "mcp" :: srv :: _ :: _ => perms.allowsMcp srv
  | _ => perms.allowsNative name

private def filterEnvToolPermissions (perms : LungSpec.AcpV1.ToolPermissions)
    (lim : Lung.Limits) (reviewer : Bool) (env : Lung.Interp.Env) (p : Profile) :
    Lung.Interp.Env × Profile :=
  if perms == LungSpec.AcpV1.ToolPermissions.default then (env, p)
  else
    let tools' := env.tools.filter (fun tp => acpToolAllowed perms env.outcomes tp.name)
    let toolDecls' := LungSpec.WireRequest.toolList Lung.Native.parseData
      (some (LeanJson.Compat.Json.arr (tools'.map LungSpec.ToolPorts.ToolPortM.schema)))
    let endSlot' : Nat :=
      if env.outcomes then (tools'.findIdx? (·.name == "finish")).map (· + 1) |>.getD 0
      else if reviewer then (tools'.findIdx? (·.name == "report_findings")).map (· + 1) |>.getD 0
      else 0
    ({ env with tools := tools', toolDecls := toolDecls' },
     Lung.Interp.profileOf lim tools'.size p.gateRounds endSlot')

private def acpWorkArtifact (jpath : String) : LungSpec.AcpV1.WorkArtifact :=
  { journalPath := jpath }

private def acpSetupVars (vars : Lung.Vars) (jpath : String) : IO Lung.Vars := do
  match vars.plan with
  | some _ => pure vars
  | none =>
    let cwd := (← IO.currentDir).toString
    let env ← LungSpec.RoleSetup.vars.mapM fun k => do
      let v ← IO.getEnv k
      if k == "LUNG_JOURNAL" && v.isNone then pure (k, some jpath)
      else pure (k, v)
    pure { vars with plan := some (LungSpec.RoleSetup.plan env cwd) }

private def acpContinueJournal (args : List String) : Option String :=
  let (_, a1) := LungSpec.Cli.stripCache args
  let (_, a2) := LungSpec.Cli.stripOutputFormat a1
  let (_, a3) := LungSpec.Cli.stripNoSig a2
  let (_, a4) := LungSpec.Cli.stripChat a3
  let (_, a5) := LungSpec.Cli.stripSession a4
  let (_, a6) := LungSpec.Cli.stripNoOrient a5
  let (_, a7) := LungSpec.Cli.stripNoSkills a6
  let (_, a8) := LungSpec.Cli.stripReviewer a7
  let (_, a9) := LungSpec.Cli.stripTestCrashAfter a8
  match LungSpec.Cli.parse a9 with
  | .acp j => j
  | _ => none

/-- Reuse the progress watcher's eventfd if present; otherwise this
attempt owns one until the transport returns and unregisters it. -/
private def interruptible (token : AcpCancel.Token) : Lung.Llm.Interrupt where
  send fd send := do
    let own := fd == Lung.Cancel.none
    let current ← if own then Lung.Cancel.new else pure fd
    try AcpCancel.withInterrupt token (Lung.Cancel.fire current) (send current)
    finally if own then Lung.Cancel.close current
  pause ms := do
    let wake ← IO.Promise.new
    AcpCancel.withInterrupt token (wake.resolve ()) do
      let timer ← Std.Internal.UV.Timer.mk ms.toUInt64 false
      try
        let tick ← timer.next
        discard (IO.waitAny [wake.result?, tick.result?])
        AcpCancel.check token
      finally timer.stop

private def driveAcp (token : AcpCancel.Token) (jr : Lung.Jnl.Journal) (env : Lung.Interp.Env)
    (p : Profile) (host : Host) (report : IO.Ref (Option String)) : IO Unit := do
  let hk := Lung.Interp.hooks {env with interruptHttp := interruptible token}
  let guarded := {hk with
    getStop := do if ← AcpCancel.stopped token then return some AcpCancel.outcome else hk.getStop
    portRun := fun port args => do
      if ← AcpCancel.stopped token then return (false, "cancelled before execution")
      hk.portRun port args }
  discard (InterpStep.driveH guarded p host report)
  unless ← AcpCancel.finish token do
    for record in AcpCancel.terminal do jr.append record

private def runAcpSessionTurn (sess : LungSpec.AcpV1.AcpSessionState) (prompt : String)
    (emitUpdate : LungSpec.AcpV1.SessionUpdate → IO Unit) (token : AcpCancel.Token) :
    IO (Except String Lung.AcpPort.PromptTurnResult) := do
  let mem ← match ← memoryWiring with
    | .ok w => pure w
    | .error line => return .error line
  let base := LungSpec.CoreMainRead.baseOf (← IO.getEnv "LUNG_BASE_URL")
  let streamRef ← IO.mkRef (LungSpec.CoreMainRead.ndjsonInit none [])
  let emittedMessageRef ← IO.mkRef false
  let stream : Lung.Jnl.Journal → LungSpec.Entry → IO Unit :=
    LungSpec.CoreMainRead.ioAppendStream Lung.Jnl.Journal.append fun e => do
      let evs ← streamRef.modifyGet fun s =>
        let (st', evs) := LungSpec.ChatTrace.step s.st s.idx e
        (evs, { st := st', idx := s.idx + 1 })
      for (_, ev) in evs do
        if let some upd := LungSpec.AcpV1.sessionUpdateOfChatEvent ev then
          if let .agentMessageChunk txt := upd then
            if !txt.isEmpty then emittedMessageRef.set true
          emitUpdate upd
  let acpAppend : Lung.Jnl.Journal → LungSpec.Entry → IO Unit := fun jr e => do
    if let .record kind _ := e then
      if ChatTrace.isEndKind kind then
        unless ← AcpCancel.finish token do return
    stream jr e
  let setupTurn := fun lim vars active => setupFor lim vars active false false true false
    (Lung.Ports.interruptiblePython (AcpCancel.stopped token))
  let vars ← Lung.Vars.load
  let getVar (k : String) : IO (Option String) :=
    if k == "LUNG_MCP_SERVERS" then
      match sess.mcpServers with
      | some s => pure (some s)
      | none => Lung.Vars.get vars k
    else Lung.Vars.get vars k
  let route ← Lung.Models.resolve (← Lung.Models.thisKind) getVar none
  let key ← apiKey
  let jpath := sess.journalPath
  let setupVars ← acpSetupVars vars jpath
  let rep ←
    if sess.turn <= 1 then
      let lim ← match ← Lung.resolveLimits base key route.model route.copilot (Lung.Vars.get vars) route.cache with
        | .ok l => pure l
        | .error line => return .error line
      let jr ← Lung.Delegation.fresh jpath true
      let finish ← Lung.Instances.startBeat jr jpath
      try
        let .ok binding ← Lung.Delegation.authorize true none | return .error DelegatedReplay.refusal
        acpAppend jr (LungSpec.CoreMainRead.headerEntry lim.toJson.compress)
        if let some e := binding then acpAppend jr e
        let docActive ← docHydrationActiveFront mem (Lung.Vars.get vars)
        let setup ← setupTurn lim setupVars docActive
        if let some store := setup.sandbox.map (·.cfg.store.toString) then
          try IO.FS.removeFile (LungSpec.RoleSetup.staleNamespace store) catch _ => pure ()
        let (env, p) ← buildEnv lim route base key setup #[] jr jpath [] none prompt getVar mem 0 true false acpAppend
        let (env, p) := filterEnvToolPermissions sess.toolPermissions lim setup.reviewer env p
        let _ ← Lung.Interp.put env setup.sysText
        let t0 : Turn := LungSpec.CoreMainRead.startTurn p
        let staticHead ← hydrateStaticFront env mem (Lung.Vars.get vars) 0
        let first ← Lung.Interp.put env prompt
        let blk ← recallFront env mem .commission prompt 0
        let dynamicTail ← hydrateDynamicFront env mem (Lung.Vars.get vars) true 0
        let report ← IO.mkRef (none : Option String)
        driveAcp token jr env p (LungSpec.CoreMainRead.hostOf t0 (Lung.Memory.hydrateStartQueue staticHead blk dynamicTail first)) report
        let r ← report.get
        unless ← AcpCancel.stopped token do retainFront env mem jpath (some (prompt, r.getD "")) true
        pure r
      finally
        finish
        Lung.Jnl.Journal.release jr
    else
      let ended ← openReadOnly jpath true
      if let some refusal := LungSpec.SessionRound.contRefusal jpath true ended.toList then
        return .error (String.intercalate "; " refusal.err)
      let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced jpath) (some jpath) (requireSig := true)
      let finish ← Lung.Instances.startBeat jr jpath
      try
        if ChatTrace.retiredAccess entries then return .error ChatTrace.retiredRefusal
        if Procedure.pinned entries then return .error "procedure requires a fresh assignment"
        let .ok _ ← Lung.Delegation.authorize true (some entries.toList) | return .error DelegatedReplay.refusal
        streamRef.set (LungSpec.CoreMainRead.ndjsonInit none entries.toList)
        let (lim, texts, evs, srcs) ← match Lung.Interp.rebuild entries with
          | .ok r => pure r
          | .error err => return .error err
        let docActive ← docHydrationActiveFront mem (Lung.Vars.get vars)
        let setup ← setupTurn lim setupVars docActive
        let (env, p) ← buildEnv lim route base key setup texts jr jpath srcs none
          (LungSpec.SpendRead.intentOf texts evs) getVar mem (LungSpec.MemoryTools.noteCount entries.toList) true false acpAppend
        let (env, p) := filterEnvToolPermissions sess.toolPermissions lim setup.reviewer env p
        env.reminders.set (LungSpec.Outcome.remindersOf entries.toList)
        let (t, wake) := LungSpec.SessionRound.continuation p entries.toList
        for record in wake do jr.append record
        let payload ← Lung.Interp.put env prompt
        let (hd, n) := LungSpec.RecoverPlan.handleOf payload
        let cnt ← Lung.Jnl.Journal.count jr
        let q := LungSpec.SessionRound.continueQueue srcs lim.admitCap
          (LungSpec.SessionRound.continueId cnt (hash prompt)) hd n
        let blk ← recallFront env mem .round prompt cnt
        let dynamicTail ← hydrateDynamicFront env mem (Lung.Vars.get vars) false cnt
        let report ← IO.mkRef (none : Option String)
        driveAcp token jr env p (LungSpec.CoreMainRead.hostOf t (Lung.Memory.hydrateContQueue blk dynamicTail q)) report
        report.get
      finally
        finish
        Lung.Jnl.Journal.release jr
  if ← AcpCancel.stopped token then
    return .ok { outcome := AcpCancel.outcome, cancelled := true, artifact := some (acpWorkArtifact jpath) }
  if !(← emittedMessageRef.get) then
    if let some txt := rep then
      if !txt.isEmpty then
        emitUpdate (.agentMessageChunk txt)
  let entries ← openReadOnly jpath true
  let outcome := (LungSpec.AgentEnd.selectOutcome true entries.toList).getD
    (.blocked .noFinish (rep.getD "no outcome") [])
  let artifact := acpWorkArtifact jpath
  pure (.ok { outcome, artifact := some artifact })

private def runAcpServer (continueJournal : Option String := none) : IO UInt32 := do
  let nextIdRef ← IO.mkRef (0 : Nat)
  let handlers : Lung.AcpPort.AcpHandlers :=
    { createSession := fun _cwd => do
        let n ← nextIdRef.modifyGet fun k => (k + 1, k + 1)
        let rand ← IO.getRandomBytes 4
        let hex := String.intercalate "" (rand.toList.map fun b =>
          let hi := b.toNat / 16
          let lo := b.toNat % 16
          let ch (d : Nat) := Char.ofNat (if d < 10 then 48 + d else 87 + d)
          String.ofList [ch hi, ch lo])
        let sid := s!"acp-{n}-{hex}"
        match continueJournal, n with
        | some jpath, 1 =>
          let ended ← try openReadOnly jpath true catch e => return .error (toString e)
          if let some refusal := LungSpec.SessionRound.contRefusal jpath true ended.toList then
            return .error (String.intercalate "; " refusal.err)
          pure (.ok { LungSpec.AcpV1.AcpSessionState.new sid jpath with turn := 1 })
        | _, _ =>
          let baseDir ← match (← IO.getEnv "LUNG_ACP_JOURNAL_DIR") with
            | some d => if !d.isEmpty then pure d else pure "/tmp"
            | none => match (← IO.getEnv "LUNG_HOME") with
              | some h => if !h.isEmpty then pure h else pure "/tmp"
              | none => pure "/tmp"
          IO.FS.createDirAll baseDir
          pure (.ok (LungSpec.AcpV1.AcpSessionState.new sid s!"{baseDir}/{sid}.journal"))
    , runPrompt := runAcpSessionTurn
    }
  Lung.AcpPort.serveStdio handlers

/-- Offline handoff. Hold the file fence across read-only signature and tail
inspection, grant validation and the single durable append. No model or provider. -/
private def bindArchive (path expected : String) : IO Bool := do
  let .ok (some w) ← memoryWiring | return false
  let profile ← IO.getEnv MemoryWiring.profileVar
  let raw ← Lung.Jnl.fileLogFenced path
  raw.acquire
  try
    let mac := VbmJournal.macReal (Lung.Jnl.asciiOf (← Lung.Sign.keyFor none))
    ArchiveHandoff.bindM expected (some w) profile
      (Lung.Jnl.run (VbmJournal.readSigned Lung.Jnl.params mac raw.sh))
      (fun head marker => do
        -- The writer shares the already-held fence. Never reset the journal.
        let (jr, _) ← Lung.Jnl.Journal.open { raw with acquire := pure () } (some path)
        unless (← Lung.Jnl.Journal.head jr) == head do return false
        Lung.Jnl.Journal.append jr marker
        return true)
  finally raw.release

private abbrev AgentHooks := CoreMainRead.CoreMainHooks IO MemoryWiring.Wiring
  Lung.Jnl.Journal Lung.Vars Setup Lung.Interp.Env (IO.Ref (Option String))

private def reflectionSnapshot (raw : Lung.Jnl.LogBackend) : IO (Option (String × List Entry)) := do
  let mac := VbmJournal.macReal (Lung.Jnl.asciiOf (← Lung.Sign.keyFor none))
  let (r,v) ← Lung.Jnl.run (VbmJournal.readSigned Lung.Jnl.params mac raw.sh)
  return SovereignReflection.snapshot r v

/-- Hold the source fence only for local claim, never during inference. -/
private def reserveReflection (path head : String) (w : MemoryWiring.Wiring) (profile : String)
    (revisit : LungSpec.Cli.Reflection) (s : SovereignReflection.Selection) : IO (Option String) := do
  let raw ← Lung.Jnl.fileLogFenced path
  raw.acquire
  try
    let some (current, es) ← reflectionSnapshot raw | return none
    unless current == head do return none
    let some marker := SovereignReflection.claim w profile es revisit s | return none
    let dest := SovereignReflection.outputPath path es.length
    if ← System.FilePath.pathExists dest then return none
    let (jr, _) ← Lung.Jnl.Journal.open { raw with acquire := pure () } (some path)
    Lung.Jnl.Journal.append jr marker
    return some dest
  finally raw.release

/-- Use the ordinary chat interpreter, with a separate signed journal and only
scoped document tools. The authorized context is already in the commission. -/
private def reflectTurn (h : AgentHooks) (s : SovereignReflection.Selection) (path prompt : String) : IO UInt32 := do
  let localHooks : AgentHooks := { h with
    getVar := fun vars k => if k == "LUNG_JOURNAL" then pure (some path) else h.getVar vars k
    openFreshFenced := fun file req => do
      let (jr, es) ← h.openFenced file req
      unless es.isEmpty do
        Lung.Jnl.Journal.release jr
        throw (IO.userError "reflection journal already exists")
      return jr
    registerInstance := fun _ _ _ => pure ()
    setupFor := fun lim vars _ _ _ _ => do
      let kit ← setupKit lim vars true true false false true
      return { kit with sysText := SovereignReflection.instructions }
    cleanNamespace := fun _ => pure ()
    buildEnv := fun lim route base key setup texts jr file seen crash _ vars mem prior session chat => do
      let (env, p) ← buildEnv lim route base key setup texts jr file seen crash "private reflection"
        (SovereignReflection.toolSetting (h.getVar vars)) mem prior session chat h.appendJournal
      return filterEnvToolPermissions SovereignReflection.permissions lim false
        {env with gate := none, inbox := none, pump := pure []} p
    drive := fun p env host report =>
      InterpStep.driveH { Lung.Interp.hooks env with getRecentText := fun _ => pure "private reflection" }
        p host report
    archive := fun jr _ _ _ _ _ => do
      h.appendJournal jr (SovereignReflection.marker s)
      return .ok (pure ())
    hydrateStatic := fun _ _ _ _ => pure none
    hydrateDynamic := fun _ _ _ _ _ => pure none
    recallCommission := fun _ _ _ _ => pure none
    retainFront := fun _ _ _ _ _ => pure ()
    println := fun _ => pure () }
  let rc ← CoreMainRead.runPromptH localHooks prompt true true true true true
  if rc != 0 then return rc
  let (code, status) := SovereignReflection.result (← openReadOnly path true).toList
  IO.println status
  return code

private def reflect (h : AgentHooks) (path : String) (revisit : LungSpec.Cli.Reflection) : IO UInt32 := do
  let .ok (some w) ← memoryWiring | return 2
  let some profile ← IO.getEnv MemoryWiring.profileVar | return 2
  let some (head, es) ← reflectionSnapshot (Lung.Jnl.fileLog path) | return 2
  let docs ← Lung.Memory.connect Lung.Memory.http w.settings
  let get ← Lung.Memory.connect (fun u t b ms => Lung.httpPost u t b ms) (SovereignReflection.endpoint w.settings)
  SovereignReflection.run w profile es revisit
    (fun req => do return (← get req.compress).toOption.bind (fun b => (LeanJson.Compat.Json.parse b).toOption))
    (fun b p => Lung.Memory.docGet docs w.config b p)
    (reserveReflection path head w profile revisit) (reflectTurn h) IO.eprintln

private def mkHooksWithAcp (continueJournal : Option String)
    (sink : Option (IO.Ref LungSpec.CoreMainRead.NdjsonStreamState)) :
    LungSpec.CoreMainRead.CoreMainHooks IO
      LungSpec.MemoryWiring.Wiring Lung.Jnl.Journal Lung.Vars Setup Lung.Interp.Env (IO.Ref (Option String)) :=
  let append : Lung.Jnl.Journal → LungSpec.Entry → IO Unit :=
    match sink with
    | some ref =>
      LungSpec.CoreMainRead.ioAppendStream Lung.Jnl.Journal.append
        (LungSpec.CoreMainRead.ioNdjsonSink ref LungSpec.CoreMainRead.ioPrintlnFlush)
    | none => Lung.Jnl.Journal.append
  let openFencedRaw (path : String) (req : Bool) : IO (Lung.Jnl.Journal × Array Entry) := do
    let (jr, entries) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (requireSig := req)
    try
      if ChatTrace.retiredAccess entries then throw (IO.userError ChatTrace.retiredRefusal)
      if Procedure.pinned entries then throw (IO.userError "procedure requires a fresh assignment")
      let .ok _ ← Lung.Delegation.authorize req (some entries.toList) | throw (IO.userError DelegatedReplay.refusal)
      return (jr, entries)
    catch e =>
      Lung.Jnl.Journal.release jr
      throw e
  let openFenced :=
    match sink with
    | some ref => LungSpec.CoreMainRead.ioOpenFencedSeed openFencedRaw ref none
    | none => openFencedRaw
  let core := LungSpec.CoreMainRead.ioCoreMainHooks
    memoryWiring
    Lung.moneyRefusal
    openReadOnly
    openFenced
    Lung.Delegation.fresh
    append
    Lung.Jnl.Journal.count
    Lung.Instances.startBeat
    Lung.Interp.rebuild
    Lung.Vars.load
    Lung.Vars.get
    Lung.Models.thisKind
    @Lung.Models.resolve
    @Lung.resolveLimits
    (fun lim vars noOrient noSkills reviewerFlag replyEnds => setupFor lim vars noOrient noSkills reviewerFlag true replyEnds)
    (fun s => s.sandbox.map (·.cfg.store.toString))
    Setup.sysText
    (fun lim route base key setup texts jr jpath seen crashN intent vars mem priorNotes sessionFlag chatFlag =>
      buildEnv lim route base key setup texts jr jpath seen crashN intent vars mem priorNotes sessionFlag chatFlag append)
    Lung.Interp.Env.session
    (fun env r => env.reminders.set r)
    Lung.Interp.put
    Lung.Interp.drive
    printMetrics
    recallFront
    LungSpec.MemoryWiring.startQueueOf
    LungSpec.MemoryWiring.contQueueOf
    LungSpec.MemoryTools.noteCount
    @retainFront
    @resendEnded
    Lung.Instances.home
    System.FilePath.toString
    (fun dir role journal inbox => do let _ ← Lung.Instances.register dir role journal inbox)
    (fun p => do let (es, v) ← Lung.Jnl.inspect p; pure (es.size, v))
    (fun p req => do pure (← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced p) (some p) (requireSig := req)).1)
    Lung.Jnl.Journal.release
    Lung.Judge.run
    Lung.Route.run
    Lung.Instances.lsRows
    Lung.Instances.retire
    (fun dir id why => Lung.Instances.stop dir id why)
    (fun dir below => Lung.Instances.stopAll dir below)
    (do Lung.Instances.list (← Lung.Instances.home))
    Lung.CopilotNet.login
    Lung.Copilot.importFromPi
    (fun prof => Lung.Copilot.load prof)
    toString
    (runAcpServer continueJournal)
    docHydrationActiveFront
    hydrateStaticFront
    hydrateDynamicFront
    (fun jr w es => Lung.Memory.resendDocWrites Lung.Memory.http w (append jr) es)
    (fun jr path w chat signed prior => do
      if prior.isNone then
        let .ok binding ← Lung.Delegation.authorize signed none | return .error DelegatedReplay.refusal
        if let some e := binding then append jr e
      let profile ← IO.getEnv MemoryWiring.profileVar
      let project := ArchiveHandoff.project w profile
      RoundArchive.prepare (prior.map project) chat signed w profile
        (do return project (← openReadOnly path signed).toList) (append jr)
        (Lung.Memory.connect Lung.Memory.http) IO.eprintln)
    bindArchive
  { core with reflect := reflect core }

private def mkHooks (sink : Option (IO.Ref LungSpec.CoreMainRead.NdjsonStreamState)) :
    LungSpec.CoreMainRead.CoreMainHooks IO
      LungSpec.MemoryWiring.Wiring Lung.Jnl.Journal Lung.Vars Setup Lung.Interp.Env (IO.Ref (Option String)) :=
  mkHooksWithAcp none sink

private abbrev hooks :
    LungSpec.CoreMainRead.CoreMainHooks IO
      LungSpec.MemoryWiring.Wiring Lung.Jnl.Journal Lung.Vars Setup Lung.Interp.Env (IO.Ref (Option String)) :=
  mkHooks none

/-- `lung-agent --recover JOURNAL`: replay the machine over the journal, then settle whatever was in flight at the crash. -/
abbrev recover (path : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  LungSpec.CoreMainRead.recoverH hooks path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- The run (the default command): one prompt, to the machine, to its report. -/
abbrev runPrompt (prompt : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (crashAfter : Option Nat := none) (reviewerFlag : Bool := false) (cacheArg : Option String := none) : IO UInt32 :=
  LungSpec.CoreMainRead.runPromptH hooks prompt requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg

/-- `--continue JOURNAL --message TEXT`: wake the session and continue the same history. -/
abbrev continueSession (path message : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  LungSpec.CoreMainRead.continueSessionH hooks path message requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- `--continue JOURNAL --message-file PATH`: `continueSession` with the message read WHOLE from a file (`LungSpec.Cli.contFile`). -/
abbrev continueFile (path file : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false) (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  LungSpec.CoreMainRead.ioContinueFile @continueSession path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- `lung-agent ARGS`: delegates to `LungSpec.CoreMainRead.runH` over `hooks`. -/
abbrev run : List String → IO UInt32 :=
  LungSpec.CoreMainRead.runH hooks

private def ingestCliImages (imgPaths : List String) (restArgs : List String) : IO (Except String String) := do
  if imgPaths.isEmpty then return .ok ""
  let mediaDir ← do
    match ← IO.getEnv "LUNG_MEDIA_DIR" with
    | some d => if !d.isEmpty then pure d else pure ""
    | none => pure ""
  let mediaDir ←
    if !mediaDir.isEmpty then pure mediaDir
    else
      let jPath ← match ← IO.getEnv "LUNG_JOURNAL" with
        | some j => if !j.isEmpty then pure j else pure "lung.journal"
        | none =>
          match restArgs with
          | "--continue" :: j :: _ => pure j
          | "chat" :: "--continue" :: j :: _ => pure j
          | _ => pure "lung.journal"
      pure (jPath ++ ".media")
  IO.FS.createDirAll (System.FilePath.mk mediaDir)
  let mut markers : List String := []
  for p in imgPaths do
    let fp := System.FilePath.mk p
    if !(← fp.pathExists) then
      return .error s!"--image: file not found: {p}"
    let bs ← try IO.FS.readBinFile fp catch e => return .error s!"--image: cannot read {p}: {e}"
    let mime ← match LungSpec.Media.validateImageBytes bs with
      | .ok m => pure m
      | .error msg => return .error s!"--image {p}: {msg}"
    let sha := (String.fromUTF8? (VbmJournal.hexOf (VbmJournal.sha256 bs).toList).toByteArray).getD ""
    let name := fp.fileName.getD p
    let ref : LungSpec.Media.ImageRef := { name, mime, sha256 := sha, detail := some "auto" }
    let outFile := System.FilePath.mk s!"{mediaDir}/{LungSpec.Media.sidecarFileName ref}"
    if !(← outFile.pathExists) then
      IO.FS.writeBinFile outFile bs
    markers := markers ++ [LungSpec.Media.marker ref]
  return .ok ("\n".intercalate markers ++ "\n")

/-- Whatever road `run` leaves by, the heartbeat sidecar is told to end. -/
def main (args : List String) : IO UInt32 := do
  let (imgPaths, restArgs) := LungSpec.Cli.stripImages args
  let imgPrefix ← match ← ingestCliImages imgPaths restArgs with
    | .ok pfx => pure pfx
    | .error err =>
      IO.eprintln s!"lung-agent: {err}"
      return 2
  let make := mkHooksWithAcp (acpContinueJournal restArgs)
  let some required ← IO.getEnv Procedure.variableName |
    return ← CoreMainRead.ioMainNdjson make Lung.Instances.leaving restArgs imgPrefix
  let .ok (some w) ← memoryWiring | IO.eprintln "required skill needs memory"; return 2
  unless Procedure.compatible (← IO.getEnv MemoryWiring.profileVar) do
    IO.eprintln "incompatible skill assignment"; return 2
  let post ← Lung.Memory.connect Lung.Memory.http w.settings
  let some skill ← Procedure.fetch required w post |
    IO.eprintln "required skill unavailable or mismatched"; return 2
  CoreMainRead.ioMainNdjson (fun sink => Procedure.specialize (make sink)
    (fun setup text => {setup with sysText := text}) skill) Lung.Instances.leaving restArgs imgPrefix
