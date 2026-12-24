import LungSpec.MemoryRun
import LungSpec.MemoryWiring
import LungSpec.MemoryTools
import LungSpec.QueryableMemory
import LungSpec.MemoryObs
import LungSpec.MemoryRecallJudge
import LungSpec.MemoryPromote
import LungSpec.MemoryStage
import Lung.Http
import Lung.Ports
/-! `Lung.Memory`: the memory provider (`lung-memory/1`, `LungSpec.MemoryWire`) reached through the one HTTP request this repository has (`Lung.httpPost`, `substrate/http.c`): no new C, no new extern.
Wired by `CoreMain` (the recall and the retain, slices 7 and 8) and `Roles.buildEnv` (the two tools, slice 9).

What is the spec's, and not this file's: every decision (`LungSpec.MemoryRun`): which requests may be sent (`askPlan`, `retainPlan`), what a failed call is (`reasonOfError`), what a reply is (`recallReplyOf`, `retainReplyOf`),
what survives (`askOutcome`: ZDR, scope, the merge) and the host profile's keys (`settingsOf`). This file only moves bytes: it reads the bearer from the environment variable the profile NAMES, posts, and hands the result to the spec.
**It never throws and never prints**: a failure is a typed `unavailable` outcome; the bearer goes to the transport and to nothing else (the spec's programs have no bearer among their inputs, so no outcome can hold it).

**Trusted** (the trust-ledger entry, `module:Lung.Memory`, lands with the wiring slice: the gate derives its required keys from what `lung-agent` reaches, and an unwired module is not reached, so an entry now would be padding and fail): H1-H5 of the C
client (docs/trust-boundary.md), that the provider reports a record's bank truthfully (the scope check compares the bank it SAYS), and that it tells the truth about retention (the zero-data-retention attestation is its claim). Not assumed for safety: that it ranks
well, that its records are true, that it answers at all, or that its text is harmless (a fenced quotation, `MemoryWire.fence_unforgeable`; it cannot prompt, `memory_cannot_prompt`). The provider's URL is data in the host profile, never a literal here.

The only number is the silence deadline (`memory_timeout_ms` in the host profile: the transport's, every byte received restarts it; the harm it prevents is a hung connection holding the run's start; `docs/limits.md`). -/
open LungSpec

namespace Lung.Memory

/-- One POST: the url, the bearer, the body, the silence deadline in ms (`Lung.httpPost`'s shape). The seam the conformance suite replaces with an in-process provider. -/
abbrev Transport := MemoryRun.TransportM IO

/-- The real transport: the substrate's HTTP request. -/
def http : Transport := fun url bearer body ms => do
  let (op, bank, targetUrl, targetBody) := MemoryWire.nativeMemoryCall url body
  let resp ← Lung.httpPost targetUrl bearer targetBody ms
  pure (MemoryWire.normalizeNativeResponse op bank resp)

/-- One call as the spec's programs take it: the body in, the result out; a failure is the error text, never an exception. -/
abbrev Post := MemoryRun.PostM IO

private abbrev ioHooks :
    MemoryRun.MemoryIOHooks MemoryWiring.Wiring Entry Payload Lung.Ports.ToolPort :=
  MemoryRun.mkMemoryIOHooks
    MemoryObs.obsEntryOfCall
    (fun w => w.config)
    (fun w => w.settings)
    (fun conn c append say' => MemoryTools.searchPortM conn c append say')
    (fun conn c runId nextCount incCount store append say' hook =>
      MemoryTools.retainPortM conn c runId nextCount incCount store append say' hook)
    (fun w s r => MemoryTools.toolsOf w s r)

/-- The call with a bearer in hand: a transport failure is the error text; no bearer sends nothing (`MemoryRun.noBearerText`). -/
abbrev poster : Transport → MemoryRun.Settings → Option String → String → IO (Except String String) :=
  MemoryRun.ioPoster

/-- **The connection**: the bearer is read from the environment variable the profile NAMES, now, and held by the returned call alone. -/
abbrev connect : Transport → MemoryRun.Settings → IO Post :=
  MemoryRun.ioConnect ioHooks

/-- Wrap a `Post` call with monotonic timing (`IO.monoMsNow`) and `MemoryObs` journal accounting (`memory.call`). -/
abbrev observePost : Bool → List String → (Entry → IO Unit) → Post → Post :=
  MemoryRun.ioObservePost ioHooks

/-- **The connection, with `memory.call` accounting**: reads the bearer, times each POST, and appends a `MemoryObs` record to the journal. -/
abbrev connectObserved : Transport → Bool → List String → (Entry → IO Unit) → MemoryRun.Settings → IO Post :=
  MemoryRun.ioConnectObserved ioHooks

/-- An embedding supervisor can stage a reflection after a completed run.
    Supply the authorized staging endpoint, not the reader's credential. The
    caller binds the writer and admission judge, including their accounting,
    and serializes the journal. No approval or live-bank access is implied. -/
def reflectEnd (settings : MemoryRun.Settings) (grant : MemoryStage.DomainGrant)
    (runId brief project role report : String) (entries : List Entry)
    (writer : LeanJson.Compat.Json → IO (Option String))
    (judge : MemoryReflect.SessionFacts → MemoryNote.Note → IO (Option MemoryRoute.NoteJudgments))
    (store : String → IO Nat) (append : Entry → IO Unit) : IO (List (String × MemoryWire.RetainOutcome)) := do
  let post ← connectObserved http grant.stage.zdr grant.stage.stageBanks append settings
  MemoryStage.reflectEnd grant runId brief project role report entries writer judge store append post

/-- **The connection for an optional wiring**: records `memory.call` when `w` is present, otherwise plain `connect`. -/
abbrev connectFor : Transport → Option MemoryWiring.Wiring → (Entry → IO Unit) → MemoryRun.Settings → IO Post :=
  MemoryRun.ioConnectFor ioHooks

/-- **Recall for the task**: one lookup per attached bank (`MemoryPlan.lookups`), the outcome the spec settles. -/
abbrev recallTask : Post → MemoryPlan.Config → String → IO MemoryWire.Outcome :=
  MemoryRun.ioRecallTask

/-- **Search** the attached banks for a query. -/
abbrev searchBanks : Post → MemoryPlan.Config → String → IO MemoryWire.Outcome :=
  MemoryRun.ioSearchBanks

/-- **Retain** a note (`MemoryPlan.Run.note`): the key makes a retry write nothing twice. -/
abbrev retainNote : Post → MemoryPlan.Config → MemoryPlan.Note → IO MemoryWire.RetainOutcome :=
  MemoryRun.ioRetainNote

/-- **Filter revoked recall candidates** (`MemoryPromote.filterRevoked`). -/
abbrev filterRevoked : List MemoryPromote.RevokedEntry → List MemoryWire.Record → List MemoryWire.Record :=
  MemoryPromote.filterRevoked

/-- **Filter judged recall candidates** (`MemoryWiring.judgedRecallFilter`): removes revoked notes then applies `MemoryRecallJudge.injectedSet`. -/
abbrev judgedFilter : MemoryWiring.JudgedRecallConfig → List MemoryWire.Record → List MemoryRecallJudge.CandidateAnswer → List MemoryWire.Record :=
  MemoryWiring.judgedRecallFilter

/-- **Render judged recall output** (`MemoryWiring.judgedRecallOutcome`): `none` when nothing survives, else admitted block. -/
abbrev judgedOutcome : MemoryWiring.JudgedRecallConfig → Nat → List MemoryWire.Record → List MemoryRecallJudge.CandidateAnswer → Option String :=
  MemoryWiring.judgedRecallOutcome

/-- **Decode recall-judge answers** (`MemoryRecallJudge.answersOfReply`). -/
abbrev judgedAnswers : String → List MemoryWire.Record → LeanJson.Compat.Json → List MemoryRecallJudge.CandidateAnswer :=
  MemoryRecallJudge.answersOfReply

/-! ## The two tools (slice 9, `LungSpec.MemoryTools`)

Ordinary tool ports (`Lung.Ports.ToolPort`): the machine decides whether a call may run (known, valid, granted, not a repeat: the doom-loop guard and the call breaker apply as for any tool) and the port only runs it. What each one asks, what it answers and what the journal holds
is the spec's (`MemoryTools.search`, `retainCall`); the port reads the bearer, posts, stores a text and appends a record. A call that fails is loud: one `memory.tool_unavailable` record and one `[memory] <tool> failed: ...` line (`MemoryTools.toolFailure`), while the model's result stays the fixed line. A failure of the handler itself (a store or a journal that threw) is the spec's one fixed line, never an exception. -/

/-- **`memory_search`**: the attached banks asked for the query (`MemoryTools.search`), the outcome the spec settles, rendered in the recall's fence. `conn` makes the call (`connect`: the bearer read when the tool runs, never before). -/
abbrev searchPort : IO Post → MemoryPlan.Config → (Entry → IO Unit) → Lung.Ports.ToolPort :=
  MemoryRun.ioSearchPort ioHooks

/-- **`memory_retain`**: one note into the write bank (`MemoryTools.retainCall`). `count` is the number of notes this run holds (the next note's `n`; the hook that follows each intent moves it, so a note that was never intended never takes a number), `store` and `append` are
the run's own (the text stored, the journal's records), `hook` is the interpreter's (the simulated death after an intent, the test's). -/
abbrev retainPort : IO Post → MemoryPlan.Config → String → IO.Ref Nat → (String → IO Payload) →
    (Entry → IO Unit) → IO Unit → Lung.Ports.ToolPort :=
  MemoryRun.ioRetainPort ioHooks

/-- **The memory tools of a run** (`MemoryTools.toolsOf`): none with the switch off; each call records `memory.call`. -/
abbrev portsOf : Transport → Option MemoryWiring.Wiring → String → IO.Ref Nat → (String → IO Payload) →
    (Entry → IO Unit) → IO Unit → Array Lung.Ports.ToolPort :=
  MemoryRun.ioPortsOf ioHooks


/-! ## Zero-Disk Docs (I-23): HTTP ops, hydration, and `doc_read`/`doc_write`/`doc_list` ports -/

private def postDoc {α : Type} (post : Post) (c : MemoryPlan.Config) (req : MemoryWire.DocRequest)
    (decode : LeanJson.Compat.Json → α) (unavail : MemoryWire.Reason → α) : IO α := do
  if !(req.permitted c.banks && req.ok) then
    pure (unavail .scope)
  else
    match ← post req.toJson.compress with
    | .ok body =>
      match LeanJson.Compat.Json.parse body with
      | .ok j => pure (decode j)
      | .error _ => pure (unavail .malformed)
    | .error e => pure (unavail (MemoryRun.reasonOfError e))

/-- **`doc_get`**: fetch a document (latest or specific version) from an attached bank. -/
def docGet (post : Post) (c : MemoryPlan.Config) (bank path : String) (version : Option Nat := none) :
    IO MemoryWire.DocGetOutcome :=
  postDoc post c (.docGet bank path version)
    (fun j => MemoryWire.settleDocGet c.zdr c.banks ((MemoryWire.decodeDocGet j).forRequest (.docGet bank path version)))
    MemoryWire.DocGetOutcome.unavailable

/-- **`doc_put`**: write or update a document in an attached bank with optional optimistic-concurrency `expected_version`. -/
def docPut (post : Post) (c : MemoryPlan.Config) (bank path content : String)
    (expectedVersion : Option Nat := none) (author : String := "") (reason : String := "") :
    IO MemoryWire.DocPutOutcome :=
  postDoc post c (.docPut bank path content expectedVersion author reason)
    (fun j => MemoryWire.settleDocPut c.zdr c.banks (MemoryWire.decodeDocPut j))
    MemoryWire.DocPutOutcome.unavailable

/-- **`doc_list`**: list document metadata in an attached bank, optionally filtered by path prefix. -/
def docList (post : Post) (c : MemoryPlan.Config) (bank : String) (prefix_ : String := "") :
    IO MemoryWire.DocListOutcome :=
  postDoc post c (.docList bank prefix_)
    (fun j => MemoryWire.settleDocList c.zdr c.banks (MemoryWire.decodeDocList j))
    MemoryWire.DocListOutcome.unavailable

/-- **`doc_history`**: list version history entries for a document in an attached bank. -/
def docHistory (post : Post) (c : MemoryPlan.Config) (bank path : String) :
    IO MemoryWire.DocHistoryOutcome :=
  postDoc post c (.docHistory bank path)
    (fun j => MemoryWire.settleDocHistory c.zdr (MemoryWire.decodeDocHistory j))
    MemoryWire.DocHistoryOutcome.unavailable

/-- Extract `static_docs` and `dynamic_docs` hydration config from a memory profile JSON object. -/
abbrev docHydrationOf : LeanJson.Compat.Json → Except String MemoryWiring.DocHydrationConfig :=
  MemoryWiring.docHydrationOf

/-- Read `DocHydrationConfig` from `LUNG_MEMORY_PROFILE` via `get` (absent or invalid JSON yields empty config). -/
def docHydrationOfEnv (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String))) :
    IO MemoryWiring.DocHydrationConfig := do
  match ← get MemoryWiring.profileVar with
  | none => pure {}
  | some t =>
    match LeanJson.Compat.Json.parse t with
    | .error _ => pure {}
    | .ok j => pure ((MemoryWiring.docHydrationOf j).toOption.getD {})

/-- Hydrate `static_docs` once at `.commission` into the KV prefix-cached head. -/
def hydrateStaticDocs (tr : Transport) (w : Option MemoryWiring.Wiring) (docs : MemoryWiring.DocHydrationConfig)
    (store : String → IO Payload) (append : Entry → IO Unit) (cap key : Nat) :
    IO (Option (LungSpec.System.SEvent × Option String)) :=
  MemoryWiring.hydrateDocsBlock (connectFor tr w append) store IO.eprintln append
    "static_docs" cap (MemoryWiring.staticDocsDue w docs .commission) key

/-- Hydrate `dynamic_docs` at `.commission` or `.round` into the per-turn tail. -/
def hydrateDynamicDocs (tr : Transport) (w : Option MemoryWiring.Wiring) (docs : MemoryWiring.DocHydrationConfig)
    (mo : MemoryPlan.Moment) (store : String → IO Payload) (append : Entry → IO Unit) (cap key : Nat) :
    IO (Option (LungSpec.System.SEvent × Option String)) :=
  MemoryWiring.hydrateDocsBlock (connectFor tr w append) store IO.eprintln append
    "dynamic_docs" cap (MemoryWiring.dynamicDocsDue w docs mo) key

/-- Commission queue with `static_docs` head and `dynamic_docs` tail (`MemoryWiring.hydrateStartQueue`). -/
abbrev hydrateStartQueue : Option (LungSpec.System.SEvent × Option String) → Option (LungSpec.System.SEvent × Option String) →
    Option (LungSpec.System.SEvent × Option String) → Payload → List (LungSpec.System.SEvent × Option String) :=
  MemoryWiring.hydrateStartQueue

/-- Round queue with `dynamic_docs` tail (`MemoryWiring.hydrateContQueue`). -/
abbrev hydrateContQueue : Option (LungSpec.System.SEvent × Option String) → Option (LungSpec.System.SEvent × Option String) →
    List (LungSpec.System.SEvent × Option String) → List (LungSpec.System.SEvent × Option String) :=
  MemoryWiring.hydrateContQueue

/-- **`doc_read`** tool port (`MemoryTools.docReadPortM`). -/
def docReadPort (conn : IO Post) (c : MemoryPlan.Config) (append : Entry → IO Unit) : Lung.Ports.ToolPort :=
  MemoryTools.docReadPortM conn c append IO.eprintln

/-- **`doc_write`** tool port (`MemoryTools.docWritePortM`) with intent-before-post journaling. -/
def docWritePort (conn : IO Post) (c : MemoryPlan.Config) (runId : String) (count : IO.Ref Nat)
    (store : String → IO Payload) (append : Entry → IO Unit) (hook : IO Unit) : Lung.Ports.ToolPort :=
  MemoryTools.docWritePortM conn c runId count.get (count.modify (· + 1)) store append IO.eprintln hook

/-- **`doc_list`** tool port (`MemoryTools.docListPortM`). -/
def docListPort (conn : IO Post) (c : MemoryPlan.Config) (append : Entry → IO Unit) : Lung.Ports.ToolPort :=
  MemoryTools.docListPortM conn c append IO.eprintln

/-- **The `doc_*` tool ports of a run**: `doc_read`, `doc_write`, `doc_list` when memory is on with attached banks. -/
def docPortsOf (tr : Transport) (w : Option MemoryWiring.Wiring) (runId : String) (count : IO.Ref Nat)
    (store : String → IO Payload) (append : Entry → IO Unit) (hook : IO Unit) : Array Lung.Ports.ToolPort :=
  match w with
  | none => #[]
  | some x =>
    if !x.config.on || x.config.banks.isEmpty then #[]
    else
      let conn := connectObserved tr x.config.zdr x.config.banks append x.settings
      #[ docReadPort conn x.config append
       , docWritePort conn x.config runId count store append hook
       , docListPort conn x.config append ]

/-- **The `doc_*` tool ports gated by `DocHydrationConfig`**: emitted when `static_docs` or `dynamic_docs` is configured. -/
def docPortsFor (tr : Transport) (w : Option MemoryWiring.Wiring) (docs : MemoryWiring.DocHydrationConfig)
    (runId : String) (count : IO.Ref Nat) (store : String → IO Payload) (append : Entry → IO Unit)
    (hook : IO Unit) : Array Lung.Ports.ToolPort :=
  if docs.staticDocs.isSome || docs.dynamicDocs.isSome then
    docPortsOf tr w runId count store append hook
  else #[]

/-- **All memory + doc tool ports of a run**: `portsOf` plus `docPortsFor` when doc hydration is configured. -/
def allPortsOf (tr : Transport) (w : Option MemoryWiring.Wiring) (docs : MemoryWiring.DocHydrationConfig)
    (runId : String) (count : IO.Ref Nat) (store : String → IO Payload) (append : Entry → IO Unit)
    (hook : IO Unit) : Array Lung.Ports.ToolPort :=
  portsOf tr w runId count store append hook ++ docPortsFor tr w docs runId count store append hook

/-- **Whether `--recover` has any unsettled `doc.write` intents** when memory is on (`MemoryRetain.docResendOwed`). -/
abbrev docResendOwed : Option MemoryWiring.Wiring → List Entry → Bool :=
  MemoryRetain.docResendOwed

/-- **Replay unsettled `doc.write` intents** for `--recover`: guarded by `docResendOwed`, connects with
`memory.call` accounting, and posts each pending `doc_put` via `MemoryRetain.sendDocWrites`, never throwing. -/
def resendDocWrites (tr : Transport) (w : Option MemoryWiring.Wiring)
    (append : Entry → IO Unit) (es : List Entry) : IO Unit := do
  match w with
  | none => pure ()
  | some x =>
    let pend := MemoryRetain.pendingDocWrites es
    if pend.isEmpty then pure ()
    else
      try
        let post ← connectObserved tr x.config.zdr x.config.banks append x.settings
        MemoryRetain.sendDocWrites post append IO.eprintln x.config pend
      catch e =>
        IO.eprintln s!"[memory] doc replay failed: {e}"



/-! ## Queryable Memory: Write-time Skeletal Epochs (`/epochs/put`) & Ambient Pre-Turn Ghost Probe (`/ghost-probe`) -/

/-- **`memory_probe`** tool port (`POST /ghost-probe`) when memory is on with attached banks. -/
def probePortsOf (tr : Transport) (w : Option MemoryWiring.Wiring) (append : Entry → IO Unit) : Array Lung.Ports.ToolPort :=
  match w with
  | none => #[]
  | some x =>
    if !x.config.on || x.config.banks.isEmpty then #[]
    else
      let conn := connectObserved tr x.config.zdr x.config.banks append x.settings
      #[ QueryableMemory.probePortM conn x.config append IO.eprintln ]

/-- Archive orthogonal session epochs (`POST /epochs/put`) at the end of a run.
    Best-effort & unfailing: never throws and never alters the run's outcome or exit code. -/
def archiveEpochs (tr : Transport) (w : Option MemoryWiring.Wiring)
    (agentId sessionId rawWireUri : String) (es : List Entry) (append : Entry → IO Unit) : IO Unit := do
  match w with
  | none => pure ()
  | some x =>
    match x.config.writeBank with
    | none => pure ()
    | some bank =>
      if !x.config.on then pure ()
      else
        let reqs := QueryableMemory.epochPutRequestsOf bank agentId sessionId rawWireUri es
        if reqs.isEmpty then pure ()
        else
          try
            let post ← connectFor tr w append x.settings
            for r in reqs do
              let _ ← post r.toJson.compress
          catch _ => pure ()

/-- Pre-turn ambient Ghost Rehydration (`POST /ghost-probe`, Approach A).
    Returns `some fencedClues` only when the provider replies with non-degraded, non-empty clues;
    never throws and returns `none` on any failure or degraded response. -/
def ambientProbe (tr : Transport) (w : Option MemoryWiring.Wiring)
    (mo : MemoryPlan.Moment) (msg : String) (append : Entry → IO Unit) : IO (Option String) := do
  match QueryableMemory.ambientProbeBank w mo msg with
  | none => pure none
  | some (x, bank) =>
    try
      let post ← connectFor tr w append x.settings
      QueryableMemory.ambientProbeCall post bank msg
    catch _ => pure none

end Lung.Memory
