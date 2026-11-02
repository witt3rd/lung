import Lean.Data.Json
import LungSpec
import Lung.Llm
import Lung.Python
import Lung.Limits
import LungSpec.Policy
import Lung.Jnl
import Lung.InboxPort
import Lung.Verifier
import Lung.Ports
import Lung.Models
/-! # The interpreter (decision 0007, migration step 3)

The whole driver, as it ought to be: run the proved machine (`LungSpec.System.turnCore`'s step) and answer its effects with
handlers. Everything that decides anything (the loop, the budget, the tool checks, the pairing, the order of results, the
context) is `turnStep`; this module only performs what it asks:

* `callLlm`  -> one model call (`callModel`), answered by one `llmReply` or `llmFailed` event;
* `runTools` -> the batch's calls (`runCall`), each answered by one `toolDone` event;
* `send`     -> the agent's report to its commissioner.

The handlers are the trust boundary named in `LungSpec.System.HandlerSpec`: a call answered exactly once, a result excerpted to
the admission cap, a call whose arguments do not parse marked with args handle 0 (`valid` refuses it). -/
open LungSpec LungSpec.System Lean

namespace Lung.Interp

/-- A profile, from its limits and how many tools it has (tool names are 1 .. n; 0 is "unknown"). A profile is data: a role is a
different `ports` list, a different system text and different gates, never a different code path. -/
def profileOf (lim : Lung.Limits) (nTools : Nat) (gateRounds : Nat := 0) : Profile where
  id := 0
  reg := ⟨fun t => 1 ≤ t && t ≤ nTools, fun t a => 1 ≤ t && t ≤ nTools && a != 0⟩
  rules := [fun t => if 1 ≤ t && t ≤ nTools then some .allow else none]
  route := 0
  limits := { window := lim.window, reserve := lim.reserve, admitCap := lim.admitCap, budget := lim.budget,
              spendCap := lim.budget + 1, turnsPerMin := 0, quotaPerHour := lim.callsPerHour }
  memoryScope := 0
  kids := []
  gateRounds := gateRounds

/-- What a run measured (cache coherence, model drift). -/
structure Stats where
  calls : Nat := 0
  prompt : Nat := 0
  cached : Nat := 0
  drift : Nat := 0
  breaks : Nat := 0
  prevCtx : List Block := []
  prevEpoch : Nat := 0

structure Env where
  store   : IO.Ref (Array String)              -- every text, out of line; handle 0 is the system text
  calls   : IO.Ref (Array Lung.Native.Call)    -- the provider's calls, by the machine's call id
  tools   : Array Lung.Ports.ToolPort           -- tool name i+1 is `tools[i]`
  sandbox : Option Lung.Py.Sandbox := none       -- the jail (verify commands run in it)
  spillDir : System.FilePath                     -- where an over-long text is kept whole
  pump    : IO (List String) := pure []          -- messages from outside (members that finished): moved into the inbox
  lim     : Lung.Limits
  model   : String
  base    : String
  key     : String
  cp      : Option String
  sysText : String
  journal : Option Lung.Jnl.Journal := none     -- every input event and every stored text is recorded here first
  crashAfter : Option Nat := none               -- test hook: die right after the n-th persisted event, before its effects
  persisted : IO.Ref Nat
  stats : IO.Ref Stats
  inbox : Option Lung.InboxPort.Backend := none   -- where the commissioner (or anyone) steers this agent
  seen : IO.Ref (List String)                      -- inbox ids already recorded in the journal
  gate : Option Lung.Verifier.Cfg := none                    -- the verifier's checks (the policy around them is the machine's)

def put (e : Env) (s0 : String) : IO Payload := do
  let s := LungSpec.Policy.redactText s0                    -- the one door into the store
  let h ← e.store.modifyGet fun a => (a.size, a.push s)
  if let some j := e.journal then j.append (.put h s)      -- write-ahead: the text is durable before anything refers to it
  pure (.ref h (Lung.Llm.estimateTokens s))

/-- Text that goes into the context is never refused for being big: past the cap its head and tail are kept and the whole is
written where the agent can read it back. -/
def excerpt (e : Env) (out : String) : IO String := do
  if out.length ≤ e.lim.excerptChars then return out
  let dir := e.spillDir
  IO.FS.createDirAll dir
  let n := (← e.store.get).size
  let path := dir / s!"out-{n}.txt"
  IO.FS.writeFile path out
  let half := e.lim.excerptChars / 2
  pure ((out.take half).toString ++ s!"\n[... {out.length - 2 * half} characters omitted; the full text ({out.length} characters) is saved at {path}: read(path, offset=..) pages it ...]\n" ++ (out.drop (out.length - half)).toString)

/-- One model call. A transport or provider failure is classified, never thrown. -/
def callModel (e : Env) (req : LlmReq) : IO (List SEvent) := do
  let st ← e.store.get
  -- cache coherence (decision 0002): each request must extend the previous one, or carry a higher epoch
  let sx ← e.stats.get
  let extends_ := sx.prevCtx.isPrefixOf req.context
  IO.eprintln s!"[core] request: {req.context.length} blocks, ~{ctxSize req.context} tokens (window {e.lim.window}), epoch {req.epoch}, extends previous: {extends_}"
  if !extends_ && !(req.epoch > sx.prevEpoch) && sx.prevCtx.length > 0 then
    IO.eprintln "[core] SPEC VIOLATION: silent cache break"
  e.stats.modify fun x => { x with prevCtx := req.context, prevEpoch := req.epoch, breaks := x.breaks + (if req.epoch > sx.prevEpoch then 1 else 0) }
  -- the spec's `issue_request_fits_or_stuck`: elision did all it could and it still does not fit: not sent
  if ctxSize req.context > e.lim.window then
    IO.eprintln "[core] request does not fit the prompt limit even after elision; not sent (overflow)"
    return [.llmFailed ⟨.overflow, none⟩]
  if req.delayMs > 0 then
    let j ← IO.rand 80 120
    IO.sleep (min (req.delayMs * j / 100) (max req.delayMs 120000)).toUInt32
  let msgs2 := #[("system", e.sysText)] ++ Lung.Native.render st req.context
  let msgs1 := if req.final && !req.handoff then
      msgs2.push ("user", "This is your last call. Answer now in plain text from what you have; do not use a tool call.") else msgs2
  let msgs := if req.handoff then
      msgs2.push ("user", (if req.summary then Lung.Llm.summaryPrompt e.lim.window else Lung.Llm.handoffPrompt e.lim.window) ++ Lung.Llm.handleIndex req.context)
    else msgs1
  let body := Lung.Llm.chatBody e.model e.lim.maxTokens msgs (some (Json.arr (e.tools.map (·.schema)))) (req.final || req.handoff) true
  IO.eprintln s!"[core] LLM call -> {e.model} ({req.context.length} blocks)"
  match ← (Lung.Llm.chat e.cp e.base e.key body e.lim.httpMs.toUInt32 (msgs.back?.map (·.1) != some "user")).toBaseIO with
  | .error err =>
    let (f, msg) := Lung.classifyError (toString err)
    IO.eprintln s!"[core] provider failure ({repr f.cls}): {msg}"
    pure [.llmFailed f]
  | .ok resp =>
    match Lung.Native.parseReply resp with
    | .error err => IO.eprintln s!"[core] bad reply: {err}"; pure [.llmFailed ⟨.output, none⟩]
    | .ok r =>
      if let some served := Lung.Native.servedModel resp then
        unless LungSpec.Policy.sameModel e.model served do
          e.stats.modify fun x => { x with drift := x.drift + 1 }
          IO.eprintln s!"[drift] configured {e.model}, the provider served {served}"
      if let some (pt, ct) := Lung.Llm.parseCache resp then
        IO.eprintln s!"[core] usage: prompt {pt} tokens, cached {ct}"
        e.stats.modify fun x => { x with calls := x.calls + 1, prompt := x.prompt + pt, cached := x.cached + ct }
      let text := if req.handoff then (r.content.take (3 * (e.lim.window / 8) - 3)).toString else r.content
      let cutOff := Lung.Native.finishReason resp == some "length" && !req.handoff && !req.final
      let native := if req.handoff || req.final then #[] else r.calls
      -- the machine's calls: ids are its own; a call whose arguments do not parse has args handle 0 (refused as bad arguments)
      let base := (← e.calls.get).size
      e.calls.modify (· ++ native)
      let mut cs : List ToolCall := []
      for i in [0:native.size] do
        let c := native[i]!
        -- the port's own name picks the tool; arguments that do not parse or fit its schema are marked with handle 0 (the machine refuses)
        let idx? := e.tools.findIdx? (·.name == c.name)
        let args ← match idx?, (Json.parse c.args).toOption with
          | some idx, some j =>
            if e.tools[idx]!.valid j then (match ← put e c.args with | .ref h _ => pure h | .failure _ => pure 0) else pure 0
          | _, _ => pure 0
        cs := cs ++ [⟨base + i, match idx? with | some idx => idx + 1 | none => 0, args⟩]
      let payload ← put e (if native.isEmpty then text else Lung.Native.encodeAssistant text native)
      let reply : SEvent := .llmReply payload r.cost cs cutOff
      if cutOff then
        -- a reply the provider cut off is never a finish: the agent is told, as a steer ahead of the reply, and carries on
        IO.eprintln s!"[core] the provider cut the reply off (finish_reason length): {r.calls.size} tool call(s) in it are not run"
        match ← put e "[your last reply was cut off by the provider's output limit, so no tool call in it was run. Continue in smaller steps.]" with
        | .ref h n => pure [.deliver .owner ⟨1, .ref h n⟩, reply]
        | .failure _ => pure [reply]
      else pure [reply]

/-- The verifier handler: ask the port whether this finish may stand; a refusal's feedback is stored for the agent to read. -/
def runGate (e : Env) (reply : Payload) : IO SEvent := do
  let some g := e.gate | return .gateDone true 0 0
  let st ← e.store.get
  let text := match reply with | .ref h _ => st[h]! | .failure _ => ""
  let strike (cmd : String) : IO (Bool × String) := do
    let some sb := e.sandbox | pure (false, "[no jail to run the verify command in]")
    let r ← sb.strike s!"sh({repr cmd}, timeout=900)"
    pure (r.ok, r.render)
  let changed : IO Bool := do
    let o ← IO.Process.output { cmd := "git", args := #["-C", g.workdir, "status", "--porcelain"] }
    pure (!o.stdout.trimAscii.isEmpty)
  match ← Lung.Verifier.check g text strike changed (excerpt e) with
  | none => IO.eprintln "[gate] passed"; pure (.gateDone true 0 0)
  | some msg =>
    IO.eprintln s!"[gate] refused: {msg.take 100}"
    match ← put e (← excerpt e msg) with
    | .ref h n => pure (.gateDone false h n)
    | .failure _ => pure (.gateDone false 0 0)

/-- One tool call, run by its port and answered with the (excerpted) result, paired by the machine's call id. -/
def runCall (e : Env) (c : ToolCall) : IO SEvent := do
  let call := (← e.calls.get)[c.id]!
  let port := e.tools[c.tool - 1]!
  let (ran, text) ← port.run call.args
  let msg ← excerpt e text
  IO.eprintln s!"[core] {port.name} call {c.id} -> {msg.length} chars"
  match ← put e (Lung.Native.encodeToolResult call.id msg) with
  | .ref h n => pure (.toolDone ⟨c.id, if ran then .ok n else .failed⟩ h n)
  | .failure _ => pure (.toolDone ⟨c.id, .failed⟩ 0 0)

/-- A batch. Python's guest is one process with shared variables, so this handler runs its calls one after another; a handler
for a parallel-safe tool would run them concurrently, and the machine accepts the answers in any order. -/
def runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) := do
  let mut out : List SEvent := []
  for c in batch do out := out ++ [← runCall e c]
  pure out

/-- The inbox, polled at every boundary: what `intake` (the proved decision) accepts becomes input events, before whatever is already
queued, so a steer is buffered ahead of the reply being applied. Items already recorded in the journal are only acknowledged. -/
def poll (e : Env) : IO (List (SEvent × Option String)) := do
  let some ib := e.inbox | return []
  -- messages from outside (members that finished) arrive in the inbox like any other: one door in
  for m in ← e.pump do
    let id := s!"pump-{← IO.monoNanosNow}-{hash m}"
    let _ ← ib.send id m
  let items ← ib.list
  let seen ← e.seen.get
  for it in items do
    if seen.contains it.id then ib.ack it.id        -- recorded before a crash took the acknowledgement
  let fresh := intake seen (items.toList.map fun it => ⟨it.id, 1, .owner⟩)
  let mut out : List (SEvent × Option String) := []
  for m in fresh do
    let some it := items.find? (·.id == m.id) | continue
    let text ← excerpt e s!"[steer from your parent: {it.text}]"
    IO.eprintln s!"[steer] {it.id}: {it.text.take 100}"
    match ← put e text with
    | .ref h n => out := out ++ [(inboxEvent e.lim.admitCap m h n, some m.id)]
    | .failure _ => pure ()
  e.seen.modify (fresh.map (·.id) ++ ·)
  pure out

/-- Run the host loop to quiescence. All ordering is `hostStep` (proved: the record comes first, the inbox item is acknowledged right
after it, a steer goes ahead of what is queued); this function performs the actions it returns, in order, and nothing else. -/
partial def drive (p : Profile) (e : Env) (h : Host) (report : IO.Ref (Option String)) : IO Turn := do
  -- an agent not yet commissioned has nothing to be steered about: its first event is the commission
  let fresh ← (if h.turn.agent.phase == .idle && !h.queue.isEmpty then pure [] else poll e)
  match hostStep p h fresh with
  | none => pure h.turn
  | some (h', acts) =>
    let mut produced : List (SEvent × Option String) := []
    for a in acts do
      match a with
      | .record ev src =>
        if let some j := e.journal then j.append (.ev ev src)
        let n ← e.persisted.modifyGet fun n => (n + 1, n + 1)
        if e.crashAfter == some n then
          IO.eprintln s!"[crash] simulated process death after recording event {n}, before its effects"
          IO.Process.exit 9
      | .ack id => if let some ib := e.inbox then ib.ack id
      | .callLlm req => produced := produced ++ (← callModel e req).map (·, none)
      | .runTools b => produced := produced ++ (← runBatch e b).map (·, none)
      | .gate reply => produced := produced ++ [(← runGate e reply, none)]
      | .report (.ref h0 _) =>
        let r ← report.get
        if r.isNone then report.set (some ((← e.store.get)[h0]!))
      | .report (.failure k) =>
        let r ← report.get
        if r.isNone then report.set (some s!"[failed: {repr k}]")
    drive p e (h'.enqueue produced) report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent × List String) := do
  let some (.header hj) := entries.find? (fun | .header _ => true | _ => false) | throw "journal has no header record"
  let some lim := (Json.parse hj).toOption.bind Lung.Limits.ofJson | throw "journal header is not a limits record"
  let mut store : Array String := #[]
  let mut evs : Array SEvent := #[]
  let mut srcs : List String := []
  for en in entries do
    match en with
    | .put h t => if h != store.size then throw s!"journal: store record {h} out of order" else store := store.push t
    | .ev x src =>
      evs := evs.push x
      if let some i := src then srcs := i :: srcs
    | .header _ => pure ()
  pure (lim, store, evs.toList, srcs)

end Lung.Interp
