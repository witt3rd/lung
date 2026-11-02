import Lean.Data.Json
import LungSpec
import Lung.Llm
import Lung.Python
import Lung.Limits
import Lung.Redact
import Lung.Jnl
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

/-- The one tool of a solo coder. Tool name 0 is "unknown". -/
def pythonTool : ToolName := 1

/-- The profile of a solo Python agent, from its limits. A profile is data. -/
def soloProfile (lim : Lung.Limits) : Profile where
  id := 0
  reg := ⟨fun t => t == pythonTool, fun t a => t == pythonTool && a != 0⟩
  rules := [fun t => if t == pythonTool then some .allow else none]
  route := 0
  limits := { window := lim.window, reserve := lim.reserve, admitCap := lim.admitCap, budget := lim.budget,
              spendCap := lim.budget + 1, turnsPerMin := 0, quotaPerHour := lim.callsPerHour }
  memoryScope := 0
  kids := []

structure Env where
  store   : IO.Ref (Array String)              -- every text, out of line; handle 0 is the system text
  calls   : IO.Ref (Array Lung.Native.Call)    -- the provider's calls, by the machine's call id
  sandbox : Lung.Py.Sandbox
  lim     : Lung.Limits
  model   : String
  base    : String
  key     : String
  cp      : Option String
  sysText : String
  journal : Option Lung.Jnl.Journal := none     -- every input event and every stored text is recorded here first
  crashAfter : Option Nat := none               -- test hook: die right after the n-th persisted event, before its effects
  persisted : IO.Ref Nat

def put (e : Env) (s0 : String) : IO Payload := do
  let s := Lung.redactText s0                    -- the one door into the store
  let h ← e.store.modifyGet fun a => (a.size, a.push s)
  if let some j := e.journal then j.append (.put h s)      -- write-ahead: the text is durable before anything refers to it
  pure (.ref h (Lung.Llm.estimateTokens s))

/-- Text that goes into the context is never refused for being big: past the cap its head and tail are kept and the whole is
written where the agent can read it back. -/
def excerpt (e : Env) (out : String) : IO String := do
  if out.length ≤ e.lim.excerptChars then return out
  let dir := e.sandbox.cfg.store / "spill"
  IO.FS.createDirAll dir
  let n := (← e.store.get).size
  let path := dir / s!"out-{n}.txt"
  IO.FS.writeFile path out
  let half := e.lim.excerptChars / 2
  pure ((out.take half).toString ++ s!"\n[... {out.length - 2 * half} characters omitted; the full text ({out.length} characters) is saved at {path}: read(path, offset=..) pages it ...]\n" ++ (out.drop (out.length - half)).toString)

/-- One model call. A transport or provider failure is classified, never thrown. -/
def callModel (e : Env) (req : LlmReq) : IO SEvent := do
  let st ← e.store.get
  if req.delayMs > 0 then
    let j ← IO.rand 80 120
    IO.sleep (min (req.delayMs * j / 100) (max req.delayMs 120000)).toUInt32
  let msgs2 := #[("system", e.sysText)] ++ Lung.Native.render st req.context
  let msgs1 := if req.final && !req.handoff then
      msgs2.push ("user", "This is your last call. Answer now in plain text from what you have; do not use a tool call.") else msgs2
  let msgs := if req.handoff then
      msgs2.push ("user", (if req.summary then Lung.Llm.summaryPrompt e.lim.window else Lung.Llm.handoffPrompt e.lim.window) ++ Lung.Llm.handleIndex req.context)
    else msgs1
  let body := Lung.Llm.chatBody e.model e.lim.maxTokens msgs (some Lung.Native.tools) (req.final || req.handoff) true
  IO.eprintln s!"[core] LLM call -> {e.model} ({req.context.length} blocks)"
  match ← (Lung.Llm.chat e.cp e.base e.key body e.lim.httpMs.toUInt32 (msgs.back?.map (·.1) != some "user")).toBaseIO with
  | .error err =>
    let (f, msg) := Lung.classifyError (toString err)
    IO.eprintln s!"[core] provider failure ({repr f.cls}): {msg}"
    pure (.llmFailed f)
  | .ok resp =>
    match Lung.Native.parseReply resp with
    | .error err => IO.eprintln s!"[core] bad reply: {err}"; pure (.llmFailed ⟨.output, none⟩)
    | .ok r =>
      let text := if req.handoff then (r.content.take (3 * (e.lim.window / 8) - 3)).toString else r.content
      let cutOff := Lung.Native.finishReason resp == some "length" && !req.handoff && !req.final
      let native := if req.handoff || req.final then #[] else r.calls
      -- the machine's calls: ids are its own; a call whose arguments do not parse has args handle 0 (refused as bad arguments)
      let base := (← e.calls.get).size
      e.calls.modify (· ++ native)
      let mut cs : List ToolCall := []
      for i in [0:native.size] do
        let c := native[i]!
        let code? := (Json.parse c.args).toOption.bind fun j => (j.getObjVal? "code").toOption.bind (·.getStr?.toOption)
        let args ← match code? with
          | some _ => do
            match ← put e c.args with | .ref h _ => pure h | .failure _ => pure 0
          | none => pure 0
        cs := cs ++ [⟨base + i, if c.name == "python" then pythonTool else 0, args⟩]
      let payload ← put e (if native.isEmpty then text else Lung.Native.encodeAssistant text native)
      pure (.llmReply payload r.cost cs cutOff)

/-- One tool call: run Python in the jail and answer with its (excerpted) result, paired by the machine's call id. -/
def runCall (e : Env) (c : ToolCall) : IO SEvent := do
  let call := (← e.calls.get)[c.id]!
  let code := ((Json.parse call.args).toOption.bind fun j => (j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).getD ""
  let r ← e.sandbox.strike code
  let msg ← excerpt e r.render
  IO.eprintln s!"[core] python call {c.id} -> {msg.length} chars"
  match ← put e (Lung.Native.encodeToolResult call.id msg) with
  | .ref h n => pure (.toolDone ⟨c.id, if r.ok then .ok n else .failed⟩ h n)
  | .failure _ => pure (.toolDone ⟨c.id, .failed⟩ 0 0)

/-- A batch. Python's guest is one process with shared variables, so this handler runs its calls one after another; a handler
for a parallel-safe tool would run them concurrently, and the machine accepts the answers in any order. -/
def runBatch (e : Env) (batch : List ToolCall) : IO (List SEvent) := do
  let mut out : List SEvent := []
  for c in batch do out := out ++ [← runCall e c]
  pure out

/-- Run the machine to quiescence. Returns the agent's final report. -/
partial def drive (p : Profile) (e : Env) (t : Turn) (q : List SEvent) (report : IO.Ref (Option String)) : IO Turn := do
  match q with
  | [] => pure t
  | ev :: rest =>
    let (t', effs) := (journaled turnCore).step p t ev
    let mut more : List SEvent := []
    for x in effs do
      match x with
      | .send _ (.ref h _) => report.set (some ((← e.store.get)[h]!))
      | .send _ (.failure k) => report.set (some s!"[failed: {repr k}]")
      | .persist ev =>
        -- the first effect of every step: the input is durable before any other effect of the step runs
        if let some j := e.journal then j.append (.ev ev)
        let n ← e.persisted.modifyGet fun n => (n + 1, n + 1)
        if e.crashAfter == some n then
          IO.eprintln s!"[crash] simulated process death after persisting event {n}, before its effects"
          IO.Process.exit 9
      | .callLlm req => more := more ++ [← callModel e req]
      | .runTools b => more := more ++ (← runBatch e b)
      | _ => pure ()
    drive p e t' (rest ++ more) report

/-- The state a journal holds: its limits, the stored texts, and the machine replayed over the recorded events. -/
def rebuild (entries : Array Lung.Jnl.Entry) : Except String (Lung.Limits × Array String × List SEvent) := do
  let some (.header hj) := entries.find? (fun | .header _ => true | _ => false) | throw "journal has no header record"
  let some lim := (Json.parse hj).toOption.bind Lung.Limits.ofJson | throw "journal header is not a limits record"
  let mut store : Array String := #[]
  let mut evs : Array SEvent := #[]
  for en in entries do
    match en with
    | .put h t => if h != store.size then throw s!"journal: store record {h} out of order" else store := store.push t
    | .ev x => evs := evs.push x
    | .header _ => pure ()
  pure (lim, store, evs.toList)

end Lung.Interp
