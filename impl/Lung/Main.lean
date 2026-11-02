import Lung.Runtime
import Lung.JournalIO
import Lung.Durable
import Lung.Admission
import Lung.Cost
import Lung.Breaker
import Lung.Limits
import Lung.Models
import Lung.Inbox
import Lung.Redact
import Lung.Copilot
import Lung.Python
import Lung.Instructions
import Lung.Native
import Lung.Fleet
import Lung.Ledger
import Lung.Chief
import Lung.ToolRead
import Lung.Http
import Lung.ClassifyTest
import Lean.Data.Json
/-! `lung-agent "prompt"`: the first real LLM call through the verified loop.

Topology: 0 principal, 1 chief, 2 steward (stub sink), 3 crew = the agent. The steward commissions
the agent with the prompt; the agent calls the model and reports the reply back to the steward.
Payloads are handles into an out-of-line store (the spec's `Payload := Nat`). -/
open LungSpec Lean

/-- Actor behaviours in this demo: the verified agent, or a sink that records its last report. -/
inductive Beh where
  | agent (a : Agent)
  | sink (got : Option Payload)
  deriving Inhabited

def step (b : Beh) (ev : Event) : Beh × List Effect :=
  match b with
  | .agent a => let r := agentStepH (fun _ => false) a ev; (.agent r.1, r.2)
  | .sink _ =>
    match ev with
    | .deliver e => (.sink (some e.payload), [])
    | .sys _ => (b, [])
    | .cancel => (b, [])

/-- 0 principal, 1 chief, 2 steward, 3 crew (all under the steward). -/
def topo : Topology where
  role a := match a with
    | 0 => some .principal | 1 => some .chief | 2 => some .steward | 3 => some .crew | 4 => some .crew | _ => none
  parent a := match a with
    | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 2 | _ => none

/-- Rough token estimate (bytes / 3, deliberately high; rung's rule). Fixed at admission. -/
def estimateTokens (text : String) : Nat := (text.utf8ByteSize + 2) / 3

/-- The request body for a context: each block is a message, in order, byte for byte. -/
def chatBody (model : String) (maxTokens : Option Nat) (msgs : Array (String × String))
    (tools : Option Json := none) (toolsOff : Bool := false) (stream : Bool := true) : String :=
  -- a role of `@json` carries a whole provider message (a native assistant turn with tool calls, or a tool result)
  let base := [("model", Json.str model),
    ("messages", Json.arr (msgs.map fun (role, text) =>
      if role == "@json" then ((Json.parse text).toOption.getD Json.null)
      else Json.mkObj [("role", role), ("content", text)])),
    ]
  -- no `max_tokens` unless one was asked for: lung does not limit what a model may produce
  let base := match maxTokens with | some n => base ++ [("max_tokens", Json.num n)] | none => base
  -- stream by default: a non-streaming reply can be capped by the provider whatever we send
  let base := if stream then base ++ [("stream", Json.bool true), ("stream_options", Json.mkObj [("include_usage", Json.bool true)])] else base
  let extra := match tools with
    | some t => [("tools", t)] ++ (if toolsOff then [("tool_choice", Json.str "none")] else [])
    | none => []
  (Json.mkObj (base ++ extra)).compress

/-- The reply text and the call's cost in tokens (`usage.total_tokens`; 0 if absent, which the
spec still charges as one unit). -/
def parseReply (resp : String) : Except String (String × Nat) := do
  let j ← Json.parse resp
  let c ← j.getObjVal? "choices"
  let m ← (← c.getArrVal? 0).getObjVal? "message"
  let text ← (← m.getObjVal? "content").getStr?
  if text.trimAscii.isEmpty then throw "empty reply"   -- an empty answer is a failed call (retried), never an answer
  let u := (j.getObjVal? "usage").toOption
  let nat (k : String) : Option Nat := u.bind fun u => (u.getObjVal? k).toOption.bind fun t => t.getNat?.toOption
  let cached := (u.bind fun u => (u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  -- cost-weighted (Lung.Cost); falls back to total_tokens if the provider omits the split
  let cost := match nat "prompt_tokens", nat "completion_tokens" with
    | some p, some c => Lung.weightedCost p cached c
    | _, _ => (nat "total_tokens").getD 0
  pure (text, cost)

/-- Provider-reported prompt tokens and cached prompt tokens, when present (cache coherence, M2). -/
def parseCache (resp : String) : Option (Nat × Nat) := do
  let j ← (Json.parse resp).toOption
  let u ← (j.getObjVal? "usage").toOption
  let pt ← (u.getObjVal? "prompt_tokens").toOption >>= fun t => t.getNat?.toOption
  let ct := ((u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  pure (pt, ct)

/-- One raw chat-completions call (a server-sent-event stream when the provider streams). With a Copilot profile the
bearer and host are resolved *per request* (the credential is minted on demand), the editor headers are added, and a
401 forces one refresh and one retry (never a loop). A missing login or a refused exchange is an `auth` failure naming
the fix. -/
def chatRaw (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) : IO String := do
  -- the machine-wide call breaker (Lung.Breaker): every model call from any lung process passes it first
  match ← Lung.Breaker.check with
  | .error why => throw (IO.userError s!"lung:http402:-1:{why}")     -- a quota failure: never retried
  | .ok () => pure ()
  match cp with
  | none => Lung.httpPost (base ++ "/chat/completions") key body timeoutMs cancel
  | some prof => do
    let go (force : Bool) : IO String := do
      let (tok, b) ← try Lung.Copilot.bearer prof force
        catch e => throw (IO.userError s!"lung:http401:-1:{e}")
      Lung.httpRequest "POST" (b ++ "/chat/completions") tok (Lung.Copilot.requestHeaders agentInit)
        "application/json" body timeoutMs cancel
    try go false
    catch e =>
      -- a stale bearer is refused as 401, or as a malformed Authorization header: refresh once
      let (f, msg) := Lung.classifyError (toString e)
      if f.cls == .auth || (f.cls == .invalid && msg.contains "uthorization") then go true else throw e

/-- One chat-completions call, normalised: a streamed reply is folded into the JSON a non-streaming call returns. -/
def chat (cp : Option String) (base key body : String) (timeoutMs : UInt32) (agentInit : Bool)
    (cancel : UInt32 := Lung.Cancel.none) : IO String := do
  Lung.Native.normalize <$> chatRaw cp base key body timeoutMs agentInit cancel

def cap : Nat := 8

/-- The house default model per route: claude-sonnet-5.5 through GitHub Copilot (preferred), else
deepseek/deepseek-v4.1-flash-1017 through OpenRouter. `LUNG_MODEL` overrides. -/
def defaultModel (copilot : Bool) : String :=
  if copilot then "claude-sonnet-5.5" else "deepseek/deepseek-v4.1-flash-1017"

/-- Supervisor restart (`Agent.restart`): replace the failed child by a fresh agent with the budget it had
left, and clear the steward's last report. Journaled as `Entry.restart`, so replay reproduces it. -/
def applyRestart (rt : Lung.Rt Beh) (a : Nat) : Lung.Rt Beh :=
  match rt.st[a]? with
  | some (.agent old) => { rt with st := (rt.st.set! a (.agent (Agent.restart old))).set! 2 (.sink none) }
  | _ => rt

def nActors : Nat := 5

def initRt (lim : Lung.Limits) (bySum : Bool) : Lung.Rt Beh :=
  { st := #[.sink none, .sink none, .sink none, .agent (Agent.init lim.budget lim.reserve lim.admitCap lim.window true bySum), .sink none],
    mail := Array.replicate nActors [], sys := Array.replicate nActors [],
    llm := Array.replicate nActors none, cancel := Array.replicate nActors false }

/-- The tool-call syntax the model is taught: a reply whose first line is `TOOL read_file PATH PAGE` or
`TOOL recall HANDLE PAGE`. Returns (tool id, argument, page). -/
def parseToolCall (text : String) : Option (Nat × String × Nat) :=
  match (text.trimAscii.toString.splitOn "\n").head?.map (fun l => l.trimAscii.toString.splitOn " ") with
  | some ["TOOL", "read_file", path, page] => page.toNat?.map (Lung.readTool, path, ·)
  | some ["TOOL", "recall", h, page] => page.toNat?.bind fun p => h.toNat?.map fun hh => (Lung.recallTool, toString hh, p)
  | _ => none

/-- Asynchronous tools (spec `Async.lean`): `TOOL start wait MS` returns at once and the result arrives later as a
message; `TOOL stop J` ends a running job. -/
inductive AsyncCall where
  | startWait (ms : Nat)
  | stop (job : Nat)

def parseAsync (text : String) : Option AsyncCall :=
  match (text.trimAscii.toString.splitOn "\n").head?.map (fun l => l.trimAscii.toString.splitOn " ") with
  | some ["TOOL", "start", "wait", ms] => ms.toNat?.map fun m => .startWait (min m 600000)
  | some ["TOOL", "stop", j] => j.toNat?.map .stop
  | _ => none

/-- The note is capped at an eighth of the limit (the verbatim tail takes a quarter). -/
def noteWords (limit : Nat) : Nat := limit / 8 * 3 / 5

/-- The handles of the messages a compaction is about to drop, appended to the instruction (at the tail, so the
cached prefix is untouched): the note can cite them and the agent can `recall` them later. -/
def handleIndex (ctx : List Block) : String :=
  let hs := ctx.filterMap fun
    | .user _ p => some s!"{p.handle} (user)"
    | .assistant p => some s!"{p.handle} (assistant)"
    | .elided _ h => some s!"{h} (elided)"
  if hs.isEmpty then "" else
    " The full text of your messages stays stored; cite the handles you may need in your note, and you can read one later with `TOOL recall H 0`. Handles, oldest first: " ++ ", ".intercalate (hs.take 60) ++ "."

def summaryPrompt (limit : Nat) : String :=
  s!"Keep it under {noteWords limit} words. Summarize the conversation so far for someone who will continue it without seeing it: the task, facts and results established, decisions made, and what remains. Neutral, factual, plain text, no TOOL line."

def handoffPrompt (limit : Nat) : String :=
  s!"Keep it under {noteWords limit} words. Your context is nearly full and will be replaced. Write a handoff note to your future self: the task, what you have learned or done so far (keep key facts, names, numbers and file contents you still need), and what to do next. Plain text, no TOOL line."

/-- The chief's standing instructions (consumer text; the kernel supplies the verbs and the records). -/
def chiefPreamble : String :=
  "CHIEF-MODE. You are the principal's chief of staff. You do no project work. Your queue is your own record; the ledger is " ++
  "where asks come from and where status goes. Use `list_asks`, then `take_ask` to copy an ask into your record (an ask " ++
  "without an Intent and a Done when is refused: do not guess it, say so). Hand a taken ask to a steward with " ++
  "`start_steward`; its report arrives as a message. Never accept a steward's own word that work is done: call `verify_ask`, " ++
  "which has a validator that is not the steward judge it (if the work is delivered on a branch and not yet landed, pass the branch named in the steward's report as `ref`), and only after its PASS call `close_ask`. A decision only the " ++
  "principal can make is held with `ask_principal`: state it so it stands alone, lead with the evidence, give the options and " ++
  "your recommendation; it stays open until a resolution carrying its key arrives. To redirect a steward that is still running, use `steer_steward`. Work one ask at a time unless they are " ++
  "independent. When every ask is settled or held for the principal, answer in plain text: what is done and verified, what is " ++
  "held for a decision (with its key), and what failed and why. Outcomes, consequences and decisions, not machinery.\n\n"

/-- The steward's standing instructions (consumer text, rung-fleet props 1.4; the kernel supplies the verbs). -/
def stewardPreamble : String :=
  "STEWARD-MODE. You are the steward of one project. You do not write code yourself: you turn the work you are given into " ++
  "tasks and delegate them to crew with the `delegate` tool. A task needs a complete brief: goal, done_when (concrete and " ++
  "checkable), delivery (branch|pr|none) and autonomy (read_only|edit|edit_and_commit); you may not guess a missing field. " ++
  "A crew coder works in its own git worktree and reports back to you as a message. When it has finished, call " ++
  "`validate_task`: a separate read-only validator, never the author, judges the work, and only its PASS makes the task done. " ++
  "If it does not pass, use `rework_task` with specific instructions, or `stop_task`. To redirect a crew coder that is still running, use `steer_task`: it reads the message at its next turn boundary. Merging (`land_task`) needs the principal's " ++
  "authority and is refused without it: if it is refused, say so plainly and stop. Use `list_tasks` and `read_task` to " ++
  "check state. Several tasks may run at once. When every task is settled, answer in plain text with the outcome: what landed, " ++
  "what did not and why, and what needs the principal's decision. Name each task's branch (for example agent/t1) and its worktree in that report, so whoever verifies it can find the delivered work. State outcomes, not machinery.\n\n"

/-- System text for native tool calling: one tool, `python`. -/
def nativePreamble : String :=
  "PYTHON-MODE-NATIVE. You work by calling the `python` tool, which runs Python in a sandbox (your files are the working " ++
  "directory; the rest of the machine is read-only and there is no network) and returns its stdout, the value of its last " ++
  "expression and any error. Variables persist between calls. Helpers are predefined: read(path, offset=1, limit=2000) " ++
  "numbered lines with a note on how to continue; write(path, content); edit(path, old, new, replace_all=False) exact " ++
  "replacement, `old` must be unique (else it fails, so add context); grep(pattern, path='.', glob=None, ignore_case=False, " ++
  "literal=False, context=0, limit=100); find(glob, path='.'); ls(path='.'); sh(cmd, timeout=120) runs a shell command and " ++
  "returns its exit status and the END of its output (long output is cut; the full text is saved to a file you can read). " ++
  "Keep each call small and check results before continuing. Never print huge outputs. When the task is done, answer in " ++
  "plain text without calling a tool.\n\n"

/-- System text for the Python action channel (rung's idea): the model acts by writing code. -/
def pythonPreamble : String :=
  "PYTHON-MODE. You work by writing Python. To act, reply with exactly ONE fenced ```python block; it runs in a sandbox " ++
  "(your files are the working directory; the rest of the machine is read-only and there is no network) and you get " ++
  "back its stdout, the value of its last expression, and any error. Variables persist between blocks. Helpers are " ++
  "predefined: read(path, offset=1, limit=2000) numbered lines with a note on how to continue; write(path, content); " ++
  "edit(path, old, new, replace_all=False) exact replacement, `old` must be unique (else it fails, so add context); " ++
  "grep(pattern, path='.', glob=None, ignore_case=False, literal=False, context=0, limit=100); find(glob, path='.'); " ++
  "ls(path='.'); sh(cmd, timeout=120) runs a shell command and returns its exit status and the END of its output " ++
  "(long output is cut; the full text is saved to a file you can read). Keep each block small and check results before " ++
  "continuing. Never print huge outputs. When the task is done, answer in plain text with no code block.\n\n"

def toolPreamble : String :=
  "You may read files. To read page N (0-based) of a file, reply with exactly one line: TOOL read_file PATH N . " ++
  "A long job can run in the background: reply with exactly one line TOOL start wait MS to start a timer job (you get a job id at once and its result later as a message; you may keep working meanwhile), and TOOL stop J to stop job J. " ++
  "Earlier messages may be replaced by a marker naming a handle H; to read the full text again, reply with exactly one line: TOOL recall H N . " ++
  "You will receive that page (2000 characters) with its page count. When you have what you need, answer in plain text without any TOOL line.\n\n"

def report (rt : Lung.Rt Beh) (store : Array String) : IO UInt32 :=
  match rt.st[2]! with
  | .sink (some (.ref rid _)) => do IO.println s!"report from agent: {store[rid]!}"; return 0
  | .sink (some (.failure k)) => do IO.eprintln s!"agent reported failure: {repr k}"; return 2
  | _ => do IO.eprintln "no report received"; return 1

/-- The limits a run recorded: record 1 of its journal. -/
def limitsOfEntries (entries : Array Lung.Entry) : Option Lung.Limits :=
  entries.findSome? fun e => match e with
    | .put 1 t => (Lean.Json.parse t).toOption.bind Lung.Limits.ofJson
    | _ => none

/-- Rebuild the world from a journal alone (crash recovery). -/
def recover (bySum : Bool) (path : String) : IO UInt32 := do
  let loaded ← Lung.loadJournal path
  match ← Lung.Sign.verify path Lung.genesis loaded.heads with   -- fails closed on a bad or mismatched signature
  | .unsigned => IO.eprintln "[recover] this journal is unsigned (written before signing)"
  | .signed i tail => IO.eprintln s!"[recover] journal signature ok (signed at record {i}{if tail > 0 then s!", {tail} unsigned record(s) follow" else ""})"
  if loaded.tornBytes > 0 then
    IO.eprintln s!"[recover] ignoring a torn tail of {loaded.tornBytes} bytes"
  let entries := loaded.entries
  let mut store : Array String := #[]
  let mut rt := initRt ((limitsOfEntries entries).getD {}) bySum
  let mut n := 0
  for e in entries do
    match e with
    | .put h t =>
      if h != store.size then throw (IO.userError s!"journal: put {h} out of order")
      store := store.push t
    | .restart a => rt := applyRestart rt a
    | .act x =>
      if x.actor ≥ nActors then throw (IO.userError "journal: actor out of range")
      rt := Lung.applyAction step topo cap rt x
      n := n + 1
  IO.eprintln s!"[recover] replayed {n} actions from {path}"
  report rt store

/-- Rebuild store and runtime from a journal's entries. -/
def rebuild (lim : Lung.Limits) (bySum : Bool) (entries : Array Lung.Entry) : IO (Array String × Lung.Rt Beh) := do
  let mut store : Array String := #[]
  let mut rt := initRt lim bySum
  for e in entries do
    match e with
    | .put h t =>
      if h != store.size then throw (IO.userError s!"journal: put {h} out of order")
      store := store.push t
    | .restart a => rt := applyRestart rt a
    | .act x =>
      if x.actor ≥ nActors then throw (IO.userError "journal: actor out of range")
      rt := Lung.applyAction step topo cap rt x
  return (store, rt)

/-- `--intake FILE CAP`: show what admission keeps of a file, and check the properties the spec proves. -/
def admitDemo (file : String) (cap : Nat) : IO UInt32 := do
  let text ← IO.FS.readFile file
  let (shown, cut) := Lung.admitText cap 7 text
  IO.println s!"content: {text.length} chars (~{Lung.estimateTokens text} tokens); cap {cap} chars; truncated: {cut}"
  IO.println s!"admitted: {shown.length} chars (~{Lung.estimateTokens shown} tokens)"
  IO.println "----- what the model sees -----"
  IO.println ((shown.take 600).toString ++ (if shown.length > 600 then "\n[... demo output clipped ...]" else ""))
  IO.println "----- checks -----"
  let kept := (LungSpec.intake cap text.toList).kept
  IO.println s!"kept <= cap: {decide (kept.length ≤ cap)}"
  IO.println s!"re-admitting the kept units changes nothing: {decide ((LungSpec.intake cap kept).kept = kept)}"
  let pgs := Lung.pageList text (max 1 cap)
  IO.println s!"{pgs.length} pages of <= {cap} chars reassemble the original: {decide (String.join pgs = text)}"
  return 0

/-- `--tool FILE`: drive the read_file tool through the total dispatcher, including the refusals. -/
def toolDemo (file : String) : IO UInt32 := do
  let text ← IO.FS.readFile file
  let n := (Lung.pageList text Lung.pageChars).length
  IO.println s!"file: {text.length} chars -> {n} page(s) of <= {Lung.pageChars}"
  let try_ (label : String) (c : ToolCall) : IO Unit := do
    let (out, o) := Lung.runRead text c
    let tag := match o with
      | .ok k => s!"ok ({k} chars)" | .unknownTool => "unknownTool" | .badArgs => "badArgs"
      | .denied => "denied" | .failed => "failed" | .repeated => "repeated"
    IO.println s!"{label}: call {c.id} -> {tag}{if out.isEmpty then "" else "  " ++ (out.take 40).replace "\n" " "}"
  try_ "read page 0       " ⟨1, Lung.readTool, 0⟩
  try_ "read last page    " ⟨2, Lung.readTool, n - 1⟩
  try_ "read past the end " ⟨3, Lung.readTool, n + 5⟩
  try_ "write_file (known, not granted)" ⟨4, Lung.writeTool, 0⟩
  try_ "nonexistent tool  " ⟨5, 99, 0⟩
  return 0

/-- `--swarm N [ROUNDS]`: N agents (the real verified step) against a mock LLM that answers instantly,
each doing ROUNDS model calls, all reporting to one steward. Reports wall time and memory per agent. -/
def readRssKb : IO Nat := do
  let t ← IO.FS.readFile "/proc/self/status"
  for l in t.splitOn "\n" do
    if l.startsWith "VmRSS:" then
      return ((l.drop 6).toString.trimAscii.toString.splitOn " ").head!.toNat!
  return 0

def swarm (n rounds : Nat) : IO UInt32 := do
  let total := n + 3
  let topoN : Topology :=
    { role := fun a => if a = 0 then some .principal else if a = 1 then some .chief else if a = 2 then some .steward else some .crew
      parent := fun a => if a = 1 then some 0 else if a = 2 then some 1 else if 3 ≤ a then some 2 else none }
  let capN := 8
  -- a steer after each reply keeps an agent going: it stops after ROUNDS replies
  let mk : Beh := .agent (Agent.init 100000000 1000 4000 1000000000)
  let mut rt : Lung.Rt Beh :=
    { st := #[.sink none, .sink none, .sink none] ++ Array.replicate n mk,
      mail := Array.replicate total [], sys := Array.replicate total [],
      llm := Array.replicate total none, cancel := Array.replicate total false }
  let rss0 ← readRssKb
  let t0 ← IO.monoMsNow
  let mut calls := 0
  let ex (x : Action) (rt : Lung.Rt Beh) : Lung.Rt Beh := Lung.applyAction step topoN capN rt x
  -- commission everyone (a sibling steer round trip per extra round is modelled as follow-up input)
  for i in [0:n] do
    let a := 3 + i
    rt := ex (.inject a ⟨2, .ref 0 20⟩) rt
    rt := ex (.run a) rt
  for r in [0:rounds] do
    for i in [0:n] do
      let a := 3 + i
      if (rt.llm.getD a none).isSome then
        calls := calls + 1
        -- more rounds: steer one more input while the call is out, so the agent continues after the reply
        if r + 1 < rounds then
          rt := ex (.inject a ⟨2, .ref 0 20⟩) rt
          rt := ex (.run a) rt
        rt := ex (.complete a (.reply (.ref 0 10) 50)) rt
        rt := ex (.run a) rt
        rt := ex (.run 2) rt      -- the steward drains its mailbox
  let t1 ← IO.monoMsNow
  let rss1 ← readRssKb
  let done := (List.range n).countP fun i => match rt.st[3 + i]! with
    | .agent a => a.phase == .done | _ => false
  IO.println s!"swarm: {n} agents, {rounds} round(s): {done} finished, {calls} model calls"
  IO.println s!"time: {t1 - t0} ms ({if t1 > t0 then calls * 1000 / (t1 - t0) else 0} calls/s)"
  IO.println s!"memory: {rss1 - rss0} KB for state ({if n > 0 then (rss1 - rss0) * 1024 / n else 0} bytes/agent, incl. contexts)"
  return if done == n then 0 else 1

/-- `--fleet N PROMPT`: N real agents, each with its own real model call, **in flight at the same time**
(one thread per call); completions are applied as they arrive. Shows that waiting on the model costs
no scheduler time. In-memory (no journal) and no tools: a throughput demonstration. -/
def fleet (n : Nat) (prompt : String) (cp : Option String) (base model key : String) (lim : Lung.Limits) : IO UInt32 := do
  let total := n + 3
  let topoN : Topology :=
    { role := fun a => if a = 0 then some .principal else if a = 1 then some .chief else if a = 2 then some .steward else some .crew
      parent := fun a => if a = 1 then some 0 else if a = 2 then some 1 else if 3 ≤ a then some 2 else none }
  let mk : Beh := .agent (Agent.init 200000 2000 4000 100000)
  let mut rt : Lung.Rt Beh :=
    { st := #[.sink none, .sink none, .sink none] ++ Array.replicate n mk,
      mail := Array.replicate total [], sys := Array.replicate total [],
      llm := Array.replicate total none, cancel := Array.replicate total false }
  let store ← IO.mkRef (#[] : Array String)
  let put (t : String) : IO Payload := do
    let h ← store.modifyGet fun a => (a.size, a.push t)
    pure (.ref h ((t.length + 2) / 3))
  let ex (x : Action) (rt : Lung.Rt Beh) : Lung.Rt Beh := Lung.applyAction step topoN 8 rt x
  let t0 ← IO.monoMsNow
  for i in [0:n] do
    let a := 3 + i
    rt := ex (.inject a ⟨2, ← put s!"{prompt} (agent {i})"⟩) rt
    rt := ex (.run a) rt
  -- start every call at once
  let mut tasks : Array (Nat × Task (Except IO.Error String)) := #[]
  for i in [0:n] do
    let a := 3 + i
    if let some req := rt.llm.getD a none then
      let st ← store.get
      let msgs : Array (String × String) := req.context.toArray.filterMap fun
        | .user _ (.ref h _) => some ("user", st[h]!)
        | .assistant (.ref h _) => some ("assistant", st[h]!)
        | _ => none
      tasks := tasks.push (a, ← IO.asTask (chat cp base key (chatBody model lim.maxTokens msgs) lim.httpMs.toUInt32 false))
  IO.eprintln s!"[fleet] {tasks.size} calls in flight at once"
  let mut doneAt : Array Nat := #[]
  let mut pending := tasks
  while !pending.isEmpty do
    let mut still : Array (Nat × Task (Except IO.Error String)) := #[]
    let mut progressed := false
    for (a, t) in pending do
      if (← IO.hasFinished t) then
        progressed := true
        let r : Completion ← match t.get with
          | .error e => pure (.failed (Lung.classifyError (toString e)).1)
          | .ok body => match parseReply body with
            | .error _ => pure (.failed ⟨.output, none⟩)
            | .ok (text, cost) => do pure (.reply (← put text) cost)
        rt := ex (.complete a r) rt
        rt := ex (.run a) rt
        rt := ex (.run 2) rt
        doneAt := doneAt.push ((← IO.monoMsNow) - t0)
      else still := still.push (a, t)
    pending := still
    if !progressed then IO.sleep 5
  let t1 ← IO.monoMsNow
  let done := (List.range n).countP fun i => match rt.st[3 + i]! with
    | .agent a => a.phase == .done | _ => false
  IO.println s!"fleet: {n} agents, {done} finished, wall {t1 - t0} ms (first reply at {doneAt.getD 0 0} ms, last at {doneAt.getD (doneAt.size - 1) 0} ms)"
  return if done == n then 0 else 1

/-- `--ingress N`: route N synthetic environment events through the spec's `route` (admission policy, then
pass-through to subscribed workers, then the router) and count what reached a model. Five sources: 0-2
respond-to-explicit-only (chat), 3 candidate (CI), 4 ignored (a noisy bot); 50 threads, 12 of them owned. -/
def ingressDemo (n : Nat) : IO UInt32 := do
  let pol : LungSpec.Policy := fun s => if s ≤ 2 then .explicitOnly else if s == 3 then .candidate else .ignore
  let router : Nat := 1
  -- workers 100.. each subscribe to one owned thread (threads 0..11); thread 5 is also followed by worker 200
  let subs : LungSpec.Subs := fun th =>
    if th < 12 then (if th == 5 then [100 + th, 200] else [100 + th]) else []
  let mut seed : Nat := 12345
  let next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
  let mut dropped := 0
  let mut fast := 0
  let mut slow := 0
  let mut baseline := 0          -- model decisions if every event went through the router
  let t0 ← IO.monoMsNow
  for _ in [0:n] do
    seed := next seed; let src := (seed / 65536) % 5
    seed := next seed; let th := (seed / 65536) % 50
    seed := next seed; let expl := (seed / 65536) % 10 == 0     -- 1 in 10 addresses the agent
    let t : LungSpec.Trigger := ⟨src, th, expl, .ref 0 20⟩
    baseline := baseline + 1
    match LungSpec.route pol subs router t with
    | [] => dropped := dropped + 1
    | [r] => if r == router then slow := slow + 1 else fast := fast + 1
    | _ => fast := fast + 1
  let t1 ← IO.monoMsNow
  IO.println s!"ingress: {n} events in {t1 - t0} ms"
  IO.println s!"  dropped by the fast path (no model, no wake): {dropped} ({dropped * 100 / n}%)"
  IO.println s!"  passed straight to subscribed workers (no router call): {fast}"
  IO.println s!"  reached the router (one model decision each): {slow}"
  IO.println s!"  router decisions avoided vs sending everything to the router: {baseline - slow} of {baseline} ({(baseline - slow) * 100 / baseline}%)"
  return 0

/-- `--watchdog N`: N mock agents, every fifth one hung (its model call never returns). A virtual clock ticks every
500 ms; the watchdog (spec `Watchdog.lean`) observes progress, steers a stalled worker twice, then cancels it, and the
runtime aborts the hung call. Shows hung agents being found and ended while healthy ones are untouched. -/
def watchdogDemo (n : Nat) : IO UInt32 := do
  let total := n + 3
  let topoN : Topology :=
    { role := fun a => if a = 0 then some .principal else if a = 1 then some .chief else if a = 2 then some .steward else some .crew
      parent := fun a => if a = 1 then some 0 else if a = 2 then some 1 else if 3 ≤ a then some 2 else none }
  let mk : Beh := .agent (Agent.init 100000000 1000 4000 1000000000)
  let mut rt : Lung.Rt Beh :=
    { st := #[.sink none, .sink none, .sink none] ++ Array.replicate n mk,
      mail := Array.replicate total [], sys := Array.replicate total [],
      llm := Array.replicate total none, cancel := Array.replicate total false }
  let ex (x : Action) (rt : Lung.Rt Beh) : Lung.Rt Beh := Lung.applyAction step topoN 8 rt x
  let hung (i : Nat) : Bool := i % 5 == 0
  for i in [0:n] do
    rt := ex (.inject (3 + i) ⟨2, .ref 0 20⟩) rt
    rt := ex (.run (3 + i)) rt
  let mut nudges : Array Nat := Array.replicate n 0
  let mut since : Array Nat := Array.replicate n 0
  let mut lastProg : Array Nat := Array.replicate n 0
  let (stallMs, maxNudges, period) := (2000, 2, 500)
  let mut steers := 0
  let mut cancels := 0
  let mut escal := 0
  let mut now := 0
  let mut lastTick := 0
  -- healthy agents reply within 100 ms of the start
  for tickNo in [0:40] do
    now := tickNo * 100
    if now == 100 then
      for i in [0:n] do
        if !hung i && (rt.llm.getD (3 + i) none).isSome then
          rt := ex (.complete (3 + i) (.reply (.ref 0 10) 50)) rt
          rt := ex (.run (3 + i)) rt
          rt := ex (.run 2) rt
    if LungSpec.shouldTick now lastTick period then
      lastTick := now
      for i in [0:n] do
        let a := 3 + i
        let (prog, running) := match rt.st[a]! with
          | .agent ag => (ag.ctx.length, ag.phase == .awaitLlm) | _ => (0, false)
        if prog != lastProg[i]! then lastProg := lastProg.set! i prog; since := since.set! i now
        let o : LungSpec.Obs := ⟨a, running, prog, since[i]!, nudges[i]!⟩
        match LungSpec.judge now stallMs maxNudges o with
        | some (.steer _) =>
          steers := steers + 1; nudges := nudges.modify i (· + 1)
          rt := ex (.inject a ⟨2, .ref 0 5⟩) rt; rt := ex (.run a) rt
        | some (.cancel _) =>
          cancels := cancels + 1; nudges := nudges.modify i (· + 1)
          rt := ex (.cancel a) rt; rt := ex (.run a) rt
          rt := ex (.complete a (.failed ⟨.interrupted, none⟩)) rt   -- the runtime aborts the hung call
          rt := ex (.run a) rt; rt := ex (.run 2) rt
        | some (.escalate _) => escal := escal + 1
        | none => pure ()
  let finished := (List.range n).countP fun i => match rt.st[3 + i]! with | .agent ag => ag.phase == .done | _ => false
  let ended := (List.range n).countP fun i => match rt.st[3 + i]! with | .agent ag => ag.phase == .failed | _ => false
  let hungN := (List.range n).countP hung
  IO.println s!"watchdog: {n} agents ({hungN} hung); {finished} finished normally, {ended} ended by the watchdog"
  IO.println s!"  steers {steers}, cancels {cancels}, escalations {escal}; stall limit {stallMs} ms, ticks every {period} ms (virtual time)"
  return if finished + ended == n then 0 else 1

/-- `--speculate N`: N speculative runs against a counter world, each a few reversible effects (add d / subtract d),
paid from a speculation budget; a third are delivered, the rest discarded. Checks the spec's guarantees on the real
functions: a discarded run leaves the world exactly as it was, nothing irreversible is admitted, the budget is never
overdrawn. -/
def speculateDemo (n : Nat) : IO UInt32 := do
  let mkRev (d : Int) : LungSpec.Rev Int :=
    { run := (· + d), undo := (· - d), inv := by intro s; omega }
  let mut world : Int := 1000
  let mut budget := n * 2           -- room for about two thirds of the runs
  let mut delivered := 0
  let mut discarded := 0
  let mut refusedBudget := 0
  let mut refusedIrrev := 0
  let mut bad := 0
  for i in [0:n] do
    let es : List (LungSpec.Rev Int) := [mkRev (i + 1), mkRev (-3), mkRev 7]
    -- every ninth run tries an irreversible step: it must be refused outright
    if i % 9 == 8 then
      match LungSpec.specAdmit .irreversible budget 1 with
      | none => refusedIrrev := refusedIrrev + 1
      | some _ => bad := bad + 1
    match LungSpec.specAdmit .reversible budget 3 with
    | none => refusedBudget := refusedBudget + 1
    | some b' =>
      budget := b'
      if i % 3 == 0 then
        world := LungSpec.settleSpec es world .delivered
        delivered := delivered + 1
      else
        let before := world
        world := LungSpec.settleSpec es world .discarded
        if world != before then bad := bad + 1
        discarded := discarded + 1
  IO.println s!"speculation: {n} runs: {delivered} delivered, {discarded} discarded, {refusedBudget} refused for budget, {refusedIrrev} irreversible attempts refused"
  IO.println s!"  budget left {budget} (never overdrawn); violations of the spec's guarantees: {bad}"
  return if bad == 0 then 0 else 1

/-- The owners' standing instructions for the workspace (`Lung.Instructions`): every `AGENTS.md` from the filesystem root down
to the workspace, outermost first, then (in the python modes) the skills found along the same path. Files the harness names in
`LUNG_ORIENT_FILES` are included too (duplicates dropped). The result is appended to the system text, which is persisted as
the journal's first record, so it stays the same byte for byte for the whole run and across restarts. `LUNG_ORIENT=0` turns
it off, `LUNG_SKILLS=0` turns off the skills. -/
def orientation (workdir : Option String) (withSkills : Bool) : IO String := do
  if (← IO.getEnv "LUNG_ORIENT") == some "0" then return ""
  let mut agents : Array System.FilePath := #[]
  if let some w := workdir then agents ← Lung.Instructions.agentsFiles w
  for f in ((← IO.getEnv "LUNG_ORIENT_FILES").getD "").splitOn ":" do
    if !f.isEmpty && (← System.FilePath.pathExists f) && !agents.contains f then agents := agents.push f
  let skills ← match workdir with
    | some w => if withSkills then Lung.Instructions.discoverSkills w else pure #[]
    | none => pure #[]
  Lung.Instructions.render agents skills

def main (args : List String) : IO UInt32 := do
  let bySum := (← IO.getEnv "LUNG_COMPACT") == some "summary"   -- compaction strategy: summary | handoff (default)
  if args.head? == some "models" then
    -- the model each kind of agent would run, and which setting decided it
    for k in [Lung.Models.Kind.chief, .steward, .crew, .validator, .solo] do
      IO.println s!"{k.name}: {(← Lung.Models.resolve k).describe}"
    return 0
  if args.head? == some "limits" then
    -- print the effective limits of a run and where each came from (environment, the provider, the fallback)
    let routeL ← Lung.Models.resolve (← Lung.Models.thisKind)
    let cpL := routeL.copilot
    let baseL := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
    let modelL := routeL.model
    let keyL := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
    IO.println s!"model: {modelL} ({if cpL.isSome then "github-copilot" else baseL})"
    IO.println (← Lung.resolveLimits baseL keyL modelL cpL).describe
    return 0
  if args.head? == some "verify-journal" then
    -- check a journal's hash chain and its signature (fails closed); never run on a live run's journal
    let path := args.getD 1 "lung.journal"
    let loaded ← Lung.loadJournal path
    match ← Lung.Sign.verify path Lung.genesis loaded.heads with
    | .unsigned => IO.println s!"{path}: chain ok ({loaded.entries.size} records), UNSIGNED"; return 3
    | .signed i tail => IO.println s!"{path}: chain ok ({loaded.entries.size} records), signature ok at record {i}{if tail > 0 then s!" ({tail} unsigned after)" else ""}"; return 0
  if args.head? == some "resolve" then
    -- the principal's channel: answer a held decision. `lung-agent resolve KEY "answer"` (never run by an agent)
    let project := ((← IO.getEnv "LUNG_PROJECT").bind String.toNat?).getD 1
    let cdir : System.FilePath := (← IO.getEnv "LUNG_CHIEF_DIR").getD (((← IO.getEnv "HOME").getD ".") ++ s!"/.lung/chief/{project}")
    match (args.getD 1 "").toNat? with
    | some k => Lung.Chief.resolve cdir k (args.getD 2 ""); IO.println s!"resolved decision {k}"; return 0
    | none => IO.eprintln "usage: lung-agent resolve KEY \"answer\""; return 2
  if args.head? == some "grant" then
    -- the principal's channel: `lung-agent grant PROJECT REQUEST merge[,discard,...]` (never run by an agent)
    let (p, r, acts) := (args.getD 1 "", args.getD 2 "", args.getD 3 "")
    match p.toNat?, r.toNat?, (acts.splitOn ",").mapM Lung.Fleet.actOfString with
    | some p, some r, some as => Lung.Fleet.grant p r as; IO.println s!"granted {acts} for project {p}, request {r}"; return 0
    | _, _, _ => IO.eprintln "usage: lung-agent grant PROJECT REQUEST merge[,discard,irreversible,security]"; return 2
  if args.head? == some "auth" then
    let prof := (← IO.getEnv "LUNG_PROFILE").getD "default"
    match args.getD 1 "" with
    | "login" => Lung.Copilot.login prof; return 0
    | "import-pi" =>
      Lung.Copilot.importFromPi prof
      IO.eprintln s!"imported the GitHub token from pi into profile '{prof}' (read-only on pi's store)"
      return 0
    | "status" =>
      match ← Lung.Copilot.load prof with
      | none => IO.eprintln s!"no copilot login for profile '{prof}'"; return 1
      | some l => IO.println s!"profile '{prof}': {l}"; return 0
    | _ => IO.eprintln "usage: lung-agent auth login|import-pi|status   (LUNG_PROFILE selects the profile)"; return 2
  if args.head? == some "--fleet" then
    let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
    let routeF ← Lung.Models.resolve (← Lung.Models.thisKind)
    let model := routeF.model
    let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
    let cpf := routeF.copilot
    let limF ← Lung.resolveLimits base key model cpf
    return ← fleet ((args.getD 1 "5").toNat!) (args.getD 2 "Say hello.") cpf base model key limF
  if args.head? == some "--ingress" then
    return ← ingressDemo ((args.getD 1 "100000").toNat!)
  if args.head? == some "--watchdog" then
    return ← watchdogDemo ((args.getD 1 "1000").toNat!)
  if args.head? == some "--speculate" then
    return ← speculateDemo ((args.getD 1 "1000").toNat!)
  if args.head? == some "--swarm" then
    return ← swarm ((args.getD 1 "1000").toNat!) ((args.getD 2 "1").toNat!)
  if args.head? == some "--selftest" then
    let c ← Lung.runClassifyTests
    let p ← Lung.Py.selfTest
    let n ← Lung.Native.selfTest
    return if c == 0 && p == 0 && n == 0 then 0 else 1
  if args.head? == some "--redact" then
    IO.println (Lung.redactText (args.getD 1 ""))
    return 0
  if args.head? == some "--tool" then
    return ← toolDemo (args.getD 1 "")
  if args.head? == some "--intake" then
    return ← admitDemo (args.getD 1 "") ((args.getD 2 "2000").toNat!)
  if args.head? == some "--replay" then
    return ← recover bySum (args.getD 1 "lung.journal")
  let recovering := args.head? == some "--recover"
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let model := route.model
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  -- LUNG_PROVIDER=github-copilot: an OAuth credential (profile LUNG_PROFILE, default "default")
  let cp : Option String := route.copilot
  IO.eprintln s!"[model] {route.describe}"
  let jenv := (← IO.getEnv "LUNG_JOURNAL").getD "lung.journal"
  let jpath := if recovering then args.getD 1 "lung.journal" else jenv
  let crash := (← IO.getEnv "LUNG_CRASH").isSome
  let chain ← IO.mkRef Lung.genesis
  let count ← IO.mkRef 0          -- records in the journal (the index the chain head is signed at)
  let recovered ← if recovering then
      do
        let loaded ← Lung.loadJournal jpath
        if loaded.tornBytes > 0 then
          IO.eprintln s!"[recover] dropping a torn tail of {loaded.tornBytes} bytes"
          Lung.journalTruncate jpath loaded.goodBytes.toUInt64
        chain.set loaded.chain
        count.set loaded.entries.size
        -- the signature must match the chain: a journal rewritten or cut back is refused (fails closed)
        match ← Lung.Sign.verify jpath Lung.genesis loaded.heads with
        | .unsigned =>
          if (← IO.getEnv "LUNG_REQUIRE_SIG").isSome then throw (IO.userError "journal has no signature and LUNG_REQUIRE_SIG is set")
          IO.eprintln "[recover] this journal is unsigned (written before signing)"
        | .signed i tail => IO.eprintln s!"[recover] journal signature ok (signed at record {i}{if tail > 0 then s!", {tail} unsigned record(s) follow" else ""})"
        let limR := (limitsOfEntries loaded.entries).getD {}
        let (st, r) ← rebuild limR bySum loaded.entries
        pure (some (st, r, limR))
    else do IO.FS.writeFile jpath ""; (IO.FS.removeFile (Lung.Sign.sigPath jpath)) |>.catchExceptions fun _ => pure (); pure none
  -- the limits of this run: a recovered run keeps the ones it had; a new run resolves them (environment, then the provider)
  let lim : Lung.Limits ← match recovered with
    | some (_, _, l) => pure l
    | none => Lung.resolveLimits base key model cp
  let timeoutMs : UInt32 := lim.httpMs.toUInt32
  let streamOn := (← IO.getEnv "LUNG_STREAM") != some "0"   -- stream by default; LUNG_STREAM=0 turns it off
  let store ← IO.mkRef ((recovered.map (·.1)).getD #[])
  -- write-ahead: record, then apply
  let log (e : Lung.Entry) : IO Unit := Lung.appendEntry jpath chain count e
  let put (s0 : String) : IO Payload := do
    let s := Lung.redactText s0   -- the one door into the store and the journal
    let h ← store.modifyGet fun a => (a.size, a.push s)
    log (.put h s); pure (.ref h (estimateTokens s))
  -- Text steered into the context is never refused for being big. Past the admission cap its head and tail are kept and
  -- the whole is written where the agent can read it back (the python state dir is visible in the jail; set once the
  -- sandbox exists).
  let homeDir := (← IO.getEnv "HOME").getD "."
  let spillRef ← IO.mkRef (System.FilePath.mk homeDir / ".lung" / "spill")
  let spillN ← IO.mkRef 0
  let excerptOut (out : String) : IO String := do
    if out.length ≤ lim.excerptChars then return out
    let dir ← spillRef.get
    IO.FS.createDirAll dir
    let n ← spillN.modifyGet fun n => (n, n + 1)
    let path := dir / s!"out-{n}.txt"
    IO.FS.writeFile path out
    let half := lim.excerptChars / 2
    pure ((out.take half).toString ++ s!"\n[... {out.length - 2 * half} characters omitted; the full text ({out.length} characters) is saved at {path}: read(path, offset=..) pages it ...]\n" ++ (out.drop (out.length - half)).toString)
  -- `put` for anything steered into an agent: excerpted first, so admission never refuses it
  let putEx (text : String) : IO Payload := do put (← excerptOut text)
  let mut rt := (recovered.map (·.2.1)).getD (initRt lim bySum)
  let exec (x : Action) (rt : Lung.Rt Beh) : IO (Lung.Rt Beh) := do
    if let .inject a e := x then
      if let some why := LungSpec.injectOutcome topo cap (rt.abs default) a e then
        IO.eprintln s!"[inject] refused ({repr why}); nothing was queued"
    log (.act x); pure (Lung.applyAction step topo cap rt x)
  -- commission: steward (2) -> agent (3)
  let steer := (← IO.getEnv "LUNG_STEER")
  let mut steerPending := steer.isSome
  let mut cancelled := false
  let followUp := (← IO.getEnv "LUNG_FOLLOWUP")   -- sent by sibling 4: a follow-up, not a steer
  let mut prevCtx : List Block := []
  let mut prevEpoch : Nat := 0
  let toolsEnv := (← IO.getEnv "LUNG_TOOLS").isSome
  let pyEnv := (← IO.getEnv "LUNG_PYTHON").isSome
  let stewardEnv := (← IO.getEnv "LUNG_ROLE") == some "steward"
  let chiefEnv := (← IO.getEnv "LUNG_ROLE") == some "chief"
  let fencedEnv := (← IO.getEnv "LUNG_FENCED").isSome   -- the fenced-block channel instead of native tool calls
  let mut toolId := 0
  let mut toolHist : List (String × Nat) := []
  let mut jobs : Array (Nat × Task (Except IO.Error String)) := #[]   -- running asynchronous jobs (spec `Async.lean`)
  let mut breaks : Nat := 0   -- explicit cache breaks (epoch bumps) this run
  let mut sumPrompt := 0      -- M2/M3 metrics
  let mut sumCached := 0
  let mut llmCalls := 0
  let mut modelDrift := 0     -- calls the provider served with a different model than configured
  if recovering then
    -- settle every call the crash left in flight (journaled, so recovery is replayable)
    let acts := LungSpec.settleActions nActors (rt.abs default)
    IO.eprintln s!"[recover] {acts.length} in-flight call(s) settled as interrupted"
    for x in acts do rt ← exec x rt
  else
    -- the stable prefix (decision 0002): the system text is persisted as the journal's first record
    -- (handle 0), and every request starts with it, byte for byte, across restarts
    let orient ← orientation ((← IO.getEnv "LUNG_WORKDIR")) (pyEnv && !stewardEnv && !chiefEnv)
    let _ ← put ((if chiefEnv then chiefPreamble else if stewardEnv then stewardPreamble else if pyEnv then (if fencedEnv then pythonPreamble else nativePreamble) else if toolsEnv then toolPreamble else "") ++ (if pyEnv || stewardEnv || chiefEnv then orient else ""))
    let _ ← put lim.toJson.compress     -- record 1: the limits this run has (a replay or recovery uses these)
    rt ← exec (.inject 3 ⟨2, ← putEx prompt⟩) rt
  let sysText := (← store.get)[0]!
  let toolsOn := !sysText.isEmpty   -- tools are on iff the persisted system text says so
  let pyOn := sysText.startsWith "PYTHON-MODE"
  let stewardOn := sysText.startsWith "STEWARD-MODE"
  let chiefOn := sysText.startsWith "CHIEF-MODE"
  let nativeOn := sysText.startsWith "PYTHON-MODE-NATIVE" || stewardOn || chiefOn   -- the provider's own tool calls
  let chiefO : Option Lung.Chief.Chief ← if !chiefOn then pure none else do
    let depth := ((← IO.getEnv "LUNG_DEPTH").bind String.toNat?).getD 0
    if depth ≥ 1 then throw (IO.userError "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing")
    let some ledger ← Lung.Ledger.Backend.ofEnv | throw (IO.userError "chief mode needs LUNG_LEDGER=file:DIR or gh:OWNER/REPO#CHARTER")
    let repo : System.FilePath := (← IO.getEnv "LUNG_REPO").getD (← IO.currentDir).toString
    let project := ((← IO.getEnv "LUNG_PROJECT").bind String.toNat?).getD 1
    let cdir : System.FilePath := (← IO.getEnv "LUNG_CHIEF_DIR").getD (((← IO.getEnv "HOME").getD ".") ++ s!"/.lung/chief/{project}")
    let maxItems := ((← IO.getEnv "LUNG_MAX_ITEMS").bind String.toNat?).getD 8
    pure (some (← Lung.Chief.Chief.open cdir repo project maxItems ledger))
  let fleetO : Option Lung.Fleet.Fleet ← if !stewardOn then pure none else do
    let repo : System.FilePath := (← IO.getEnv "LUNG_REPO").getD (← IO.currentDir).toString
    let project := ((← IO.getEnv "LUNG_PROJECT").bind String.toNat?).getD 1
    let request := ((← IO.getEnv "LUNG_REQUEST").bind String.toNat?).getD 0
    let fdir : System.FilePath := (← IO.getEnv "LUNG_FLEET_DIR").getD (((← IO.getEnv "HOME").getD ".") ++ s!"/.lung/fleet/{project}")
    let depth := ((← IO.getEnv "LUNG_DEPTH").bind String.toNat?).getD 0
    if depth ≥ 2 then throw (IO.userError "a crew member cannot be a steward (fleet depth >= 2): refusing")
    let maxTasks := ((← IO.getEnv "LUNG_MAX_TASKS").bind String.toNat?).getD 8
    pure (some (← Lung.Fleet.Fleet.open fdir repo project request depth maxTasks))
  let sandbox : Option Lung.Py.Sandbox ← if !pyOn then pure none else do
    let work : System.FilePath := (← IO.getEnv "LUNG_WORKDIR").getD (← IO.currentDir).toString
    let state : System.FilePath := (← IO.getEnv "LUNG_PY_STATE").getD ((← IO.getEnv "HOME").getD "." ++ "/.lung/py/" ++ (System.FilePath.mk jpath).fileName.getD "session")
    let roEnv := (← IO.getEnv "LUNG_JAIL_RO").getD ""
    let ro : Array System.FilePath := (roEnv.splitOn ":").filter (· != "") |>.map System.FilePath.mk |>.toArray
    let protEnv := (← IO.getEnv "LUNG_JAIL_PROTECT").getD ""
    let prot : Array System.FilePath := (protEnv.splitOn ":").filter (· != "") |>.map (fun p => work / System.FilePath.mk p) |>.toArray
    let jpath2 := (← IO.getEnv "LUNG_JAIL_PATH").getD ""
    let jnet := (← IO.getEnv "LUNG_JAIL_NET").isSome
    let wro := (← IO.getEnv "LUNG_JAIL_WORK_RO").isSome   -- a validator: the workspace is read-only
    let jto := lim.pyMs
    let skills ← Lung.Instructions.discoverSkills work
    let seen := ((← Lung.Instructions.agentsFiles work).toList.map (·.toString))
    let cfg : Lung.Py.Config :=
      { skills := skills.map (fun k => (k.mount, k.dir)), agentsSeen := ":".intercalate seen, store := state, workdir := work, workReadOnly := wro, protect := prot, roExtra := ro, pathExtra := jpath2, network := jnet, timeoutMs := jto }
    pure (some (← Lung.Py.Sandbox.new cfg))
  let mut pyHist : List UInt64 := []
  let inboxDir : Option System.FilePath := (← IO.getEnv "LUNG_INBOX").map System.FilePath.mk   -- where a parent steers us
  let mut stewardNudges := 0
  -- (excerptOut / putEx are defined where `put` is: text steered into the context is never refused for being big)
  if let some sb := sandbox then spillRef.set (sb.cfg.store / "spill")
  let verifyCmd ← IO.getEnv "LUNG_VERIFY"
  let verifyMax := ((← IO.getEnv "LUNG_VERIFY_ROUNDS").bind String.toNat?).getD 5
  let mut verifyRounds := 0
  -- LUNG_REQUIRE_CHANGE=1: a task that edits the workspace is not done while the workspace is unchanged
  let requireChange := (← IO.getEnv "LUNG_REQUIRE_CHANGE").isSome
  -- LUNG_REQUIRE_PATTERN=text: the final answer must contain it (a validator must end with a VERDICT line)
  let requirePattern ← IO.getEnv "LUNG_REQUIRE_PATTERN"
  let mut restartsUsed := 0
  for _ in [0:8] do   -- supervision rounds: the steward may restart the failed child (bounded)
    repeat   -- no iteration cap: the agent's budget, the call breaker and the timeouts are the bounds
      -- scheduling policy (Schedule.lean): never block with ready work. Run ready actors until the
      -- world is quiescent, then (and only then) wait on the outside world for one call.
      let mut ready := true
      while ready do
        match LungSpec.readyActor nActors (rt.abs default) with
        | some a => rt ← exec (.run a) rt
        | none => ready := false
      let inflight := (List.range nActors).find? fun a => (rt.llm.getD a none).isSome
      if inflight.isNone then break
      for a in inflight.toList do
        match rt.llm.getD a none with
        | none => pure ()
        | some req =>
          if crash && (← IO.getEnv "LUNG_CRASH") != some "tool" then
            IO.eprintln "[crash] simulated process death with a call in flight"
            IO.Process.exit 9
          -- cache coherence (decision 0002): each request must extend the previous one
          let st ← store.get
          let extends_ := prevCtx.isPrefixOf req.context
          IO.eprintln s!"[agent {a}] request: {req.context.length} blocks, ~{ctxSize req.context} tokens (window {lim.window}), epoch {req.epoch}, extends previous: {extends_}{if req.final then " [final]" else ""}"
          -- spec `request_extends_or_break`: a request that does not extend the last must carry a higher epoch
          if !extends_ && !(req.epoch > prevEpoch) && prevCtx.length > 0 then
            IO.eprintln s!"[agent {a}] SPEC VIOLATION: silent cache break"
            return 70
          if req.epoch > prevEpoch then breaks := breaks + 1
          prevEpoch := req.epoch
          prevCtx := req.context
          -- a message arriving mid-run is buffered, never lost
          if steerPending then
            steerPending := false
            rt ← exec (.inject a ⟨2, ← putEx (steer.getD "")⟩) rt
            rt ← exec (.run a) rt   -- the agent takes the message into its pending buffer while the call is out
          if let some fu := followUp then
            if prevCtx.length ≤ 1 then
              rt ← exec (.inject a ⟨4, ← put fu⟩) rt
              rt ← exec (.run a) rt
          -- cancellation demo: a cancel arrives while the call is out
          let cancelMode := (← IO.getEnv "LUNG_CANCEL")
          let realMs : Option Nat := cancelMode.bind fun m => if m.startsWith "real:" then (m.drop 5).toString.toNat? else none
          if cancelMode.isSome && realMs.isNone && !cancelled then
            cancelled := true
            IO.eprintln s!"[agent {a}] cancel requested ({cancelMode.getD ""})"
            rt ← exec (.cancel a) rt
            rt ← exec (.run a) rt
            if cancelMode == some "abort" then
              IO.eprintln s!"[agent {a}] call aborted by the runtime; settled as interrupted"
              rt ← exec (.complete a (.failed ⟨.interrupted, none⟩)) rt
              continue
          -- the spec's `issue_request_fits_or_stuck`: elision did all it could and it still does not fit
          if ctxSize req.context > lim.window then
            IO.eprintln s!"[agent {a}] request does not fit the prompt limit even after elision; not sent (overflow)"
            rt ← exec (.complete a (.failed ⟨.overflow, none⟩)) rt
            continue
          let msgs0 : Array (String × String) := if nativeOn then Lung.Native.render st req.context else req.context.toArray.map fun
            | .user _ (.ref h _) => ("user", st[h]!)
            | .user _ (.failure k) => ("user", s!"[{repr k}]")
            | .assistant (.ref h _) => ("assistant", st[h]!)
            | .assistant (.failure k) => ("assistant", s!"[{repr k}]")
            | .elided true h => ("user", s!"[earlier input elided to save context; handle {h}: reply TOOL recall {h} 0 to read it]")
            | .elided false h => ("assistant", s!"[earlier reply elided to save context; handle {h}: reply TOOL recall {h} 0 to read it]")
          -- decision 0004: a handoff request appends the instruction (not part of the agent's context)
          let msgs2 := if sysText.isEmpty then msgs0 else #[("system", sysText)] ++ msgs0
          let msgs1 := if req.final && !req.handoff then
              msgs2.push ("user", "This is your last call. Answer now in plain text from what you have; do not use a TOOL line.")
            else msgs2
          let msgs := if req.handoff then msgs2.push ("user", (if req.summary then summaryPrompt lim.window else handoffPrompt lim.window) ++ handleIndex req.context) else msgs1
          let body := chatBody model lim.maxTokens msgs (if chiefOn then some Lung.Chief.tools else if stewardOn then some Lung.Fleet.tools else if nativeOn then some Lung.Native.tools else none) (req.final || req.handoff) streamOn
          if req.handoff then IO.eprintln s!"[agent {a}] context is past the high-water mark: asking for a {if req.summary then "summary" else "handoff note"}"
          -- the spec's bounded delay; the runtime adds up to ±20% jitter, never above the cap
          if req.delayMs > 0 then
            let j ← IO.rand 80 120
            let ms := min (req.delayMs * j / 100) (max req.delayMs 120000)
            IO.eprintln s!"[agent {a}] retrying after {ms} ms"
            IO.sleep ms.toUInt32
          IO.eprintln s!"[agent {a}] LLM call -> {model}"
          let res ← match realMs with
            | some ms =>
              if cancelled then (chat cp base key body timeoutMs (msgs.back?.map (·.1) != some "user")).toBaseIO
              else do
                -- a real abort: the call runs on its own thread; the cancel arrives while it is in flight
                cancelled := true
                let fd ← Lung.Cancel.new
                let t ← IO.asTask (chat cp base key body timeoutMs (msgs.back?.map (·.1) != some "user") fd)
                IO.sleep ms.toUInt32
                IO.eprintln s!"[agent {a}] cancel arrives {ms} ms into the call; aborting it for real"
                rt ← exec (.cancel a) rt
                rt ← exec (.run a) rt
                Lung.Cancel.fire fd
                let r ← IO.wait t
                Lung.Cancel.close fd
                pure r
            | none => (chat cp base key body timeoutMs (msgs.back?.map (·.1) != some "user")).toBaseIO
          let r : Completion ← match res with
            | .error e =>
              let (f, msg) := Lung.classifyError (toString e)
              IO.eprintln s!"[agent {a}] provider failure ({repr f.cls}): {msg}"
              pure (.failed f)
            | .ok body =>
              let parsed : Except String (String × Array Lung.Native.Call × Nat) :=
                if nativeOn then (Lung.Native.parseReply body).map fun r => (r.content, r.calls, r.cost)
                else (parseReply body).map fun (t, c) => (t, #[], c)
              match parsed with
              | .error e =>
                IO.eprintln s!"[agent {a}] bad reply: {e}"
                pure (.failed ⟨.output, none⟩)
              | .ok (text0, calls0, cost) => do
                -- a handoff note is capped so it is admitted (size <= admitCap tokens)
                let text := if req.handoff then (text0.take (3 * (lim.window / 8) - 3)).toString else text0
                -- native tool calls count only on an ordinary turn (never on the final or a compaction call)
                -- a reply the provider cut off (finish_reason `length`) runs nothing (spec `truncated_runs_nothing`)
                -- drift: the model the provider says it served against the one configured (rung-fleet props 9.1)
                if let some served := Lung.Native.servedModel body then
                  unless Lung.Models.sameModel model served do
                    modelDrift := modelDrift + 1
                    IO.eprintln s!"[drift] configured {model}, the provider served {served}"
                let cutOff := Lung.Native.finishReason body == some "length" && !req.handoff && !req.final
                let calls := if req.handoff || req.final || cutOff then #[] else calls0
                if cutOff then
                  IO.eprintln s!"[agent {a}] the provider cut the reply off (finish_reason length): {calls0.size} tool call(s) in it are not run"
                  rt ← exec (.inject a ⟨2, ← putEx "[your last reply was cut off by the provider's output limit, so no tool call in it was run. Continue in smaller steps.]"⟩) rt
                  rt ← exec (.run a) rt
                let hasAct := !calls.isEmpty || (!nativeOn && (Lung.Py.extractPython text).isSome)
                if let some (pt, ct) := parseCache body then
                  IO.eprintln s!"[agent {a}] usage: prompt {pt} tokens, cached {ct}"
                  sumPrompt := sumPrompt + pt; sumCached := sumCached + ct; llmCalls := llmCalls + 1
                -- tool turn (decision 0003): the result is steered into the agent's pending buffer *before*
                -- the reply is applied, so the context grows append-only: assistant(call), then result.
                -- the Python action channel: a fenced ```python block is run in the jail and its result is
                -- steered back like any tool result (so the context stays append-only)
                -- the inbox (rung-fleet props 5.1): what this agent's parent steered, read at this boundary and handed to the
                -- agent as steers (buffered, delivered at its next turn boundary, never lost)
                if let some ib := inboxDir then
                  for m in (← Lung.Inbox.drain ib) do
                    IO.eprintln s!"[steer] from the parent: {m.take 100}"
                    rt ← exec (.inject a ⟨2, ← putEx s!"[steer from your parent: {m}]"⟩) rt
                    rt ← exec (.run a) rt
                -- the chief's verbs (spec transitions; the queue is its own record, the ledger a reference)
                if let some ch := chiefO then
                  for c in calls do
                    let msg ← ch.call c.name c.args
                    IO.eprintln s!"[chief] {c.name} -> {msg.take 110}"
                    rt ← exec (.inject a ⟨2, ← put (Lung.Native.encodeToolResult c.id msg)⟩) rt
                    rt ← exec (.run a) rt
                  let fin ← (if hasAct then ch.poll else ch.awaitAll)
                  for m in fin do
                    IO.eprintln s!"[chief] {m.take 140}"
                    rt ← exec (.inject a ⟨2, ← putEx m⟩) rt
                    rt ← exec (.run a) rt
                  if !hasAct && fin.isEmpty && !req.final && !req.handoff && stewardNudges < 6 then
                    let open_ ← ch.unsettled
                    if !open_.isEmpty then
                      stewardNudges := stewardNudges + 1
                      let which := ", ".intercalate (open_.toList.map fun r => s!"#{r.issue} is '{Lung.Fleet.stageToString r.stage}'")
                      IO.eprintln s!"[chief] tried to finish with open work ({which})"
                      rt ← exec (.inject a ⟨2, ← putEx s!"[you may not finish yet: {which}. Call a tool (start_steward, verify_ask, ask_principal, close_ask); do not just say what you will do.]"⟩) rt
                      rt ← exec (.run a) rt
                -- the steward's verbs (spec transitions, authority tokens); each call answered once, in order
                if let some fl := fleetO then
                  for c in calls do
                    let msg ← fl.call c.name c.args
                    IO.eprintln s!"[fleet] {c.name} -> {msg.take 110}"
                    rt ← exec (.inject a ⟨2, ← putEx (Lung.Native.encodeToolResult c.id msg)⟩) rt
                    rt ← exec (.run a) rt
                  -- messages from members that finished; a steward about to stop does not leave members unsettled
                  let fin ← (if hasAct then fl.poll else fl.awaitAll)
                  for m in fin do
                    IO.eprintln s!"[fleet] {m.take 140}"
                    rt ← exec (.inject a ⟨2, ← putEx m⟩) rt
                    rt ← exec (.run a) rt
                  -- no finishing past unsettled tasks: tell the steward what is still open (bounded)
                  if !hasAct && fin.isEmpty && !req.final && !req.handoff && stewardNudges < 6 then
                    let open_ ← fl.unsettled
                    if !open_.isEmpty then
                      stewardNudges := stewardNudges + 1
                      let which := ", ".intercalate (open_.toList.map fun r => s!"task {r.id} is '{Lung.Fleet.stageToString r.stage}'")
                      IO.eprintln s!"[fleet] steward tried to finish with open work ({which})"
                      rt ← exec (.inject a ⟨2, ← putEx s!"[you may not finish yet: {which}. Call a tool: validate_task, rework_task or stop_task; do not just say what you will do.]"⟩) rt
                      rt ← exec (.run a) rt
                -- native tool calls: each call is answered by exactly one result (the total pipeline: an unknown tool
                -- or bad arguments is an error result), in call order, steered before the reply is applied
                if let some sb := sandbox then
                  for c in calls do
                    let msg ← do
                      if c.name != "python" then pure s!"[tool error: unknown tool {c.name}]"
                      else match (Json.parse c.args).toOption.bind (fun j => (j.getObjVal? "code").toOption.bind (·.getStr?.toOption)) with
                        | none => pure "[tool error: the python tool needs a string argument `code`]"
                        | some code =>
                          let h := hash code
                          if pyHist.count h ≥ 2 then pure "[python error: that exact call already ran twice; change your approach]"
                          else do
                            pyHist := h :: pyHist
                            let r ← sb.strike code
                            let out := r.render
                            pure (← excerptOut out)
                    IO.eprintln s!"[python] native call {c.id} -> {msg.length} chars"
                    rt ← exec (.inject a ⟨2, ← putEx (Lung.Native.encodeToolResult c.id msg)⟩) rt
                    rt ← exec (.run a) rt
                if let some sb := sandbox then
                  if !nativeOn && !req.handoff && !req.final then
                    if let some code := Lung.Py.extractPython text then
                      let h := hash code
                      let times := pyHist.count h
                      let msg ← if times ≥ 2 then pure "[python error: that exact block already ran twice; change your approach]"
                        else do
                          let r ← sb.strike code
                          let out := r.render
                          pure (← excerptOut out)
                      pyHist := h :: pyHist
                      IO.eprintln s!"[python] strike ({code.length} chars) -> {msg.length} chars"
                      rt ← exec (.inject a ⟨2, ← putEx msg⟩) rt
                      rt ← exec (.run a) rt
                -- the verifier gate (spec `finish_needs_verifier`): the agent may not finish until the verify command
                -- (run in the jail, in the workspace) passes; each failure goes back to it, a bounded number of times
                if sandbox.isSome then
                  if let some pat := requirePattern then
                    if !hasAct && !req.handoff && !req.final && !text.contains pat && verifyRounds < verifyMax then
                      verifyRounds := verifyRounds + 1
                      IO.eprintln s!"[verify] the final answer lacks '{pat}' ({verifyRounds}/{verifyMax})"
                      rt ← exec (.inject a ⟨2, ← putEx s!"[your answer must contain '{pat}'. If you still need to check something, call the tool; otherwise finish your answer with it.]"⟩) rt
                      rt ← exec (.run a) rt
                if sandbox.isSome then
                  if requireChange && !req.handoff && !req.final && !hasAct && verifyRounds < verifyMax then
                    -- the harness (not the jail) asks git whether anything changed
                    let wd := (← IO.getEnv "LUNG_WORKDIR").getD "."
                    let st ← IO.Process.output { cmd := "git", args := #["-C", wd, "status", "--porcelain"] }
                    if st.stdout.trimAscii.isEmpty then
                      verifyRounds := verifyRounds + 1
                      IO.eprintln s!"[verify] nothing changed in the workspace ({verifyRounds}/{verifyMax})"
                      rt ← exec (.inject a ⟨2, ← putEx "[you have not changed any file yet. The task is to modify the workspace; make the change and then finish.]"⟩) rt
                      rt ← exec (.run a) rt
                if let some sb := sandbox then
                  if let some vcmd := verifyCmd then
                    if !req.handoff && !req.final && !hasAct && verifyRounds < verifyMax then
                      let r ← sb.strike s!"sh({repr vcmd}, timeout=900)"
                      let out := r.render
                      if out.startsWith "[exit " || !r.ok then
                        verifyRounds := verifyRounds + 1
                        IO.eprintln s!"[verify] failed ({verifyRounds}/{verifyMax}); the agent may not finish yet"
                        let shown ← excerptOut out
                        rt ← exec (.inject a ⟨2, ← putEx s!"[verifier failed: `{vcmd}`. You may not finish until it passes. Output:\n{shown}]"⟩) rt
                        rt ← exec (.run a) rt
                      else IO.eprintln "[verify] passed"
                if toolsOn && !req.handoff && !req.final then
                  -- asynchronous tools: `start` is answered at once (the paired result); `stop` ends a job
                  match parseAsync text with
                  | some (.startWait ms) => do
                    let jid := toolId
                    toolId := toolId + 1
                    -- a cancellable wait: it polls for cancellation every 50 ms (a plain sleep cannot be stopped)
                    let t ← IO.asTask (do
                      let mut left := ms
                      while left > 0 && !(← IO.checkCanceled) do
                        IO.sleep 50
                        left := left - min left 50
                      pure s!"waited {ms - left} of {ms} ms")
                    jobs := jobs.push (jid, t)
                    IO.eprintln s!"[tool] started job {jid} (wait {ms} ms)"
                    rt ← exec (.inject a ⟨2, ← putEx s!"[started job {jid}: it runs in the background; its result will arrive as a message; reply TOOL stop {jid} to end it]"⟩) rt
                    rt ← exec (.run a) rt
                  | some (.stop jid) => do
                    let known := jobs.any (·.1 == jid)
                    if let some (_, t) := jobs.find? (·.1 == jid) then IO.cancel t
                    jobs := jobs.filter (·.1 != jid)    -- a stopped job never delivers (`stopped_never_delivers`)
                    IO.eprintln s!"[tool] stop job {jid} ({if known then "stopped" else "not running"})"
                    rt ← exec (.inject a ⟨2, ← putEx (if known then s!"[job {jid} stopped]" else s!"[job {jid} is not running]")⟩) rt
                    rt ← exec (.run a) rt
                  | none => pure ()
                  match parseToolCall text with
                  | none => pure ()
                  | some (tool, path, page) => do
                    let safe := !path.startsWith "/" && !((path.splitOn "/").contains "..")
                    let file ← if tool == Lung.recallTool then
                        -- recall: a stored record by handle (never the system text, handle 0)
                        (do let st ← store.get
                            pure (path.toNat?.bind fun h => if 1 ≤ h && h < st.size then some st[h]! else none))
                      else if safe then (do (some <$> IO.FS.readFile path).catchExceptions fun _ => pure none)
                      else pure none
                    let c : ToolCall := ⟨toolId, tool, page⟩
                    let msg := match file with
                      | none => "[tool error: no such readable file]"
                      | some f =>
                        let (out, o) := Lung.runRead f c
                        -- doom-loop guard (spec `dispatchGuarded`): the same call a 3rd time is refused
                        let g := LungSpec.dispatchGuarded 3 (toolHist.map fun (p, n) => (tool, n + 1000 * p.hash.toNat % 1000003))
                          (Lung.registry 1000000) Lung.grants (fun _ => some 0)
                          ⟨toolId, tool, page + 1000 * path.hash.toNat % 1000003⟩
                        match (if g.outcome == .repeated then ToolOutcome.repeated else o) with
                        | .ok _ => out
                        | .badArgs => "[tool error: page out of range]"
                        | .denied => "[tool error: denied]"
                        | .unknownTool => "[tool error: unknown tool]"
                        | .failed => "[tool error: failed]"
                        | .repeated => "[tool error: repeated]"
                    toolId := toolId + 1
                    toolHist := (path, page) :: toolHist
                    IO.eprintln s!"[tool] {if tool == Lung.recallTool then "recall" else "read_file"} {path} page {page} -> {msg.length} chars"
                    rt ← exec (.inject a ⟨2, ← putEx msg⟩) rt
                    rt ← exec (.run a) rt
                    if (← IO.getEnv "LUNG_CRASH") == some "tool" then
                      IO.eprintln "[crash] simulated process death after the tool ran, before the reply was applied"
                      IO.Process.exit 9
                -- deliver finished jobs as messages; a model about to stop with jobs still running does not
                -- finish past them (spec `finish_needs_jobs_done`): wait for them and hand over their results
                if toolsOn && !req.handoff && !req.final then
                  let hasCall := (parseToolCall text).isSome || (parseAsync text).isSome
                  let mut keep : Array (Nat × Task (Except IO.Error String)) := #[]
                  for (jid, t) in jobs do
                    if (← IO.hasFinished t) || !hasCall then
                      let res ← IO.wait t
                      let m := match res with | .ok v => v | .error e => s!"failed: {e}"
                      IO.eprintln s!"[tool] job {jid} finished: {m}"
                      rt ← exec (.inject a ⟨2, ← putEx s!"[job {jid} finished: {m}]"⟩) rt
                      rt ← exec (.run a) rt
                    else keep := keep.push (jid, t)
                  jobs := keep
                pure (.reply (← put (if calls.isEmpty then text else Lung.Native.encodeAssistant text calls)) cost)
          -- scheduling policy (Schedule.lean): never block with ready work. Work made ready since the loop head
          -- (a steer, a refusal sent to the steward) is run first; then the world is quiescent.
          let mut ready2 := true
          while ready2 do
            match LungSpec.readyActor nActors (rt.abs default) with
            | some b => rt ← exec (.run b) rt
            | none => ready2 := false
          unless LungSpec.quiescentB nActors (rt.abs default) do
            throw (IO.userError "scheduling violation: blocking completion with ready work")
          rt ← exec (.complete a r) rt
    -- the steward supervises (spec `supervise`): restart only a transient provider failure, within budget
    match rt.st[2]! with
    | .sink (some (.failure k)) =>
      if LungSpec.supervise 2 restartsUsed k == .restart then
        restartsUsed := restartsUsed + 1
        IO.eprintln s!"[steward] child failed ({repr k}); restarting it ({restartsUsed}/2) with the budget it had left"
        log (.restart 3)
        rt := applyRestart rt 3
        prevCtx := []; prevEpoch := 0   -- a fresh agent starts a new cache lineage
        rt ← exec (.inject 3 ⟨2, ← putEx prompt⟩) rt
      else break
    | _ => break
  IO.eprintln s!"[metrics] model calls {llmCalls}, prompt tokens {sumPrompt}, cached {sumCached} ({if sumPrompt > 0 then sumCached * 100 / sumPrompt else 0}%), explicit cache breaks {breaks}, model drift {modelDrift}, store {(← store.get).size} records"
  report rt (← store.get)
