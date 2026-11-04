import Lean.Data.Json
import LungSpec
import Lung.Breaker
import Lung.Http
import Lung.Copilot
import Lung.CopilotNet
import LungSpec.Policy
import Lung.Native
/-! The model-call plumbing shared by every driver: the chat-completions request body, the call (with the Copilot bearer
and the machine-wide breaker), reply parsing, and the compaction prompts. Moved out of `Main.lean` (decision 0007: the
driver shrinks to handlers). -/
open LungSpec Lean

namespace Lung.Llm

/-- The one size estimate (`LungSpec.Policy.estimateTokens`, in UTF-8 bytes). -/
def estimateTokens (text : String) : Nat := LungSpec.Policy.estimateTokens text.utf8ByteSize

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
    | some p, some c => LungSpec.Policy.weightedCost p cached c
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
      let (tok, b) ← try Lung.Copilot.bearer prof force Lung.CopilotNet.mint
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


/-- The chief's standing instructions (consumer text; the kernel supplies the verbs and the records). -/
def chiefPreamble : String :=
  "CHIEF-MODE. You are the principal's chief of staff. You do no project work. Your queue is your own record; the ledger is " ++
  "where asks come from and where status goes. Use `list_asks`, then `take_ask` to copy an ask into your record (an ask " ++
  "without an Intent and a Done when is refused: do not guess it, say so). Hand a taken ask to a steward with " ++
  "`start_steward`; its report arrives as a message. Never accept a steward's own word that work is done: call `verify_ask`, " ++
  "which has a validator that is not the steward judge it (if the work is delivered on a branch and not yet landed, pass the branch named in the steward's report as `ref` and its pull request URL as `pr`: the ask closes only once that pull request is MERGED), and only after its PASS call `close_ask`. A decision only the " ++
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
  "If it does not pass, use `rework_task` with specific instructions, or `stop_task`. A done task is delivered as a pull request with `deliver_task` (once; it never merges, and its result names the PR, which your report must name). To redirect a crew coder that is still running, use `steer_task`: it reads the message at its next turn boundary. Merging (`land_task`) needs the principal's " ++
  "authority and is refused without it: if it is refused, say so plainly and stop. Use `list_tasks` and `read_task` to " ++
  "check state. Several tasks may run at once. When every task is settled, answer in plain text with the outcome: what landed, " ++
  "what did not and why, and what needs the principal's decision. Name each task's branch (for example agent/1-t1) and its worktree in that report, so whoever verifies it can find the delivered work. State outcomes, not machinery.\n\n"


/-! ## The conformance suite -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[model-call conformance] FAILED: {what}"
    pure c
  let msgs : Array (String × String) := #[("system", "sys"), ("user", "hi"), ("@json", "{\"role\":\"tool\",\"content\":\"r\"}")]
  let j (body : String) : Json := (Json.parse body).toOption.getD Json.null
  let get (x : Json) (k : String) : Option Json := (x.getObjVal? k).toOption
  let b := j (chatBody "m" none msgs)
  let arr := ((get b "messages").bind (·.getArr?.toOption)).getD #[]
  ok := (← chk "the model and the messages go in order, one message per block" ((get b "model") == some (Json.str "m") && arr.size == 3)) && ok
  ok := (← chk "a role of @json carries a whole provider message" ((arr[2]?.bind fun m => get m "role") == some (Json.str "tool"))) && ok
  ok := (← chk "no max_tokens unless one was asked for (lung does not limit what a model may produce)" ((get b "max_tokens").isNone)) && ok
  ok := (← chk "streaming is on by default, with usage included" ((get b "stream") == some (Json.bool true) && (get b "stream_options").isSome)) && ok
  ok := (← chk "no tools are declared unless given" ((get b "tools").isNone)) && ok
  let b2 := j (chatBody "m" (some 4000) msgs (some (Json.arr #[Json.mkObj [("type", "function")]])) true false)
  ok := (← chk "an asked-for max_tokens is sent" ((get b2 "max_tokens") == some (Json.num 4000))) && ok
  ok := (← chk "tools are declared, and tool_choice none on the final or a compaction call" ((get b2 "tools").isSome && (get b2 "tool_choice") == some (Json.str "none") && (get b2 "stream").isNone)) && ok
  let usage := "{\"usage\":{\"prompt_tokens\":120,\"prompt_tokens_details\":{\"cached_tokens\":100}}}"
  ok := (← chk "the provider's prompt and cached tokens are read" (parseCache usage == some (120, 100))) && ok
  ok := (← chk "a reply without usage reports none" (parseCache "{}" == none)) && ok
  ok := (← chk "the compaction prompts ask for a bounded note" ((handoffPrompt 8000).contains "words" && (summaryPrompt 8000).contains "words")) && ok
  ok := (← chk "the handle index names the dropped messages" ((handleIndex [.user 1 (.ref 5 10), .assistant (.ref 6 10)]).contains "5 (user)")) && ok
  if ok then IO.println "model-call conformance: the request body (order, @json, no invented max_tokens, streaming, tools), usage parsing and the compaction prompts keep the contract: ok"; return 0
  else return 1

end Lung.Llm
