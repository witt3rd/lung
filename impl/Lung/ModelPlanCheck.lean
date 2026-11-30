import LungSpec
import Lung.Env
import Lung.ReplyCheck
/-! # The model call's decisions, pinned against the handler code they replaced (`LungSpec.ModelPlan`, `LungSpec.Policy`; glue E1)

The theorems say the request is recorded, a silent cache break is named only when it is one, an overflow is refused, a failure is one event, a route's setting is named, and so on.
They do not say the words and the cases are those `Interp.callModel`, `storeCalls`, `Models.thisKind` and `Models.resolve` had before the spec decided. This suite writes
that code out as it stood (`old*`, test code: not part of what `lung-agent` executes) and compares it with the spec's over every case that matters: requests that extend the previous one,
break it with and without a higher epoch, overflow, and have and lack a delay; the closing message and the handle index over every kind of block; every outcome's words; the served
model that is and is not the configured one; every combination of role, agent kind, provider, profile and settings. `Lung.ReplyCheck` pins the calls of a reply (`storeCalls`). -/
namespace Lung.ModelPlanCheck
open Lean LungSpec LungSpec.System LungSpec.ModelPlan LungSpec.Policy

def ev (e : SEvent) : String := (SEvent.toJson e).compress

/-! ## The old handler, verbatim: the request's decisions (what it printed, kept, refused and slept) -/

structure OldKept where
  prevCtx : List Block
  prevEpoch : Nat
  breaks : Nat

def oldRequest (window : Nat) (sx : OldKept) (req : LlmReq) : List String × OldKept × Option SEvent × Option Nat :=
  let extends_ := sx.prevCtx.isPrefixOf req.context
  let say := s!"[core] request: {req.context.length} blocks, ~{ctxSize req.context} tokens (window {window}), epoch {req.epoch}, extends previous: {extends_}"
  let warn := if !extends_ && !(req.epoch > sx.prevEpoch) && sx.prevCtx.length > 0 then ["[core] SPEC VIOLATION: silent cache break"] else []
  let kept := { sx with prevCtx := req.context, prevEpoch := req.epoch, breaks := sx.breaks + (if req.epoch > sx.prevEpoch then 1 else 0) }
  if ctxSize req.context > window then
    (say :: warn ++ ["[core] request does not fit the prompt limit even after elision; not sent (overflow)"], kept, some (.llmFailed ⟨.overflow, none⟩), none)
  else (say :: warn, kept, none, if req.delayMs > 0 then some req.delayMs else none)

def oldSleep (delayMs j : Nat) : Nat := min (delayMs * j / 100) (max delayMs 120000)

/-- The messages and the initiative, as `callModel` built them (the closing message from `ReplyCheck.oldTail`'s shape, the rendering a given array). -/
def oldMsgs (sys : String) (rendered : Array (String × String)) (req : LlmReq) (summaryP handoffP idx : String) : Array (String × String) × Bool :=
  let msgs2 := #[("system", sys)] ++ rendered
  let msgs := match (if req.handoff then some ((if req.summary then summaryP else handoffP) ++ idx)
      else if req.final then some "This is your last call. Answer now in plain text from what you have; do not use a tool call." else none) with
    | some t => msgs2.push ("user", t)
    | none => msgs2
  (msgs, msgs.back?.map (·.1) != some "user")

def oldNoteWords (limit : Nat) : Nat := limit / 8 * 3 / 5

/-- The handle index as the handler wrote it, with the cap of 60 deleted: every block's handle, oldest first, none dropped. The enumeration
below reaches a context of 70 blocks, so a cap of any size is what this oracle would disagree with. -/
def oldHandleIndex (ctx : List Block) : String :=
  let hs := ctx.filterMap fun
    | .user _ p => some s!"{p.handle} (user)"
    | .assistant p => some s!"{p.handle} (assistant)"
    | .elided _ h => some s!"{h} (elided)"
  if hs.isEmpty then "" else
    " The full text of your messages stays stored; cite the handles you may need in your note, and you can read one later with `TOOL recall H`. Handles, oldest first: " ++ ", ".intercalate hs ++ "."

def oldSummary (limit : Nat) : String :=
  s!"Keep it under {oldNoteWords limit} words. Summarize the conversation so far for someone who will continue it without seeing it: the task, facts and results established, decisions made, and what remains. Neutral, factual, plain text, no TOOL line."

def oldHandoff (limit : Nat) : String :=
  s!"Keep it under {oldNoteWords limit} words. Your context is nearly full and will be replaced. Write a handoff note to your future self: the task, what you have learned or done so far (keep key facts, names, numbers and file contents you still need), and what to do next. Plain text, no TOOL line."

/-- The words and the effect of the provider's answer, as the handler had them. -/
def oldFailure (f : ProviderFailure) (msg : String) : String × List SEvent := (s!"[core] provider failure ({repr f.cls}): {msg}", [.llmFailed f])

def oldDrift (model : String) (served : Option String) : Option String :=
  match served with
  | some s => if LungSpec.Policy.sameModel model s then none else some s!"[drift] configured {model}, the provider served {s}"
  | none => none

/-! ## The old route, verbatim, over the values the environment held -/

def oldThisKind (role agent : Option String) : LungSpec.Policy.Kind :=
  match role with
  | some r => if r == "chief" || r == "steward" then LungSpec.Policy.Kind.ofString r else .solo
  | none => LungSpec.Policy.Kind.ofString (agent.getD "")

def oldHouse (copilot : Bool) : String :=
  if copilot then "claude-sonnet-5.5" else "deepseek/deepseek-v4.1-flash-1017"

def oldResolve (kind : LungSpec.Policy.Kind) (profile envProvider per fleet : Option String) : Option String × String × String :=
  let profile := profile.getD "default"
  let (spec, from_) := LungSpec.Policy.modelChoice per fleet
  let source := match from_ with | .role => s!"LUNG_MODEL_{kind.envSuffix}" | .fleet => "LUNG_MODEL" | .house => "the house default"
  let (provSpec, model) := match spec with
    | some s => LungSpec.Policy.splitSpec s
    | none => (none, "")
  let copilot := match provSpec with
    | some "copilot" => true
    | some _ => false
    | none => envProvider == some "github-copilot"
  ((if copilot then some profile else none), (if model.isEmpty then oldHouse copilot else model), source)

/-! ## The comparisons -/

def selfTest : IO UInt32 := do
  let mut bad : Nat := 0
  let mut n : Nat := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[model plan] {m}"
  -- the request: against what the previous one left, the window and the delay
  let ctxs : List (List Block) := [[], [.user 1 (.ref 0 3)], [.user 1 (.ref 0 3), .assistant (.ref 1 4)], [.assistant (.ref 1 4)], [.user 1 (.ref 0 30), .elided true 2],
    [.user 1 (.failure .oversized)]]
  for prev in ctxs do
    for ctx in ctxs do
      for pe in [0, 2] do
        for epoch in [0, 1, 2, 3] do
          for window in [0, 6, 7, 40, 1000] do
            for delay in [0, 1, 500] do
              for brk in [0, 5] do
                let req : LlmReq := { context := ctx, final := false, delayMs := delay, epoch }
                let (words, kept, refused, wait) := oldRequest window ⟨prev, pe, brk⟩ req
                let p := intake window prev pe brk req
                let refusedWords := p.refused.map (·.1)
                let mine := p.say :: p.warn.toList ++ refusedWords.toList
                n := n + 1
                if mine != words then fail s!"request words {repr ctx} {window}"; bad := bad + 1
                if (p.prevCtx, p.prevEpoch, p.breaks) != (kept.prevCtx, kept.prevEpoch, kept.breaks) then fail "request kept"; bad := bad + 1
                if (p.refused.map (ev ·.2)) != (refused.map ev) then fail "request refusal"; bad := bad + 1
                if p.refused.isNone && p.delay != wait then fail "request delay"; bad := bad + 1
  for d in [0, 1, 7, 1000, 130000] do
    for j in [80, 100, 120] do
      n := n + 1
      if sleepMs d j != oldSleep d j then fail "sleep"; bad := bad + 1
  if jitterLo != 80 || jitterHi != 120 then fail "jitter"; bad := bad + 1
  -- the closing message, the messages and the initiative
  let hctxs : List (List Block) := ctxs ++ [(List.range 70).map fun i => Block.user 1 (.ref i 1)]
  let rendered : List (Array LungSpec.Stored.Msg) := [#[], #[.text "user" "hi"], #[.text "user" "hi", .text "assistant" "yo"], #[.asst "" #[]], #[.text "user" "a", .tool "i" "c"]]
  for ctx in hctxs do
    if handleIndex ctx != oldHandleIndex ctx then fail "handle index"; bad := bad + 1
    for window in [0, 800, 8000] do
      for final in [false, true] do
        for handoff in [false, true] do
          for summary in [false, true] do
            let req : LlmReq := { context := ctx, final, delayMs := 0, epoch := 0, handoff, summary }
            for r in rendered do
              n := n + 1
              let (old, oldInit) := oldMsgs "sys" (r.map Lung.ReplyCheck.msgPair) req (oldSummary window) (oldHandoff window) (oldHandleIndex ctx)
              let new := requestMsgs "sys" r (closing window req)
              if old != new.map Lung.ReplyCheck.msgPair || oldInit != agentInitiated new then fail s!"messages {final} {handoff} {summary}"; bad := bad + 1
  for w in [0, 1, 7, 8, 800, 8000] do
    if summaryPrompt w != oldSummary w || handoffPrompt w != oldHandoff w then fail "prompts"; bad := bad + 1
  if callLine "m" 3 != "[core] LLM call -> m (3 blocks)" then fail "call line"; bad := bad + 1
  -- the outcomes: a failure (every class), a bad reply, drift, usage, a cut-off reply
  for cls in [ProviderClass.rateLimit, .overloaded, .transport, .timeout, .auth, .quota, .config, .refused, .overflow, .invalid, .output, .interrupted] do
    for ra in [none, some 0, some 1500] do
      for msg in ["", "boom: x", "é\n"] do
        n := n + 1
        let (w, es) := oldFailure ⟨cls, ra⟩ msg
        let o := providerFailed ⟨cls, ra⟩ msg
        if o.say != w || o.events.map ev != es.map ev then fail s!"failure {repr cls}"; bad := bad + 1
  for err in ["", "empty reply", "x:y"] do
    let o := badReply err
    if o.say != s!"[core] bad reply: {err}" || o.events.map ev != [ev (.llmFailed ⟨.output, none⟩)] then fail "bad reply"; bad := bad + 1
  for m in ["", "gpt", "~vendor/x-latest", "vendor/x", "claude-sonnet-5.5"] do
    for s in [none, some "", some "gpt", some "vendor/x-2026", some "~vendor/x-latest", some "claude-sonnet-5.5", some "other"] do
      n := n + 1
      if driftNote m s != oldDrift m s then fail s!"drift {repr m} {repr s}"; bad := bad + 1
  if usageLine 120 100 != "[core] usage: prompt 120 tokens, cached 100" then fail "usage line"; bad := bad + 1
  if cutNote false 3 != none || cutNote true 2 != some ("[core] the provider cut the reply off (finish_reason length): 2 tool call(s) in it are not run", LungSpec.Reply.cutOffNote) then fail "cut note"; bad := bad + 1
  for cut in [false, true] do
    for note in [some (Payload.ref 3 20), some (.failure .oversized), none] do
      let reply : SEvent := .llmReply (.ref 5 2) 9 [⟨1, 1, 2⟩] cut
      let old := match cut, note with | true, some (.ref h n) => [SEvent.deliver .owner ⟨1, .ref h n⟩, reply] | _, _ => [reply]
      n := n + 1
      if (finish (.ref 5 2) 9 [⟨1, 1, 2⟩] cut note).map ev != old.map ev then fail "finish"; bad := bad + 1
  if storedHandle (.ref 4 9) != some 4 || storedHandle (.failure .oversized) != none then fail "stored handle"; bad := bad + 1
  -- the route: every role, agent kind, provider, profile and setting
  let kindNames : List (Option String) := [none, some "chief", some "steward", some "crew", some "validator", some "solo", some "other", some ""]
  for role in kindNames do
    for ak in kindNames do
      n := n + 1
      if kindOf role ak != oldThisKind role ak then fail s!"kind {repr role} {repr ak}"; bad := bad + 1
  let settings : List (Option String) := [none, some "m", some "copilot:claude-c", some "openrouter:deepseek/y", some "copilot:", some "openrouter:", some "x:y", some "",
    some "copilot", some "vendor/model:tag"]
  for kind in [LungSpec.Policy.Kind.chief, .steward, .crew, .validator, .solo] do
    for profile in [none, some "work"] do
      for prov in [none, some "github-copilot", some "openrouter"] do
        for per in settings do
          for fleet in settings do
            n := n + 1
            let (c, m, s) := oldResolve kind profile prov per fleet
            let r := routeOf kind profile prov per fleet
            if (r.copilot, r.model, r.source) != (c, m, s) then fail s!"route {repr kind.name} {repr per} {repr fleet}"; bad := bad + 1
            if r.describe != s!"{m} via {if c.isSome then "github-copilot" else "openrouter"} (from {s})" then fail "describe"; bad := bad + 1
  if roleVar != "LUNG_ROLE" || agentKindVar != "LUNG_AGENT_KIND" || profileVar != "LUNG_AUTH_PROFILE" || providerVar != "LUNG_PROVIDER" || modelVar != "LUNG_MODEL"
      || modelVarOf .crew != "LUNG_MODEL_CREW" then fail "variable names"; bad := bad + 1
  -- the handler's tool check: a schema consulted only for a tool that exists
  let valid : Nat → LeanJson.Compat.Json → Bool := fun _ _ => true
  if (callCheck ["a", "b"] valid ⟨"i", "b", "{}"⟩) != (2, true, some "{}") || (callCheck ["a"] valid ⟨"i", "z", "{}"⟩) != (0, false, none)
      || (callCheck ["a"] valid ⟨"i", "a", "nope"⟩) != (1, false, none) then fail "call check values"; bad := bad + 1
  if bad == 0 then IO.println s!"model plans (request, messages, outcomes, drift, route): {n} cases, byte-identical to the old handlers"
  pure bad.toUInt32

end Lung.ModelPlanCheck
