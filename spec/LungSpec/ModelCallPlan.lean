import Std.Time
import LungSpec.Reply
import LungSpec.Off
import LungSpec.CacheMark
import LungSpec.ToolPorts
import LungSpec.WireError
import LungSpec.NativeTools
/-! # Model-call handler orchestration (`Lung.Interp.storeCalls`, `Lung.Interp.callModel`)

Moves the monadic orchestration of `Lung.Interp.storeCalls` and `Lung.Interp.callModel`
(`impl/Lung/ModelCall.lean`) into `LungSpec.ModelCallPlan`, so `impl/Lung/ModelCall.lean` only binds
the concrete `Env` (`IO.Ref`, `IO.eprintln`, `IO.rand`, `IO.sleep`, `IO.monoNanosNow`,
`Std.Time.Timestamp.now`, `Lung.Instances.offActive`, `Lung.Native`, `Lung.Llm`,
`Lung.classifyError`, `Lung.Reasoning.record`).

* **`storeCallsM`**: iterates `native` in order, checks each call via `ModelPlan.callCheck`,
  stores the arguments text when present via `put`, and returns `Reply.replyCalls base found`.
* **`callModelM`**:
  1. Reads `store` and `stats`; runs `ModelPlan.intake`, logs `plan.say` and `plan.warn`,
     updates `prevCtx`/`prevEpoch`/`breaks`.
  2. If `plan.refused` is `some (line, ev)`, logs `line` and returns `[ev]` without sleeping or
     calling the provider (`callModelM_refused`).
  3. Otherwise waits if `plan.delay` is `some d` (drawing jitter in `[jitterLo, jitterHi]` and
     sleeping `sleepMs d j` ms), then checks `Off.callGate` (`offActive`). If refused by the off
     switch, logs `line` and returns `[ev]` without calling the provider (`callModelM_off`).
  4. Otherwise builds `closing`, `rendered`, `hist`, `msgs`, `cacheAt`, logs `callLine`, measures
     `tSend`/`tEnd`/`wall`, updates `lastEnd`/`tools`/`gateMs`, and dispatches on
     `ModelPlan.planOutcome`:
     - `.error (rec, say, evs)`: records `rec`, logs `say`, returns `evs` (`callModelM_error`).
     - `.ok act`: records `act.record`, updates usage/drift/calls/prompt/cached stats, logs
       `act.logs`, appends `act.native` to `calls` starting at `base`, runs `storeCallsM`, stores
       `act.storedText`, logs and stores `act.cutNote` if any, records reasoning, and returns
       `ModelPlan.finish payload act.weight cs act.cut note` (`callModelM_ok`).

Not proved: that `Lung.Interp.callModel` / `Lung.Interp.storeCalls` bind real `IO.Ref`, clock,
RNG, off-switch file, `Lung.Llm.chatReplyW`, and `Lung.Reasoning.record` ports (`scripts/test_overflow.sh`,
`scripts/test_stream.sh`, `scripts/test_models.sh`, `scripts/test_core.sh`, `scripts/test_cache_mark.sh`). -/
namespace LungSpec.ModelCallPlan
open LungSpec LungSpec.System LungSpec.Reply LungSpec.ModelPlan

/-- Inputs of one model call that depend only on the run's configuration and not on mutable `Env`
refs. -/
structure CallCfg where
  window : Nat
  ctxLimit : Nat
  outcomes : Bool
  sysText : String
  cache : Option String
  model : String
  spend : Option SpendRun.Settings
  weigh : Option VbmLlm.OpenAI.Usage → Nat

/-- Snapshot of the mutable stats fields read at the start of `callModelM`. -/
structure StatsSnap where
  prevCtx : List Block
  prevEpoch : Nat
  breaks : Nat
  lastEnd : Nat
  gateMs : Nat
  tools : CallNumbers.Tools

/-- Configuration and port hooks for `storeCallsFromToolsM` and `callModelWithHooksM`,
parameterized over the monad `m`, reference type `R`, tool type `T`, error type `E`,
reasoning config type `RC`, and journal type `J`. -/
structure ModelCallHooks (m : Type → Type) (R : Type → Type) (T E RC J : Type) where
  getRef : ∀ {α : Type}, R α → m α
  modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit
  getStatsSnap : m StatsSnap
  setIntakeStats : List Block → Nat → Nat → m Unit
  setPostCallStats : Nat → m Unit
  applyReplyStats : ReplyAction → m Unit
  log : String → m Unit
  rand : Nat → Nat → m Nat
  sleep : UInt32 → m Unit
  offActive : m Bool
  renderCtx : Array String → List Block → Array Stored.Msg
  monoNanosNow : m Nat
  nowTimestamp : m Std.Time.Timestamp
  toolName : T → String
  toolValid : T → LeanJson.Compat.Json → Bool
  chatReplyW :
    Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
      m (Except E (Except String WireReply.Reply))
  chatBody :
    String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
      Option String → Option Nat → String
  classifyError : String → ProviderFailure × String
  errToString : E → String
  noteRec : CallNumbers.Rec → m Unit
  putText : String → m Payload
  recordReasoning : RC → J → Option String → Option Nat → m Unit
  weigh : Option VbmLlm.OpenAI.Usage → Nat

/-- Per-run environment values bound by `callModelWithHooksM`. -/
structure ModelCallEnv (R : Type → Type) (T RC J : Type) where
  storeRef : R (Array String)
  callsRef : R (Array Stored.Call)
  tools : Array T
  toolDecls : List VbmLlm.OpenAI.Tool
  model : String
  base : String
  key : String
  cp : Option String
  sysText : String
  maxTokens : Option Nat
  httpMs : Nat
  reasoningOpt : Option String
  window : Nat
  ctxLimit : Nat
  cache : Option String
  spend : Option SpendRun.Settings
  outcomes : Bool
  reasoningCfg : Option RC
  journal : Option J

/-- Monadic orchestration of `storeCalls`: checks each native call with `callCheck`, stores
arguments when `some`, and numbers the resulting `ToolCall`s from `base`. -/
def storeCallsM {m : Type → Type} [Monad m]
    (put : String → m Payload)
    (names : List String)
    (valid : Nat → LeanJson.Compat.Json → Bool)
    (base : Nat)
    (native : List Stored.Call) : m (List ToolCall) := do
  let found ← native.mapM fun c => do
    let (tool, ok, text) := callCheck names valid c
    let stored ← text.mapM put
    pure (tool, ok, stored.bind storedHandle)
  pure (replyCalls base found)

/-- Monadic orchestration of `callModel` over typed effect ports. -/
def callModelM {m : Type → Type} [Monad m]
    (getStore : m (Array String))
    (getStats : m StatsSnap)
    (log : String → m Unit)
    (setIntakeStats : List Block → Nat → Nat → m Unit)
    (randJitter : Nat → Nat → m Nat)
    (sleep : Nat → m Unit)
    (getOffActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (sendChat : Array Stored.Msg → Bool → Option Nat → Option String → m (Except (ProviderFailure × String) (Except String WireReply.Reply)))
    (monoNanosNow : m Nat)
    (wallMsNow : m Nat)
    (setPostCallStats : Nat → m Unit)
    (noteRec : CallNumbers.Rec → m Unit)
    (applyReplyStats : ReplyAction → m Unit)
    (pushCalls : Array Stored.Call → m Nat)
    (storeCalls : Nat → Array Stored.Call → m (List ToolCall))
    (putText : String → m Payload)
    (recordReasoning : Option String → Option Nat → m Unit)
    (cfg : CallCfg) (req : LlmReq) : m (List SEvent) := do
  let st ← getStore
  let sx ← getStats
  let plan := intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req
  log plan.say
  plan.warn.forM log
  setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
  if let some (line, ev) := plan.refused then
    log line
    return [ev]
  let waitMs ← match plan.delay with
    | some d => do
      let j ← randJitter jitterLo jitterHi
      let ms := sleepMs d j
      sleep ms
      pure ms
    | none => pure 0
  if let some (line, ev) := LungSpec.Off.callGate (← getOffActive) then
    log line
    return [ev]
  let closing := closingK cfg.outcomes cfg.ctxLimit req
  let rendered := renderCtx st req.context
  let hist := requestMsgs cfg.sysText rendered none
  let msgs := requestMsgs cfg.sysText rendered closing
  let cacheAt := LungSpec.CacheMark.cacheAt (LungSpec.CacheMark.settingOf cfg.cache) hist.toList
  log (callLine cfg.model req.context.length)
  let tSend ← monoNanosNow
  let result ← sendChat msgs (toolsOffK cfg.outcomes req) cacheAt closing
  let tEnd ← monoNanosNow
  let wall ← wallMsNow
  setPostCallStats tEnd
  match planOutcome cfg.weigh cfg.spend cfg.model cfg.outcomes cfg.ctxLimit req sx.lastEnd tSend tEnd waitMs sx.gateMs wall sx.tools result with
  | .error (callRecord, say, evs) =>
    noteRec callRecord
    log say
    pure evs
  | .ok act =>
    noteRec act.record
    applyReplyStats act
    act.logs.forM log
    let base ← pushCalls act.native
    let cs ← storeCalls base act.native
    let payload ← putText act.storedText
    let cutNotePayload ← act.cutNote.mapM fun (line, text) => do log line; putText text
    recordReasoning act.reasoning act.reasoningTokens
    pure (finish payload act.weight cs act.cut cutNotePayload)

/-- Store and validate native tool calls against `tools` using `toolName`/`toolValid` callbacks. -/
def storeCallsWithM {m : Type → Type} [Monad m] {T : Type}
    (toolName : T → String) (toolValid : T → LeanJson.Compat.Json → Bool)
    (put : String → m Payload) (tools : Array T)
    (base : Nat) (native : Array Stored.Call) : m (List ToolCall) :=
  storeCallsM put (tools.toList.map toolName)
    (fun slot j => (tools[slot]?.map (fun t => toolValid t j)).getD false)
    base native.toList

/-- Store and validate native tool calls against `tools` using `toolName`/`toolValid` from
`ModelCallHooks`. -/
def storeCallsFromToolsM {m : Type → Type} [Monad m] {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (put : String → m Payload) (tools : Array T)
    (base : Nat) (native : Array Stored.Call) : m (List ToolCall) :=
  storeCallsWithM h.toolName h.toolValid put tools base native

/-- Execute one model call using `ModelCallHooks` and `ModelCallEnv`, delegating all
orchestration to `callModelM`. -/
def callModelWithHooksM {m : Type → Type} [Monad m] {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (e : ModelCallEnv R T RC J) (req : LlmReq) :
    m (List SEvent) :=
  callModelM
    (h.getRef e.storeRef)
    h.getStatsSnap
    h.log
    h.setIntakeStats
    h.rand
    (fun ms => h.sleep ms.toUInt32)
    h.offActive
    h.renderCtx
    (fun msgs toolsOff cacheAt _closing =>
      let body := h.chatBody e.model e.maxTokens msgs e.toolDecls toolsOff true e.reasoningOpt cacheAt
      (do
        let result ← h.chatReplyW e.cp e.base e.key body e.httpMs.toUInt32
          (agentInitiated msgs) (progressKind (closingK e.outcomes e.ctxLimit req))
        pure (result.mapError fun err => h.classifyError (h.errToString err))))
    h.monoNanosNow
    (do pure (← h.nowTimestamp).toMillisecondsSinceUnixEpoch.val.toNat)
    h.setPostCallStats
    h.noteRec
    h.applyReplyStats
    (fun native => do
      let base := (← h.getRef e.callsRef).size
      h.modifyRef e.callsRef (· ++ native)
      pure base)
    (storeCallsFromToolsM h h.putText e.tools)
    h.putText
    (fun text tokens =>
      if let (some rc, some j) := (e.reasoningCfg, e.journal) then
        h.recordReasoning rc j text tokens
      else pure ())
    ⟨e.window, e.ctxLimit, e.outcomes, e.sysText, e.cache, e.model, e.spend, h.weigh⟩
    req

/-! ## Theorems -/

/-- `storeCallsM` on an empty list of native calls returns `[]` without invoking `put`. -/
theorem storeCallsM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    (put : String → m Payload) (names : List String) (valid : Nat → LeanJson.Compat.Json → Bool) (base : Nat) :
    storeCallsM put names valid base [] = pure [] := by
  simp [storeCallsM, replyCalls]

/-- `storeCallsM` on a single call checks it with `callCheck`, stores its text if `some`, and
numbers it at `base`. -/
theorem storeCallsM_singleton {m : Type → Type} [Monad m] [LawfulMonad m]
    (put : String → m Payload) (names : List String) (valid : Nat → LeanJson.Compat.Json → Bool)
    (base : Nat) (c : Stored.Call) :
    storeCallsM put names valid base [c] = (do
      let (tool, ok, text) := callCheck names valid c
      let stored ← text.mapM put
      pure (replyCalls base [(tool, ok, stored.bind storedHandle)])) := by
  simp [storeCallsM]

/-- When `plan.refused = some (line, ev)`, `callModelM` logs `line` and returns `[ev]` without
sleeping or calling `sendChat`. -/
theorem callModelM_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    (st : Array String) (sx : StatsSnap)
    (log : String → m Unit)
    (setIntakeStats : List Block → Nat → Nat → m Unit)
    (randJitter : Nat → Nat → m Nat)
    (sleep : Nat → m Unit)
    (getOffActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (sendChat : Array Stored.Msg → Bool → Option Nat → Option String → m (Except (ProviderFailure × String) (Except String WireReply.Reply)))
    (monoNanosNow : m Nat) (wallMsNow : m Nat)
    (setPostCallStats : Nat → m Unit)
    (noteRec : CallNumbers.Rec → m Unit)
    (applyReplyStats : ReplyAction → m Unit)
    (pushCalls : Array Stored.Call → m Nat)
    (storeCalls : Nat → Array Stored.Call → m (List ToolCall))
    (putText : String → m Payload)
    (recordReasoning : Option String → Option Nat → m Unit)
    (cfg : CallCfg) (req : LlmReq) (line : String) (ev : SEvent)
    (href : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = some (line, ev)) :
    callModelM (pure st) (pure sx) log setIntakeStats randJitter sleep getOffActive renderCtx
      sendChat monoNanosNow wallMsNow setPostCallStats noteRec applyReplyStats pushCalls
      storeCalls putText recordReasoning cfg req = (do
      let plan := intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req
      log plan.say
      plan.warn.forM log
      setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      log line
      pure [ev]) := by
  simp [callModelM, href]

/-- When `plan.refused = none`, `plan.delay = none`, and `getOffActive` returns `true`,
`callModelM` logs `Off.offSay` and returns `[Off.callEvent]` without calling `sendChat`. -/
theorem callModelM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    (st : Array String) (sx : StatsSnap)
    (log : String → m Unit)
    (setIntakeStats : List Block → Nat → Nat → m Unit)
    (randJitter : Nat → Nat → m Nat)
    (sleep : Nat → m Unit)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (sendChat : Array Stored.Msg → Bool → Option Nat → Option String → m (Except (ProviderFailure × String) (Except String WireReply.Reply)))
    (monoNanosNow : m Nat) (wallMsNow : m Nat)
    (setPostCallStats : Nat → m Unit)
    (noteRec : CallNumbers.Rec → m Unit)
    (applyReplyStats : ReplyAction → m Unit)
    (pushCalls : Array Stored.Call → m Nat)
    (storeCalls : Nat → Array Stored.Call → m (List ToolCall))
    (putText : String → m Payload)
    (recordReasoning : Option String → Option Nat → m Unit)
    (cfg : CallCfg) (req : LlmReq)
    (href : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = none)
    (hdel : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).delay = none) :
    callModelM (pure st) (pure sx) log setIntakeStats randJitter sleep (pure true) renderCtx
      sendChat monoNanosNow wallMsNow setPostCallStats noteRec applyReplyStats pushCalls
      storeCalls putText recordReasoning cfg req = (do
      let plan := intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req
      log plan.say
      plan.warn.forM log
      setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      log Off.offSay
      pure [Off.callEvent]) := by
  simp [callModelM, href, hdel, Off.callGate_off]

/-- When `sendChat` returns a failure (`planOutcome ... = .error (rec, say, evs)`), `callModelM`
notes `rec`, logs `say`, and returns `evs` without touching reply stats or `storeCalls`. -/
theorem callModelM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (st : Array String) (sx : StatsSnap)
    (log : String → m Unit)
    (setIntakeStats : List Block → Nat → Nat → m Unit)
    (randJitter : Nat → Nat → m Nat)
    (sleep : Nat → m Unit)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (res : Except (ProviderFailure × String) (Except String WireReply.Reply))
    (tNow wall : Nat)
    (setPostCallStats : Nat → m Unit)
    (noteRec : CallNumbers.Rec → m Unit)
    (applyReplyStats : ReplyAction → m Unit)
    (pushCalls : Array Stored.Call → m Nat)
    (storeCalls : Nat → Array Stored.Call → m (List ToolCall))
    (putText : String → m Payload)
    (recordReasoning : Option String → Option Nat → m Unit)
    (cfg : CallCfg) (req : LlmReq)
    (callRecord : CallNumbers.Rec) (say : String) (evs : List SEvent)
    (href : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = none)
    (hdel : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).delay = none)
    (hplan : planOutcome cfg.weigh cfg.spend cfg.model cfg.outcomes cfg.ctxLimit req sx.lastEnd tNow tNow 0 sx.gateMs wall sx.tools res = .error (callRecord, say, evs)) :
    callModelM (pure st) (pure sx) log setIntakeStats randJitter sleep (pure false) renderCtx
      (fun _ _ _ _ => pure res) (pure tNow) (pure wall) setPostCallStats noteRec applyReplyStats
      pushCalls storeCalls putText recordReasoning cfg req = (do
      let plan := intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req
      log plan.say
      plan.warn.forM log
      setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      log (callLine cfg.model req.context.length)
      setPostCallStats tNow
      noteRec callRecord
      log say
      pure evs) := by
  simp [callModelM, href, hdel, Off.callGate_on]
  rw [hplan]

/-- When `planOutcome` returns `.ok act`, `callModelM` records `act.record`, applies `act`,
logs `act.logs`, pushes and stores calls, stores `act.storedText` and `act.cutNote`, records
reasoning, and returns `finish payload act.weight cs act.cut cutNotePayload`. -/
theorem callModelM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (st : Array String) (sx : StatsSnap)
    (log : String → m Unit)
    (setIntakeStats : List Block → Nat → Nat → m Unit)
    (randJitter : Nat → Nat → m Nat)
    (sleep : Nat → m Unit)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (res : Except (ProviderFailure × String) (Except String WireReply.Reply))
    (tNow wall : Nat)
    (setPostCallStats : Nat → m Unit)
    (noteRec : CallNumbers.Rec → m Unit)
    (applyReplyStats : ReplyAction → m Unit)
    (pushCalls : Array Stored.Call → m Nat)
    (storeCalls : Nat → Array Stored.Call → m (List ToolCall))
    (putText : String → m Payload)
    (recordReasoning : Option String → Option Nat → m Unit)
    (cfg : CallCfg) (req : LlmReq) (act : ReplyAction)
    (href : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = none)
    (hdel : (intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req).delay = none)
    (hplan : planOutcome cfg.weigh cfg.spend cfg.model cfg.outcomes cfg.ctxLimit req sx.lastEnd tNow tNow 0 sx.gateMs wall sx.tools res = .ok act) :
    callModelM (pure st) (pure sx) log setIntakeStats randJitter sleep (pure false) renderCtx
      (fun _ _ _ _ => pure res) (pure tNow) (pure wall) setPostCallStats noteRec applyReplyStats
      pushCalls storeCalls putText recordReasoning cfg req = (do
      let plan := intake cfg.window sx.prevCtx sx.prevEpoch sx.breaks req
      log plan.say
      plan.warn.forM log
      setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      log (callLine cfg.model req.context.length)
      setPostCallStats tNow
      noteRec act.record
      applyReplyStats act
      act.logs.forM log
      let base ← pushCalls act.native
      let cs ← storeCalls base act.native
      let payload ← putText act.storedText
      let cutNotePayload ← act.cutNote.mapM fun (line, text) => do log line; putText text
      recordReasoning act.reasoning act.reasoningTokens
      pure (finish payload act.weight cs act.cut cutNotePayload)) := by
  simp [callModelM, href, hdel, Off.callGate_on]
  rw [hplan]

/-! ## Non-vacuity witnesses -/

example :
    storeCallsM (m := Id) (fun _ => .ref 42 5) ["bash"] (fun _ _ => true) 10 [⟨"c0", "unknown", "{}"⟩] =
      [⟨10, 0, 0⟩] := by
  rw [storeCallsM_singleton (m := Id)]
  simp [callCheck_unknown]
  rfl

example :
    let cfg : CallCfg := ⟨10, 10, false, "sys", none, "m", none, fun _ => 1⟩
    let req : LlmReq := ⟨[Block.user 0 (.ref 1 20)], false, 0, 0, false, false⟩
    callModelM (m := Id) (pure #["sys", "hi"])
      (pure ⟨[], 0, 0, 0, 0, .none⟩)
      (fun _ => ()) (fun _ _ _ => ()) (fun lo _ => lo) (fun _ => ())
      (pure false) (fun _ _ => #[])
      (fun _ _ _ _ => .error (⟨.output, none⟩, "unreachable"))
      (pure 0) (pure 0) (fun _ => ()) (fun _ => ()) (fun _ => ())
      (fun _ => 0) (fun _ _ => []) (fun _ => .ref 0 0) (fun _ _ => ())
      cfg req = [.llmFailed ⟨.overflow, none⟩] := by
  dsimp only
  rw [callModelM_refused (line := overflowSay) (ev := .llmFailed ⟨.overflow, none⟩) (href := rfl)]
  rfl

example :
    let cfg : CallCfg := ⟨1000, 1000, false, "sys", none, "m", none, fun _ => 1⟩
    let req : LlmReq := ⟨[], false, 0, 0, false, false⟩
    callModelM (m := Id) (pure #["sys"])
      (pure ⟨[], 0, 0, 0, 0, .none⟩)
      (fun _ => ()) (fun _ _ _ => ()) (fun lo _ => lo) (fun _ => ())
      (pure true) (fun _ _ => #[])
      (fun _ _ _ _ => .error (⟨.output, none⟩, "unreachable"))
      (pure 0) (pure 0) (fun _ => ()) (fun _ => ()) (fun _ => ())
      (fun _ => 0) (fun _ _ => []) (fun _ => .ref 0 0) (fun _ _ => ())
      cfg req = [Off.callEvent] := by
  dsimp only
  rw [callModelM_off (href := rfl) (hdel := rfl)]
  rfl

/-- `storeCallsFromToolsM` on empty `native` returns `[]` without invoking `put`. -/
theorem storeCallsFromToolsM_nil {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (put : String → m Payload) (tools : Array T) (base : Nat) :
    storeCallsFromToolsM h put tools base #[] = pure [] := by
  simp [storeCallsFromToolsM, storeCallsWithM, storeCallsM_nil]

/-- `storeCallsFromToolsM` on a single native call delegates to `storeCallsM` with `h.toolName`
and `h.toolValid`. -/
theorem storeCallsFromToolsM_singleton {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (put : String → m Payload) (tools : Array T) (base : Nat)
    (c : Stored.Call) :
    storeCallsFromToolsM h put tools base #[c] =
      storeCallsM put (tools.toList.map h.toolName)
        (fun slot j => (tools[slot]?.map (fun t => h.toolValid t j)).getD false) base [c] := rfl

/-- `callModelWithHooksM` when `plan.refused = some (line, ev)` logs `line` and returns `[ev]`
without sleeping or calling `chatReplyW`. -/
theorem callModelWithHooksM_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (e : ModelCallEnv R T RC J) (req : LlmReq)
    (st : Array String) (sx : StatsSnap) (line : String) (ev : SEvent)
    (hst : h.getRef e.storeRef = pure st)
    (hsx : h.getStatsSnap = pure sx)
    (href : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = some (line, ev)) :
    callModelWithHooksM h e req = (do
      let plan := intake e.window sx.prevCtx sx.prevEpoch sx.breaks req
      h.log plan.say
      plan.warn.forM h.log
      h.setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      h.log line
      pure [ev]) := by
  unfold callModelWithHooksM
  rw [hst, hsx]
  exact callModelM_refused st sx h.log h.setIntakeStats h.rand (fun ms => h.sleep ms.toUInt32)
    h.offActive h.renderCtx _ h.monoNanosNow _ h.setPostCallStats h.noteRec h.applyReplyStats
    _ (storeCallsFromToolsM h h.putText e.tools) h.putText _
    ⟨e.window, e.ctxLimit, e.outcomes, e.sysText, e.cache, e.model, e.spend, h.weigh⟩ req
    line ev href

/-- `callModelWithHooksM` when `plan.refused = none`, `plan.delay = none`, and `h.offActive`
returns `true` logs `Off.offSay` and returns `[Off.callEvent]` without calling `chatReplyW`. -/
theorem callModelWithHooksM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (e : ModelCallEnv R T RC J) (req : LlmReq)
    (st : Array String) (sx : StatsSnap)
    (hst : h.getRef e.storeRef = pure st)
    (hsx : h.getStatsSnap = pure sx)
    (hoff : h.offActive = pure true)
    (href : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = none)
    (hdel : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).delay = none) :
    callModelWithHooksM h e req = (do
      let plan := intake e.window sx.prevCtx sx.prevEpoch sx.breaks req
      h.log plan.say
      plan.warn.forM h.log
      h.setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      h.log Off.offSay
      pure [Off.callEvent]) := by
  unfold callModelWithHooksM
  rw [hst, hsx, hoff]
  exact callModelM_off st sx h.log h.setIntakeStats h.rand (fun ms => h.sleep ms.toUInt32)
    h.renderCtx _ h.monoNanosNow _ h.setPostCallStats h.noteRec h.applyReplyStats
    _ (storeCallsFromToolsM h h.putText e.tools) h.putText _
    ⟨e.window, e.ctxLimit, e.outcomes, e.sysText, e.cache, e.model, e.spend, h.weigh⟩ req
    href hdel

/-! ## Non-vacuity witnesses for `ModelCallHooks` / `ModelCallEnv` -/

private def sampleStatsId : StatsSnap :=
  ⟨[], 0, 0, 0, 0, .none⟩

private def sampleHooksId : ModelCallHooks Id (fun α => α) String String Unit Unit where
  getRef := fun r => r
  modifyRef := fun _ _ => ()
  getStatsSnap := sampleStatsId
  setIntakeStats := fun _ _ _ => ()
  setPostCallStats := fun _ => ()
  applyReplyStats := fun _ => ()
  log := fun _ => ()
  rand := fun lo _ => lo
  sleep := fun _ => ()
  offActive := false
  renderCtx := fun _ _ => #[]
  monoNanosNow := 0
  nowTimestamp := Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 0
  toolName := fun t => t
  toolValid := fun _ _ => true
  chatReplyW := fun _ _ _ _ _ _ _ => .error "unreachable"
  chatBody := fun _ _ _ _ _ _ _ _ => ""
  classifyError := fun msg => (⟨.output, none⟩, msg)
  errToString := fun e => e
  noteRec := fun _ => ()
  putText := fun _ => .ref 0 0
  recordReasoning := fun _ _ _ _ => ()
  weigh := fun _ => 1

private def sampleEnvId (window ctxLimit : Nat) : ModelCallEnv (fun α => α) String Unit Unit where
  storeRef := #["sys"]
  callsRef := #[]
  tools := #["bash"]
  toolDecls := []
  model := "m"
  base := ""
  key := ""
  cp := none
  sysText := "sys"
  maxTokens := none
  httpMs := 1000
  reasoningOpt := none
  window := window
  ctxLimit := ctxLimit
  cache := none
  spend := none
  outcomes := false
  reasoningCfg := none
  journal := none

example : storeCallsFromToolsM (m := Id) sampleHooksId (fun _ => .ref 0 0) #["bash"] 10 #[] = [] := by
  rw [storeCallsFromToolsM_nil (m := Id)]
  rfl

example :
    let req : LlmReq := ⟨[Block.user 0 (.ref 1 20)], false, 0, 0, false, false⟩
    callModelWithHooksM (m := Id) sampleHooksId (sampleEnvId 10 10) req =
      [.llmFailed ⟨.overflow, none⟩] := by
  dsimp only
  rw [callModelWithHooksM_refused (m := Id) sampleHooksId (sampleEnvId 10 10) _ #["sys"] sampleStatsId
    overflowSay (.llmFailed ⟨.overflow, none⟩) rfl rfl rfl]
  rfl

example :
    let hooks := { sampleHooksId with offActive := true }
    let req : LlmReq := ⟨[], false, 0, 0, false, false⟩
    callModelWithHooksM (m := Id) hooks (sampleEnvId 1000 1000) req = [Off.callEvent] := by
  dsimp only
  rw [callModelWithHooksM_off (m := Id) { sampleHooksId with offActive := true } (sampleEnvId 1000 1000) _
    #["sys"] sampleStatsId rfl rfl rfl rfl rfl]
  rfl

/-! ## Hook-bundle assembly (`mkModelCallHooks`, `mkModelCallEnv`, `storeCallsH`, `callModelH`) -/

/-- Assemble `ModelCallHooks` from raw effect primitives and a mutable stats reference `statsRef : R S`,
handling `getStatsSnap`, `setIntakeStats`, `setPostCallStats`, `applyReplyStats`, and `chatReplyW`
error-catching in the spec. -/
def mkModelCallHooks {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {S T E RC J : Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (statsRef : R S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (log : String → m Unit)
    (rand : Nat → Nat → base Nat)
    (sleep : UInt32 → base Unit)
    (offActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (monoNanosNow : m Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (toolName : T → String)
    (toolValid : T → LeanJson.Compat.Json → Bool)
    (runCatch : ∀ {α : Type}, m α → base (Except E α))
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        m (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (errToString : E → String)
    (noteRec : CallNumbers.Rec → m Unit)
    (putText : String → m Payload)
    (recordReasoning : RC → J → Option String → Option Nat → m Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) :
    ModelCallHooks m R T E RC J where
  getRef := getRef
  modifyRef := modifyRef
  getStatsSnap := do pure (snapOf (← getRef statsRef))
  setIntakeStats := fun prevCtx prevEpoch breaks => modifyRef statsRef (setIntake prevCtx prevEpoch breaks)
  setPostCallStats := fun tEnd => modifyRef statsRef (setPostCall tEnd)
  applyReplyStats := fun act => modifyRef statsRef (applyReply act)
  log := log
  rand := fun lo hi => liftM (rand lo hi)
  sleep := fun ms => liftM (sleep ms)
  offActive := offActive
  renderCtx := renderCtx
  monoNanosNow := monoNanosNow
  nowTimestamp := nowTimestamp
  toolName := toolName
  toolValid := toolValid
  chatReplyW := fun cp baseKey key body timeoutMs agentInit kind =>
    liftM (runCatch (chatReplyW cp baseKey key body timeoutMs agentInit kind))
  chatBody := chatBody
  classifyError := classifyError
  errToString := errToString
  noteRec := noteRec
  putText := putText
  recordReasoning := recordReasoning
  weigh := weigh

/-- Assemble `ModelCallEnv` from per-run configuration and reference fields. -/
def mkModelCallEnv {R : Type → Type} {T RC J : Type}
    (storeRef : R (Array String))
    (callsRef : R (Array Stored.Call))
    (tools : Array T)
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (maxTokens : Option Nat)
    (httpMs : Nat)
    (reasoningOpt : Option String)
    (window ctxLimit : Nat)
    (cache : Option String)
    (spend : Option SpendRun.Settings)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J) :
    ModelCallEnv R T RC J where
  storeRef := storeRef
  callsRef := callsRef
  tools := tools
  toolDecls := toolDecls
  model := model
  base := base
  key := key
  cp := cp
  sysText := sysText
  maxTokens := maxTokens
  httpMs := httpMs
  reasoningOpt := reasoningOpt
  window := window
  ctxLimit := ctxLimit
  cache := cache
  spend := spend
  outcomes := outcomes
  reasoningCfg := reasoningCfg
  journal := journal

/-- Hook-bundled `storeCalls`: delegates to `storeCallsWithM`. -/
def storeCallsH {m : Type → Type} [Monad m] {T : Type}
    (toolName : T → String) (toolValid : T → LeanJson.Compat.Json → Bool)
    (put : String → m Payload) (tools : Array T)
    (base : Nat) (native : Array Stored.Call) : m (List ToolCall) :=
  storeCallsWithM toolName toolValid put tools base native

/-- Hook-bundled `callModel`: delegates to `callModelWithHooksM`. -/
def callModelH {m : Type → Type} [Monad m] {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (e : ModelCallEnv R T RC J) (req : LlmReq) :
    m (List SEvent) :=
  callModelWithHooksM h e req

/-! ### Theorems and non-vacuity witnesses for `mkModelCallHooks`, `mkModelCallEnv`, `storeCallsH`, `callModelH` -/

theorem mkModelCallHooks_getStatsSnap {m base : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT base m]
    {R : Type → Type} {S T E RC J : Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (statsRef : R S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (log : String → m Unit)
    (rand : Nat → Nat → base Nat)
    (sleep : UInt32 → base Unit)
    (offActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (monoNanosNow : m Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (toolName : T → String)
    (toolValid : T → LeanJson.Compat.Json → Bool)
    (runCatch : ∀ {α : Type}, m α → base (Except E α))
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        m (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (errToString : E → String)
    (noteRec : CallNumbers.Rec → m Unit)
    (putText : String → m Payload)
    (recordReasoning : RC → J → Option String → Option Nat → m Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat)
    (s : S) (hs : getRef statsRef = pure s) :
    (mkModelCallHooks (m := m) (base := base) getRef modifyRef statsRef snapOf setIntake setPostCall applyReply
      log rand sleep offActive renderCtx monoNanosNow nowTimestamp toolName toolValid
      runCatch chatReplyW chatBody classifyError errToString noteRec putText
      recordReasoning weigh).getStatsSnap = pure (snapOf s) := by
  simp [mkModelCallHooks, hs]

theorem mkModelCallHooks_setIntakeStats {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {S T E RC J : Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (statsRef : R S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (log : String → m Unit)
    (rand : Nat → Nat → base Nat)
    (sleep : UInt32 → base Unit)
    (offActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (monoNanosNow : m Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (toolName : T → String)
    (toolValid : T → LeanJson.Compat.Json → Bool)
    (runCatch : ∀ {α : Type}, m α → base (Except E α))
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        m (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (errToString : E → String)
    (noteRec : CallNumbers.Rec → m Unit)
    (putText : String → m Payload)
    (recordReasoning : RC → J → Option String → Option Nat → m Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat)
    (prevCtx : List Block) (prevEpoch breaks : Nat) :
    (mkModelCallHooks (m := m) (base := base) getRef modifyRef statsRef snapOf setIntake setPostCall applyReply
      log rand sleep offActive renderCtx monoNanosNow nowTimestamp toolName toolValid
      runCatch chatReplyW chatBody classifyError errToString noteRec putText
      recordReasoning weigh).setIntakeStats prevCtx prevEpoch breaks =
      modifyRef statsRef (setIntake prevCtx prevEpoch breaks) := rfl

theorem mkModelCallHooks_setPostCallStats {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {S T E RC J : Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (statsRef : R S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (log : String → m Unit)
    (rand : Nat → Nat → base Nat)
    (sleep : UInt32 → base Unit)
    (offActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (monoNanosNow : m Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (toolName : T → String)
    (toolValid : T → LeanJson.Compat.Json → Bool)
    (runCatch : ∀ {α : Type}, m α → base (Except E α))
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        m (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (errToString : E → String)
    (noteRec : CallNumbers.Rec → m Unit)
    (putText : String → m Payload)
    (recordReasoning : RC → J → Option String → Option Nat → m Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat)
    (tEnd : Nat) :
    (mkModelCallHooks (m := m) (base := base) getRef modifyRef statsRef snapOf setIntake setPostCall applyReply
      log rand sleep offActive renderCtx monoNanosNow nowTimestamp toolName toolValid
      runCatch chatReplyW chatBody classifyError errToString noteRec putText
      recordReasoning weigh).setPostCallStats tEnd =
      modifyRef statsRef (setPostCall tEnd) := rfl

theorem mkModelCallHooks_applyReplyStats {m base : Type → Type} [Monad m] [MonadLiftT base m]
    {R : Type → Type} {S T E RC J : Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (modifyRef : ∀ {α : Type}, R α → (α → α) → m Unit)
    (statsRef : R S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (log : String → m Unit)
    (rand : Nat → Nat → base Nat)
    (sleep : UInt32 → base Unit)
    (offActive : m Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (monoNanosNow : m Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (toolName : T → String)
    (toolValid : T → LeanJson.Compat.Json → Bool)
    (runCatch : ∀ {α : Type}, m α → base (Except E α))
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        m (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (errToString : E → String)
    (noteRec : CallNumbers.Rec → m Unit)
    (putText : String → m Payload)
    (recordReasoning : RC → J → Option String → Option Nat → m Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat)
    (act : ReplyAction) :
    (mkModelCallHooks (m := m) (base := base) getRef modifyRef statsRef snapOf setIntake setPostCall applyReply
      log rand sleep offActive renderCtx monoNanosNow nowTimestamp toolName toolValid
      runCatch chatReplyW chatBody classifyError errToString noteRec putText
      recordReasoning weigh).applyReplyStats act =
      modifyRef statsRef (applyReply act) := rfl

theorem mkModelCallEnv_window {R : Type → Type} {T RC J : Type}
    (storeRef : R (Array String)) (callsRef : R (Array Stored.Call))
    (tools : Array T) (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String) (cp : Option String) (sysText : String)
    (maxTokens : Option Nat) (httpMs : Nat) (reasoningOpt : Option String)
    (window ctxLimit : Nat) (cache : Option String) (spend : Option SpendRun.Settings)
    (outcomes : Bool) (reasoningCfg : Option RC) (journal : Option J) :
    (mkModelCallEnv storeRef callsRef tools toolDecls model base key cp sysText maxTokens httpMs
      reasoningOpt window ctxLimit cache spend outcomes reasoningCfg journal).window = window := rfl

theorem storeCallsH_nil {m : Type → Type} [Monad m] [LawfulMonad m] {T : Type}
    (toolName : T → String) (toolValid : T → LeanJson.Compat.Json → Bool)
    (put : String → m Payload) (tools : Array T) (base : Nat) :
    storeCallsH toolName toolValid put tools base #[] = pure [] := by
  simp [storeCallsH, storeCallsWithM, storeCallsM_nil]

theorem storeCallsH_singleton {m : Type → Type} [Monad m] [LawfulMonad m] {T : Type}
    (toolName : T → String) (toolValid : T → LeanJson.Compat.Json → Bool)
    (put : String → m Payload) (tools : Array T) (base : Nat) (c : Stored.Call) :
    storeCallsH toolName toolValid put tools base #[c] =
      storeCallsM put (tools.toList.map toolName)
        (fun slot j => (tools[slot]?.map (fun t => toolValid t j)).getD false) base [c] := rfl

theorem callModelH_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (e : ModelCallEnv R T RC J) (req : LlmReq)
    (st : Array String) (sx : StatsSnap) (line : String) (ev : SEvent)
    (hst : h.getRef e.storeRef = pure st)
    (hsx : h.getStatsSnap = pure sx)
    (href : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = some (line, ev)) :
    callModelH h e req = (do
      let plan := intake e.window sx.prevCtx sx.prevEpoch sx.breaks req
      h.log plan.say
      plan.warn.forM h.log
      h.setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      h.log line
      pure [ev]) :=
  callModelWithHooksM_refused h e req st sx line ev hst hsx href

theorem callModelH_off {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type → Type} {T E RC J : Type}
    (h : ModelCallHooks m R T E RC J) (e : ModelCallEnv R T RC J) (req : LlmReq)
    (st : Array String) (sx : StatsSnap)
    (hst : h.getRef e.storeRef = pure st)
    (hsx : h.getStatsSnap = pure sx)
    (hoff : h.offActive = pure true)
    (href : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = none)
    (hdel : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).delay = none) :
    callModelH h e req = (do
      let plan := intake e.window sx.prevCtx sx.prevEpoch sx.breaks req
      h.log plan.say
      plan.warn.forM h.log
      h.setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      h.log Off.offSay
      pure [Off.callEvent]) :=
  callModelWithHooksM_off h e req st sx hst hsx hoff href hdel

private def sampleMkHooksId (off : Bool) : ModelCallHooks Id (fun α => α) String String Unit Unit :=
  mkModelCallHooks (m := Id) (base := Id)
    (fun r => r) (fun _ _ => ()) sampleStatsId (fun s => s)
    (fun _ _ _ s => s) (fun _ s => s) (fun _ s => s)
    (fun _ => ()) (fun lo _ => lo) (fun _ => ()) off
    (fun _ _ => #[]) 0 (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 0)
    (fun t => t) (fun _ _ => true)
    (fun x => Except.ok x) (fun _ _ _ _ _ _ _ => .error "unreachable")
    (fun _ _ _ _ _ _ _ _ => "") (fun msg => (⟨.output, none⟩, msg)) (fun e => e)
    (fun _ => ()) (fun _ => .ref 0 0) (fun _ _ _ _ => ()) (fun _ => 1)

private def sampleMkEnvId (window ctxLimit : Nat) : ModelCallEnv (fun α => α) String Unit Unit :=
  mkModelCallEnv #["sys"] #[] #["bash"] [] "m" "" "" none "sys" none 1000 none
    window ctxLimit none none false none none

example : storeCallsH (m := Id) (fun t => t) (fun _ _ => true) (fun _ => .ref 0 0) #["bash"] 10 #[] = [] := by
  rw [storeCallsH_nil (m := Id)]
  rfl

example :
    let req : LlmReq := ⟨[Block.user 0 (.ref 1 20)], false, 0, 0, false, false⟩
    callModelH (m := Id) (sampleMkHooksId false) (sampleMkEnvId 10 10) req =
      [.llmFailed ⟨.overflow, none⟩] := by
  dsimp only
  rw [callModelH_refused (m := Id) (sampleMkHooksId false) (sampleMkEnvId 10 10) _ #["sys"] sampleStatsId
    overflowSay (.llmFailed ⟨.overflow, none⟩) rfl rfl rfl]
  rfl

example :
    let req : LlmReq := ⟨[], false, 0, 0, false, false⟩
    callModelH (m := Id) (sampleMkHooksId true) (sampleMkEnvId 1000 1000) req = [Off.callEvent] := by
  dsimp only
  rw [callModelH_off (m := Id) (sampleMkHooksId true) (sampleMkEnvId 1000 1000) _
    #["sys"] sampleStatsId rfl rfl rfl rfl rfl]
  rfl

/-! ### `IO` hook-bundle assembly and wrappers (`ioModelCallHooks`, `ioModelCallEnv`, `ioStoreCalls`, `ioCallModel`) -/

/-- Concrete `IO` binding of `ModelCallHooks` over `IO.Ref`, `IO.eprintln`, `IO.rand`, `IO.sleep`,
`IO.monoNanosNow`, `Std.Time.Timestamp.now`, `EIO.toBaseIO`, `toString`, and
`ToolPorts.ToolPortM.name`/`ToolPorts.ToolPortM.valid`. -/
def ioModelCallHooks {S RC J : Type}
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (offActive : IO Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) :
    ModelCallHooks IO IO.Ref (ToolPorts.ToolPortM IO) IO.Error RC J :=
  mkModelCallHooks
    ST.Ref.get
    ST.Ref.modify
    statsRef
    snapOf
    setIntake
    setPostCall
    applyReply
    IO.eprintln
    IO.rand
    IO.sleep
    offActive
    renderCtx
    IO.monoNanosNow
    Std.Time.Timestamp.now
    ToolPorts.ToolPortM.name
    ToolPorts.ToolPortM.valid
    EIO.toBaseIO
    chatReplyW
    chatBody
    classifyError
    toString
    noteRec
    putText
    recordReasoning
    weigh

/-- Concrete `IO` assembly of `ModelCallEnv` for `ToolPorts.ToolPortM IO`. -/
def ioModelCallEnv {RC J : Type}
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (maxTokens : Option Nat)
    (httpMs : Nat)
    (reasoningOpt : Option String)
    (window ctxLimit : Nat)
    (cache : Option String)
    (spend : Option SpendRun.Settings)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J) :
    ModelCallEnv IO.Ref (ToolPorts.ToolPortM IO) RC J :=
  mkModelCallEnv
    storeRef callsRef tools toolDecls model base key cp sysText maxTokens httpMs reasoningOpt
    window ctxLimit cache spend outcomes reasoningCfg journal

/-- `IO` `storeCalls` wrapper over `ToolPorts.ToolPortM IO`. -/
def ioStoreCalls
    (put : String → IO Payload) (tools : Array (ToolPorts.ToolPortM IO))
    (base : Nat) (native : Array Stored.Call) : IO (List ToolCall) :=
  storeCallsH ToolPorts.ToolPortM.name ToolPorts.ToolPortM.valid put tools base native

/-- `IO` `callModel` wrapper over `ModelCallHooks` and `ModelCallEnv`. -/
def ioCallModel {RC J : Type}
    (h : ModelCallHooks IO IO.Ref (ToolPorts.ToolPortM IO) IO.Error RC J)
    (e : ModelCallEnv IO.Ref (ToolPorts.ToolPortM IO) RC J)
    (req : LlmReq) : IO (List SEvent) :=
  callModelH h e req

/-! ### Theorems and non-vacuity witnesses for `ioModelCallHooks`, `ioModelCallEnv`, `ioStoreCalls`, `ioCallModel` -/

theorem ioModelCallHooks_fields {S RC J : Type}
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (offActive : IO Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) :
    let h := ioModelCallHooks statsRef snapOf setIntake setPostCall applyReply offActive renderCtx
      chatReplyW chatBody classifyError noteRec putText recordReasoning weigh
    h.offActive = offActive ∧
      h.toolName = ToolPorts.ToolPortM.name ∧
      h.toolValid = ToolPorts.ToolPortM.valid ∧
      h.classifyError = classifyError :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ioModelCallHooks_setIntakeStats {S RC J : Type}
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (offActive : IO Bool)
    (renderCtx : Array String → List Block → Array Stored.Msg)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (chatBody :
      String → Option Nat → Array Stored.Msg → List VbmLlm.OpenAI.Tool → Bool → Bool →
        Option String → Option Nat → String)
    (classifyError : String → ProviderFailure × String)
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (weigh : Option VbmLlm.OpenAI.Usage → Nat)
    (prevCtx : List Block) (prevEpoch breaks : Nat) :
    (ioModelCallHooks statsRef snapOf setIntake setPostCall applyReply offActive renderCtx
      chatReplyW chatBody classifyError noteRec putText recordReasoning weigh).setIntakeStats prevCtx prevEpoch breaks =
      ST.Ref.modify statsRef (setIntake prevCtx prevEpoch breaks) := rfl

theorem ioModelCallEnv_window {RC J : Type}
    (storeRef : IO.Ref (Array String)) (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO)) (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String) (cp : Option String) (sysText : String)
    (maxTokens : Option Nat) (httpMs : Nat) (reasoningOpt : Option String)
    (window ctxLimit : Nat) (cache : Option String) (spend : Option SpendRun.Settings)
    (outcomes : Bool) (reasoningCfg : Option RC) (journal : Option J) :
    (ioModelCallEnv storeRef callsRef tools toolDecls model base key cp sysText maxTokens httpMs
      reasoningOpt window ctxLimit cache spend outcomes reasoningCfg journal).window = window := rfl

theorem ioStoreCalls_eq
    (put : String → IO Payload) (tools : Array (ToolPorts.ToolPortM IO))
    (base : Nat) (native : Array Stored.Call) :
    ioStoreCalls put tools base native =
      storeCallsH ToolPorts.ToolPortM.name ToolPorts.ToolPortM.valid put tools base native := rfl

theorem ioStoreCalls_nil
    [LawfulMonad IO]
    (put : String → IO Payload) (tools : Array (ToolPorts.ToolPortM IO)) (base : Nat) :
    ioStoreCalls put tools base #[] = pure [] :=
  storeCallsH_nil ToolPorts.ToolPortM.name ToolPorts.ToolPortM.valid put tools base

theorem ioCallModel_eq {RC J : Type}
    (h : ModelCallHooks IO IO.Ref (ToolPorts.ToolPortM IO) IO.Error RC J)
    (e : ModelCallEnv IO.Ref (ToolPorts.ToolPortM IO) RC J)
    (req : LlmReq) :
    ioCallModel h e req = callModelH h e req := rfl

theorem ioCallModel_refused {RC J : Type} [LawfulMonad IO]
    (h : ModelCallHooks IO IO.Ref (ToolPorts.ToolPortM IO) IO.Error RC J)
    (e : ModelCallEnv IO.Ref (ToolPorts.ToolPortM IO) RC J) (req : LlmReq)
    (st : Array String) (sx : StatsSnap) (line : String) (ev : SEvent)
    (hst : h.getRef e.storeRef = pure st)
    (hsx : h.getStatsSnap = pure sx)
    (href : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = some (line, ev)) :
    ioCallModel h e req = (do
      let plan := intake e.window sx.prevCtx sx.prevEpoch sx.breaks req
      h.log plan.say
      plan.warn.forM h.log
      h.setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      h.log line
      pure [ev]) :=
  callModelH_refused h e req st sx line ev hst hsx href

theorem ioCallModel_off {RC J : Type} [LawfulMonad IO]
    (h : ModelCallHooks IO IO.Ref (ToolPorts.ToolPortM IO) IO.Error RC J)
    (e : ModelCallEnv IO.Ref (ToolPorts.ToolPortM IO) RC J) (req : LlmReq)
    (st : Array String) (sx : StatsSnap)
    (hst : h.getRef e.storeRef = pure st)
    (hsx : h.getStatsSnap = pure sx)
    (hoff : h.offActive = pure true)
    (href : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).refused = none)
    (hdel : (intake e.window sx.prevCtx sx.prevEpoch sx.breaks req).delay = none) :
    ioCallModel h e req = (do
      let plan := intake e.window sx.prevCtx sx.prevEpoch sx.breaks req
      h.log plan.say
      plan.warn.forM h.log
      h.setIntakeStats plan.prevCtx plan.prevEpoch plan.breaks
      h.log Off.offSay
      pure [Off.callEvent]) :=
  callModelH_off h e req st sx hst hsx hoff href hdel

example (statsRef : IO.Ref StatsSnap) :
    let h := ioModelCallHooks (RC := Unit) (J := Unit) statsRef id
      (fun _ _ _ s => s) (fun _ s => s) (fun _ s => s) (pure false)
      (fun _ _ => #[]) (fun _ _ _ _ _ _ _ => pure (.error "unreachable"))
      (fun _ _ _ _ _ _ _ _ => "") (fun msg => (⟨.output, none⟩, msg))
      (fun _ => pure ()) (fun _ => pure (.ref 0 0)) (fun _ _ _ _ => pure ()) (fun _ => 1)
    h.toolName = ToolPorts.ToolPortM.name ∧
      h.toolValid = ToolPorts.ToolPortM.valid :=
  ⟨rfl, rfl⟩

example (storeRef : IO.Ref (Array String)) (callsRef : IO.Ref (Array Stored.Call)) :
    (ioModelCallEnv (RC := Unit) (J := Unit) storeRef callsRef #[] [] "m" "" "" none "sys"
      none 1000 none 10 10 none none false none none).window = 10 := rfl


/-! ### `IO` limits-bundled wrapper (`ioRenderCtx`, `ioCallModelOfLimits`) -/

/-- Render context blocks into provider messages using out-of-line stored strings. -/
def ioRenderCtx (st : Array String) (bs : List Block) : Array Stored.Msg :=
  (Stored.render (fun h => st[h]!) bs).toArray

/-- `IO` `callModel` wrapper that assembles `ioModelCallHooks` and `ioModelCallEnv` from
`RunLimits.Limits`, `ioRenderCtx`, `WireRequest.body`, `WireError.classify`, and `NativeTools.weigh`. -/
def ioCallModelOfLimits {S RC J : Type}
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (offActive : IO Bool)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq)
    (modalities : Option (List String) := none)
    (resolveMedia : Media.ImageRef → Option String := fun _ => none) : IO (List SEvent) :=
  ioCallModel
    (ioModelCallHooks statsRef snapOf setIntake setPostCall applyReply offActive
      ioRenderCtx chatReplyW
      (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
        WireRequest.body model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt modalities resolveMedia)
      WireError.classify noteRec putText
      recordReasoning (NativeTools.weigh lim))
    (ioModelCallEnv storeRef callsRef tools toolDecls model base key cp sysText
      lim.maxTokens lim.httpMs lim.reasoning lim.window (RunLimits.Limits.ctxLimit lim)
      lim.cache lim.spend outcomes reasoningCfg journal)
    req

theorem ioRenderCtx_eq (st : Array String) (bs : List Block) :
    ioRenderCtx st bs = (Stored.render (fun h => st[h]!) bs).toArray := rfl

theorem ioRenderCtx_nil (st : Array String) :
    ioRenderCtx st [] = #[] := by
  simp [ioRenderCtx, Stored.render]

theorem ioCallModelOfLimits_eq {S RC J : Type}
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (offActive : IO Bool)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq) :
    ioCallModelOfLimits statsRef snapOf setIntake setPostCall applyReply offActive chatReplyW
      noteRec putText recordReasoning storeRef callsRef tools toolDecls model base key cp sysText
      lim outcomes reasoningCfg journal req =
      ioCallModel
        (ioModelCallHooks statsRef snapOf setIntake setPostCall applyReply offActive
          ioRenderCtx chatReplyW
          (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
            WireRequest.body model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt)
          WireError.classify noteRec putText
          recordReasoning (NativeTools.weigh lim))
        (ioModelCallEnv storeRef callsRef tools toolDecls model base key cp sysText
          lim.maxTokens lim.httpMs lim.reasoning lim.window (RunLimits.Limits.ctxLimit lim)
          lim.cache lim.spend outcomes reasoningCfg journal)
        req := rfl

theorem ioCallModelOfLimits_refused {S RC J : Type} [LawfulMonad IO]
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (offActive : IO Bool)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq)
    (st : Array String) (s : S) (line : String) (ev : SEvent)
    (hst : (storeRef.get : IO (Array String)) = pure st)
    (hs : (statsRef.get : IO S) = pure s)
    (href : (intake lim.window (snapOf s).prevCtx (snapOf s).prevEpoch (snapOf s).breaks req).refused =
      some (line, ev)) :
    ioCallModelOfLimits statsRef snapOf setIntake setPostCall applyReply offActive chatReplyW
      noteRec putText recordReasoning storeRef callsRef tools toolDecls model base key cp sysText
      lim outcomes reasoningCfg journal req = (do
      let plan := intake lim.window (snapOf s).prevCtx (snapOf s).prevEpoch (snapOf s).breaks req
      IO.eprintln plan.say
      plan.warn.forM IO.eprintln
      ST.Ref.modify statsRef (setIntake plan.prevCtx plan.prevEpoch plan.breaks)
      IO.eprintln line
      pure [ev]) := by
  let h := ioModelCallHooks statsRef snapOf setIntake setPostCall applyReply offActive
    ioRenderCtx chatReplyW
    (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
      WireRequest.body model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt)
    WireError.classify noteRec putText
    recordReasoning (NativeTools.weigh lim)
  have hsx : h.getStatsSnap = pure (snapOf s) := by
    simp [h, ioModelCallHooks, mkModelCallHooks, hs]
  exact ioCallModel_refused h _ req st (snapOf s) line ev hst hsx href

theorem ioCallModelOfLimits_off {S RC J : Type} [LawfulMonad IO]
    (statsRef : IO.Ref S)
    (snapOf : S → StatsSnap)
    (setIntake : List Block → Nat → Nat → S → S)
    (setPostCall : Nat → S → S)
    (applyReply : ReplyAction → S → S)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq)
    (st : Array String) (s : S)
    (hst : (storeRef.get : IO (Array String)) = pure st)
    (hs : (statsRef.get : IO S) = pure s)
    (href : (intake lim.window (snapOf s).prevCtx (snapOf s).prevEpoch (snapOf s).breaks req).refused = none)
    (hdel : (intake lim.window (snapOf s).prevCtx (snapOf s).prevEpoch (snapOf s).breaks req).delay = none) :
    ioCallModelOfLimits statsRef snapOf setIntake setPostCall applyReply (pure true) chatReplyW
      noteRec putText recordReasoning storeRef callsRef tools toolDecls model base key cp sysText
      lim outcomes reasoningCfg journal req = (do
      let plan := intake lim.window (snapOf s).prevCtx (snapOf s).prevEpoch (snapOf s).breaks req
      IO.eprintln plan.say
      plan.warn.forM IO.eprintln
      ST.Ref.modify statsRef (setIntake plan.prevCtx plan.prevEpoch plan.breaks)
      IO.eprintln Off.offSay
      pure [Off.callEvent]) := by
  let h := ioModelCallHooks statsRef snapOf setIntake setPostCall applyReply (pure true)
    ioRenderCtx chatReplyW
    (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
      WireRequest.body model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt)
    WireError.classify noteRec putText
    recordReasoning (NativeTools.weigh lim)
  have hsx : h.getStatsSnap = pure (snapOf s) := by
    simp [h, ioModelCallHooks, mkModelCallHooks, hs]
  exact ioCallModel_off h _ req st (snapOf s) hst hsx rfl href hdel

example : ioRenderCtx #["sys"] [] = #[] := ioRenderCtx_nil #["sys"]

example (statsRef : IO.Ref StatsSnap) (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call)) (lim : RunLimits.Limits) :
    ioCallModelOfLimits (RC := Unit) (J := Unit) statsRef id
      (fun _ _ _ s => s) (fun _ s => s) (fun _ s => s) (pure false)
      (fun _ _ _ _ _ _ _ => pure (.error "unreachable"))
      (fun _ => pure ()) (fun _ => pure (.ref 0 0)) (fun _ _ _ _ => pure ())
      storeRef callsRef #[] [] "m" "" "" none "sys" lim false none none
      ⟨[], false, 0, 0, false, false⟩ =
      ioCallModel
        (ioModelCallHooks (RC := Unit) (J := Unit) statsRef id (fun _ _ _ s => s) (fun _ s => s) (fun _ s => s)
          (pure false) ioRenderCtx (fun _ _ _ _ _ _ _ => pure (.error "unreachable"))
          (fun model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt =>
            WireRequest.body model maxTokens msgs toolDecls toolsOff stream reasoningOpt cacheAt)
          WireError.classify (fun _ => pure ())
          (fun _ => pure (.ref 0 0)) (fun _ _ _ _ => pure ()) (NativeTools.weigh lim))
        (ioModelCallEnv (RC := Unit) (J := Unit) storeRef callsRef #[] [] "m" "" "" none "sys"
          lim.maxTokens lim.httpMs lim.reasoning lim.window (RunLimits.Limits.ctxLimit lim)
          lim.cache lim.spend false none none)
        ⟨[], false, 0, 0, false, false⟩ :=
  rfl

/-! ### `Stats` projection/update adapter (`StatsAdapter`, `ioCallModelWithStats`) -/

/-- Projection and update adapter for a caller-owned stats record `S`, bundling the field
accessors/updaters needed to project `StatsSnap` and apply intake, post-call, and reply updates
in `LungSpec.ModelCallPlan` without exposing inline stats lambdas in `impl/`. -/
structure StatsAdapter (S : Type) where
  prevCtx : S → List Block
  prevEpoch : S → Nat
  breaks : S → Nat
  lastEnd : S → Nat
  gateMs : S → Nat
  tools : S → CallNumbers.Tools
  drift : S → Nat
  calls : S → Nat
  prompt : S → Nat
  cached : S → Nat
  setIntake : S → List Block → Nat → Nat → S
  setPostCall : S → Nat → CallNumbers.Tools → Nat → S
  applyReply :
    S → Option VbmLlm.OpenAI.Usage → Option VbmLlm.Amount → Nat → Nat → Nat → Nat → S

/-- Project a `StatsSnap` from `S` using `StatsAdapter`. -/
def StatsAdapter.snapOf {S : Type} (sa : StatsAdapter S) (s : S) : StatsSnap :=
  ⟨sa.prevCtx s, sa.prevEpoch s, sa.breaks s, sa.lastEnd s, sa.gateMs s, sa.tools s⟩

/-- Apply intake context/epoch/break updates to `S` using `StatsAdapter`. -/
def StatsAdapter.intakeUpdate {S : Type} (sa : StatsAdapter S)
    (prevCtx : List Block) (prevEpoch breaks : Nat) (s : S) : S :=
  sa.setIntake s prevCtx prevEpoch breaks

/-- Apply post-call timing/tools/gateMs reset to `S` using `StatsAdapter`. -/
def StatsAdapter.postCallUpdate {S : Type} (sa : StatsAdapter S) (tEnd : Nat) (s : S) : S :=
  sa.setPostCall s tEnd .none 0

/-- Apply reply usage, reported cost, and accumulated drift/calls/prompt/cached deltas to `S`
using `StatsAdapter`. -/
def StatsAdapter.replyUpdate {S : Type} (sa : StatsAdapter S) (act : ReplyAction) (s : S) : S :=
  sa.applyReply s act.lastUsage act.lastReported
    (sa.drift s + act.driftDelta)
    (sa.calls s + act.callsDelta)
    (sa.prompt s + act.promptDelta)
    (sa.cached s + act.cachedDelta)

/-- `IO` `callModel` wrapper parameterized by `StatsAdapter S`, delegating to `ioCallModelOfLimits`. -/
def ioCallModelWithStats {S RC J : Type}
    (sa : StatsAdapter S)
    (statsRef : IO.Ref S)
    (offActive : IO Bool)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq) (modalities : Option (List String) := none) (resolveMedia : Media.ImageRef → Option String := fun _ => none) : IO (List SEvent) :=
  ioCallModelOfLimits
    statsRef
    sa.snapOf
    sa.intakeUpdate
    sa.postCallUpdate
    sa.replyUpdate
    offActive
    chatReplyW
    noteRec
    putText
    recordReasoning
    storeRef
    callsRef
    tools
    toolDecls
    model
    base
    key
    cp
    sysText
    lim
    outcomes
    reasoningCfg
    journal
    req modalities resolveMedia

theorem StatsAdapter.snapOf_eq {S : Type} (sa : StatsAdapter S) (s : S) :
    sa.snapOf s =
      ⟨sa.prevCtx s, sa.prevEpoch s, sa.breaks s, sa.lastEnd s, sa.gateMs s, sa.tools s⟩ := rfl

theorem StatsAdapter.intakeUpdate_eq {S : Type} (sa : StatsAdapter S)
    (prevCtx : List Block) (prevEpoch breaks : Nat) (s : S) :
    sa.intakeUpdate prevCtx prevEpoch breaks s = sa.setIntake s prevCtx prevEpoch breaks := rfl

theorem StatsAdapter.postCallUpdate_eq {S : Type} (sa : StatsAdapter S) (tEnd : Nat) (s : S) :
    sa.postCallUpdate tEnd s = sa.setPostCall s tEnd .none 0 := rfl

theorem StatsAdapter.replyUpdate_eq {S : Type} (sa : StatsAdapter S) (act : ReplyAction) (s : S) :
    sa.replyUpdate act s =
      sa.applyReply s act.lastUsage act.lastReported
        (sa.drift s + act.driftDelta)
        (sa.calls s + act.callsDelta)
        (sa.prompt s + act.promptDelta)
        (sa.cached s + act.cachedDelta) := rfl

theorem ioCallModelWithStats_eq {S RC J : Type}
    (sa : StatsAdapter S)
    (statsRef : IO.Ref S)
    (offActive : IO Bool)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq) :
    ioCallModelWithStats sa statsRef offActive chatReplyW noteRec putText recordReasoning
      storeRef callsRef tools toolDecls model base key cp sysText lim outcomes reasoningCfg journal req =
      ioCallModelOfLimits statsRef sa.snapOf sa.intakeUpdate sa.postCallUpdate sa.replyUpdate
        offActive chatReplyW noteRec putText recordReasoning storeRef callsRef tools toolDecls
        model base key cp sysText lim outcomes reasoningCfg journal req := rfl

theorem ioCallModelWithStats_refused {S RC J : Type} [LawfulMonad IO]
    (sa : StatsAdapter S)
    (statsRef : IO.Ref S)
    (offActive : IO Bool)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq)
    (st : Array String) (s : S) (line : String) (ev : SEvent)
    (hst : (storeRef.get : IO (Array String)) = pure st)
    (hs : (statsRef.get : IO S) = pure s)
    (href : (intake lim.window (sa.prevCtx s) (sa.prevEpoch s) (sa.breaks s) req).refused =
      some (line, ev)) :
    ioCallModelWithStats sa statsRef offActive chatReplyW noteRec putText recordReasoning
      storeRef callsRef tools toolDecls model base key cp sysText lim outcomes reasoningCfg journal req = (do
      let plan := intake lim.window (sa.prevCtx s) (sa.prevEpoch s) (sa.breaks s) req
      IO.eprintln plan.say
      plan.warn.forM IO.eprintln
      ST.Ref.modify statsRef (sa.intakeUpdate plan.prevCtx plan.prevEpoch plan.breaks)
      IO.eprintln line
      pure [ev]) :=
  ioCallModelOfLimits_refused statsRef sa.snapOf sa.intakeUpdate sa.postCallUpdate sa.replyUpdate
    offActive chatReplyW noteRec putText recordReasoning storeRef callsRef tools toolDecls
    model base key cp sysText lim outcomes reasoningCfg journal req st s line ev hst hs href

theorem ioCallModelWithStats_off {S RC J : Type} [LawfulMonad IO]
    (sa : StatsAdapter S)
    (statsRef : IO.Ref S)
    (chatReplyW :
      Option String → String → String → String → UInt32 → Bool → CallProgress.Kind →
        IO (Except String WireReply.Reply))
    (noteRec : CallNumbers.Rec → IO Unit)
    (putText : String → IO Payload)
    (recordReasoning : RC → J → Option String → Option Nat → IO Unit)
    (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call))
    (tools : Array (ToolPorts.ToolPortM IO))
    (toolDecls : List VbmLlm.OpenAI.Tool)
    (model base key : String)
    (cp : Option String)
    (sysText : String)
    (lim : RunLimits.Limits)
    (outcomes : Bool)
    (reasoningCfg : Option RC)
    (journal : Option J)
    (req : LlmReq)
    (st : Array String) (s : S)
    (hst : (storeRef.get : IO (Array String)) = pure st)
    (hs : (statsRef.get : IO S) = pure s)
    (href : (intake lim.window (sa.prevCtx s) (sa.prevEpoch s) (sa.breaks s) req).refused = none)
    (hdel : (intake lim.window (sa.prevCtx s) (sa.prevEpoch s) (sa.breaks s) req).delay = none) :
    ioCallModelWithStats sa statsRef (pure true) chatReplyW noteRec putText recordReasoning
      storeRef callsRef tools toolDecls model base key cp sysText lim outcomes reasoningCfg journal req = (do
      let plan := intake lim.window (sa.prevCtx s) (sa.prevEpoch s) (sa.breaks s) req
      IO.eprintln plan.say
      plan.warn.forM IO.eprintln
      ST.Ref.modify statsRef (sa.intakeUpdate plan.prevCtx plan.prevEpoch plan.breaks)
      IO.eprintln Off.offSay
      pure [Off.callEvent]) :=
  ioCallModelOfLimits_off statsRef sa.snapOf sa.intakeUpdate sa.postCallUpdate sa.replyUpdate
    chatReplyW noteRec putText recordReasoning storeRef callsRef tools toolDecls
    model base key cp sysText lim outcomes reasoningCfg journal req st s hst hs href hdel

private structure SampleStats where
  prevCtx : List Block := []
  prevEpoch : Nat := 0
  breaks : Nat := 0
  lastEnd : Nat := 0
  gateMs : Nat := 0
  tools : CallNumbers.Tools := .none
  drift : Nat := 0
  calls : Nat := 0
  prompt : Nat := 0
  cached : Nat := 0
  lastUsage : Option VbmLlm.OpenAI.Usage := none
  lastReported : Option VbmLlm.Amount := none
  deriving DecidableEq, Inhabited

private def sampleStatsAdapter : StatsAdapter SampleStats where
  prevCtx := SampleStats.prevCtx
  prevEpoch := SampleStats.prevEpoch
  breaks := SampleStats.breaks
  lastEnd := SampleStats.lastEnd
  gateMs := SampleStats.gateMs
  tools := SampleStats.tools
  drift := SampleStats.drift
  calls := SampleStats.calls
  prompt := SampleStats.prompt
  cached := SampleStats.cached
  setIntake := fun s prevCtx prevEpoch breaks =>
    { s with prevCtx := prevCtx, prevEpoch := prevEpoch, breaks := breaks }
  setPostCall := fun s tEnd tools gateMs =>
    { s with lastEnd := tEnd, tools := tools, gateMs := gateMs }
  applyReply := fun s lastUsage lastReported drift calls prompt cached =>
    { s with
      lastUsage := lastUsage
      lastReported := lastReported
      drift := drift
      calls := calls
      prompt := prompt
      cached := cached }

private def sampleReplyAct : ReplyAction :=
  ⟨.gate 0, none, none, 1, 2, 10, 4, [], false, #[], "", none, none, none, 1⟩

example :
    sampleStatsAdapter.snapOf { (default : SampleStats) with breaks := 3, gateMs := 7 } =
      ⟨[], 0, 3, 0, 7, .none⟩ := rfl

example :
    (sampleStatsAdapter.intakeUpdate [Block.user 0 (.ref 1 2)] 2 5 {}).breaks = 5 := rfl

example :
    (sampleStatsAdapter.postCallUpdate 99 { (default : SampleStats) with gateMs := 12, tools := .none }).lastEnd = 99 :=
  rfl

example :
    let s1 := sampleStatsAdapter.replyUpdate sampleReplyAct { (default : SampleStats) with drift := 2, calls := 3, prompt := 5, cached := 1 }
    s1.drift = 3 ∧ s1.calls = 5 ∧ s1.prompt = 15 ∧ s1.cached = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

example (statsRef : IO.Ref SampleStats) (storeRef : IO.Ref (Array String))
    (callsRef : IO.Ref (Array Stored.Call)) (lim : RunLimits.Limits) :
    ioCallModelWithStats (RC := Unit) (J := Unit) sampleStatsAdapter statsRef (pure false)
      (fun _ _ _ _ _ _ _ => pure (.error "unreachable"))
      (fun _ => pure ()) (fun _ => pure (.ref 0 0)) (fun _ _ _ _ => pure ())
      storeRef callsRef #[] [] "m" "" "" none "sys" lim false none none
      ⟨[], false, 0, 0, false, false⟩ =
      ioCallModelOfLimits (RC := Unit) (J := Unit) statsRef sampleStatsAdapter.snapOf sampleStatsAdapter.intakeUpdate
        sampleStatsAdapter.postCallUpdate sampleStatsAdapter.replyUpdate (pure false)
        (fun _ _ _ _ _ _ _ => pure (.error "unreachable"))
        (fun _ => pure ()) (fun _ => pure (.ref 0 0)) (fun _ _ _ _ => pure ())
        storeRef callsRef #[] [] "m" "" "" none "sys" lim false none none
        ⟨[], false, 0, 0, false, false⟩ :=
  rfl

end LungSpec.ModelCallPlan
