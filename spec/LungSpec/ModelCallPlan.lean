import LungSpec.Reply
import LungSpec.Off
import LungSpec.CacheMark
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

end LungSpec.ModelCallPlan
